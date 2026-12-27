import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 1035927981128999046) (lf 909801897895477256) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1080987069898670224) (lf 972878680487821324) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1153054011597586640) (lf 9003074058645175894072) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 11476787339) (lf 6346436651858344083484) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 129749620613156) (lf 131403384971407) (lf 131403384971407)) (node (lf 121510733439131) (lf 8560235087493820203028) (lf 121510733439131) (lf 121510733439131)) (lf 9298289549712696230074)) (node (node (lf 1237139) (lf 8855364989270316662824) (lf 1237139) (lf 1237139)) (node (lf 35738222026781) (lf 1062972120760156228) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925349) (lf 118758396592166) (lf 1925349) (lf 1925349)) (lf 1056833)) (node (node (lf 990895282853224602) (lf 1835104) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1663051) (lf 9002677715489687502856) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 115461874925636) (lf 16040943787) (lf 16040943787)) (lf 3178813))) (node (node (node (lf 1409359877) (lf 3383707) (lf 1409359877) (lf 1409359877)) (node (lf 128105521160329) (lf 111057050353676) (lf 128105521160329) (lf 128105521160329)) (node (lf 6241853523) (lf 1044953867785797644) (lf 6241853523) (lf 6241853523)) (node (lf 1024117) (lf 9002947964452679057476) (lf 1024117) (lf 1024117))) (node (node (lf 5301985295) (lf 138548935098396) (lf 5301985295) (lf 5301985295)) (node (lf 133053122240658) (lf 14966816828) (lf 133053122240658) (lf 133053122240658)) (node (lf 6241869853) (lf 12616957988) (lf 6241869853) (lf 6241869853)) (lf 139105067180221)) (node (node (lf 12416458901) (lf 100067101294636) (lf 12416458901) (lf 12416458901)) (node (lf 106115557073053) (lf 1004423676739420234) (lf 106115557073053) (lf 106115557073053)) (node (lf 6778560549) (lf 9003074048749571244070) (lf 6778560549) (lf 6778560549)) (lf 3178761)) (node (node (lf 1319055) (lf 7896134307331279798330) (lf 1319055) (lf 1319055)) (node (lf 14832722117) (lf 103363220307976) (lf 14832722117) (lf 14832722117)) (node (lf 139104127639725) (lf 129755928952906) (lf 139104127639725) (lf 139104127639725)) (lf 3211591))) (node (node (node (lf 2617319431) (lf 9297915697060171284496) (lf 2617319431) (lf 2617319431)) (node (lf 102816082649227) (lf 882786897200971796) (lf 102816082649227) (lf 102816082649227)) (node (lf 7852499013) (lf 8560036929110215540756) (lf 7852499013) (lf 7852499013)) (node (lf 16577781975) (lf 9003056054142271029322) (lf 16577781975) (lf 16577781975))) (node (node (lf 10035389081661512728584) (lf 8855446047466539712540) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925142) (lf 14093639762) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353181) (lf 945857082320945188) (lf 16980353181) (lf 16980353181)) (lf 9335178535360133824700)) (node (node (lf 3959660571) (lf 8855364991469339918380) (lf 3959660571) (lf 3959660571)) (node (lf 1564855) (lf 1004423677276291154) (lf 1564855) (lf 1564855)) (node (lf 15638257863) (lf 9002857878166480322602) (lf 15638257863) (lf 15638257863)) (lf 3391773)) (node (node (lf 1319069) (lf 123159664394326) (lf 1319069) (lf 1319069)) (node (lf 114912858300615) (lf 8117477194329896861704) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584211023) (lf 134154915053656) (lf 7584211023) (lf 7584211023)) (lf 3424599))) (node (node (node (lf 1188959098322862084) (lf 100065222246416) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 59927477723149) (lf 778276) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191327264458147414166) (lf 7674674278363839266836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 13872528069060052320312)) (node (node (lf 12013707411) (lf 105564391079976) (lf 12013707411) (lf 12013707411)) (node (lf 94905178124558541550600218) (lf 1004418177973239864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 123709890961617) (lf 990907372917112868) (lf 123709890961617) (lf 123709890961617)) (lf 2105567)) (node (node (lf 33537050976269) (lf 123156980039726) (lf 33537050976269) (lf 33537050976269)) (node (lf 178127595151364) (lf 1099005865245966440) (lf 178127595151364) (lf 178127595151364)) (node (lf 1080992019110461608) (lf 127555697705016) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3309867)) (node (node (lf 30239724216359) (lf 9298240000213807661152) (lf 30239724216359) (lf 30239724216359)) (node (lf 53331750412305) (lf 127550328438796) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577312605488510992464) (lf 9002893914660080746552) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3162467)))) (node (node (node (node (lf 155655) (lf 3473785) (lf 155655) (lf 155655)) (node (lf 22542605918217) (lf 1004421473286946824) (lf 22542605918217) (lf 22542605918217)) (node (lf 6107586579) (lf 936852081955274764) (lf 6107586579) (lf 6107586579)) (node (lf 16846332147) (lf 9002893916859104002108) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 8043555121041219354652) (lf 13624500363) (lf 13624500363)) (node (lf 1071961176664260750) (lf 1062972118746890278) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138003407855771) (lf 8560280123490093989908) (lf 138003407855771) (lf 138003407855771)) (lf 68727329235005)) (node (node (lf 12282159251) (lf 95669054717996) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860061) (lf 990900776048754758) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990891) (lf 134151559610406) (lf 1990891) (lf 1990891)) (lf 17249050865)) (node (node (lf 270359) (lf 123159664394326) (lf 270359) (lf 270359)) (node (lf 1486246157188947978) (lf 882780298319003656) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 9224444023324234301610) (lf 129755526299716) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408193))) (node (node (node (lf 2483134469) (lf 85771570872336) (lf 2483134469) (lf 2483134469)) (node (lf 1044936279962468488) (lf 122610042732556) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 6241804357) (lf 747678904554389524) (lf 6241804357) (lf 6241804357)) (node (lf 16913441010) (lf 9002956971651933814852) (lf 16913441010) (lf 16913441010))) (node (node (lf 13892722831) (lf 9297996768450533867548) (lf 13892722831) (lf 13892722831)) (node (lf 31339772796967) (lf 14966882372) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057693) (lf 13959299108) (lf 68725987057693) (lf 68725987057693)) (lf 141304224719037)) (node (node (lf 14564139157) (lf 9297996777246626889772) (lf 14564139157) (lf 14564139157)) (node (lf 864795044787617948) (lf 945870283775557712) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 16443613413) (lf 108863060230186) (lf 16443613413) (lf 16443613413)) (lf 3440907)) (node (node (lf 1564827) (lf 117660629778496) (lf 1564827) (lf 1564827)) (node (lf 15906513093) (lf 115457848393736) (lf 15906513093) (lf 15906513093)) (node (lf 132507057823917) (lf 120960238452816) (lf 132507057823917) (lf 132507057823917)) (lf 3162443))) (node (node (node (lf 10134560903) (lf 94567664025616) (lf 10134560903) (lf 10134560903)) (node (lf 1053944578930204810) (lf 936853735786283028) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1761367) (lf 101165002326036) (lf 1761367) (lf 1761367)) (node (lf 7986913337) (lf 9003002015344788996178) (lf 7986913337) (lf 7986913337))) (node (node (lf 936836693155233928) (lf 7084324435803647606824) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 4362543159) (lf 14967046232) (lf 4362543159) (lf 4362543159)) (node (lf 778331) (lf 1062950674377408548) (lf 778331) (lf 778331)) (lf 1056879)) (node (node (lf 10537361555) (lf 9298140892434703007788) (lf 10537361555) (lf 10537361555)) (node (lf 11806492703664705601592) (lf 1099000918718709842) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16577781959) (lf 118759201898546) (lf 16577781959) (lf 16577781959)) (lf 3490079)) (node (node (lf 1319057) (lf 131956025983066) (lf 1319057) (lf 1319057)) (node (lf 114912858267791) (lf 8560280116893024223240) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194347) (lf 129757942218856) (lf 16175194347) (lf 16175194347)) (lf 3490139))) (node (node (node (lf 1188972292932182020) (lf 113259361976336) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 129754989961386) (lf 122608700391460) (lf 129754989961386) (lf 129754989961386)) (node (lf 1777753) (lf 9002839851673342902292) (lf 1777753) (lf 1777753)) (lf 8389615675)) (node (node (lf 12013756563) (lf 131952670539816) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 1098983324787834936) (lf 103916399583387) (lf 103916399583387)) (node (lf 141302345441489) (lf 1098997064119549988) (lf 141302345441489) (lf 141302345441489)) (lf 2023663)) (node (node (lf 85837127663781805736280084) (lf 1490998) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1468229559387799623) (lf 9126903816) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 131957033566376) (lf 108864268189756) (lf 131957033566376) (lf 131957033566376)) (lf 3506479)) (node (node (lf 100617059377319) (lf 74773166129160) (lf 100617059377319) (lf 100617059377319)) (node (lf 1513262256791076880) (lf 12616957964) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 132507192107241) (lf 8707773031077955321912) (lf 132507192107241) (lf 132507192107241)) (lf 3506535)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 57727112241161) (lf 1062924286098661384) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410953375891) (lf 1098981670956531724) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 8117540273311982485564) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957921293) (lf 100066027552796) (lf 24740957921293) (lf 24740957921293)) (node (lf 1378164161762451474) (lf 891817740988891178) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 9224371956933029675162) (lf 828753594659684388) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 114852675792889672658288700)) (node (node (lf 14429905047) (lf 105564659515436) (lf 14429905047) (lf 14429905047)) (node (lf 68723570745373) (lf 1062972120894373958) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 9002839861568947552294) (lf 7852597349) (lf 7852597349)) (lf 17248952513)) (node (node (lf 221199) (lf 105565330604086) (lf 221199) (lf 221199)) (node (lf 15772377291) (lf 990866690986508296) (lf 15772377291) (lf 15772377291)) (node (lf 13429734148749317144620) (lf 118760544075846) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3522881))) (node (node (node (lf 4630814725) (lf 6346436645261274316816) (lf 4630814725) (lf 4630814725)) (node (lf 32438747504683) (lf 134155384815628) (lf 32438747504683) (lf 32438747504683)) (node (lf 5570600981) (lf 945837291111481364) (lf 5570600981) (lf 5570600981)) (node (lf 2023543) (lf 8560280149878373056580) (lf 2023543) (lf 2023543))) (node (node (lf 13892706439) (lf 117658213859356) (lf 13892706439) (lf 13892706439)) (node (lf 101717107859607) (lf 13557555274) (lf 101717107859607) (lf 101717107859607)) (node (lf 139103322218715) (lf 15570108452) (lf 139103322218715) (lf 139103322218715)) (lf 139104664527069)) (node (node (lf 14564139145) (lf 9298023798844391161900) (lf 14564139145) (lf 14564139145)) (node (lf 1135011022429847708) (lf 990906273606893648) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892455) (lf 118758665027626) (lf 1892455) (lf 1892455)) (lf 3326221)) (node (node (lf 1564815) (lf 138551351017536) (lf 1564815) (lf 1564815)) (node (lf 129756332376260) (lf 129751499767816) (lf 129756332376260) (lf 129756332376260)) (node (lf 16980484325) (lf 118761349382226) (lf 16980484325) (lf 16980484325)) (lf 3342667))) (node (node (node (lf 13355835527) (lf 9297933711458680799248) (lf 13355835527) (lf 13355835527)) (node (lf 24741897609229) (lf 972858889748545556) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311441748167) (lf 114359142055956) (lf 119311441748167) (lf 119311441748167)) (node (lf 7852597305) (lf 9003056061838852423768) (lf 7852597305) (lf 7852597305))) (node (node (lf 114359947894920) (lf 8264916056523206393896) (lf 114359947894920) (lf 114359947894920)) (node (lf 12953526455) (lf 15570821224) (lf 12953526455) (lf 12953526455)) (node (lf 1827035) (lf 1044938474622779428) (lf 1827035) (lf 1827035)) (lf 1007711)) (node (node (lf 12550627475) (lf 102266258800686) (lf 12550627475) (lf 12550627475)) (node (lf 141300197728441) (lf 1044953867785855064) (lf 141300197728441) (lf 141300197728441)) (node (lf 1908841) (lf 103366441533496) (lf 1908841) (lf 1908841)) (lf 3260709)) (node (node (lf 15100813457) (lf 8043744299713359953998) (lf 15100813457) (lf 15100813457)) (node (lf 131405532717199) (lf 936830091722391564) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943823) (lf 7969840217733447778360) (lf 16040943823) (lf 16040943823)) (lf 3318163))) (node (node (node (lf 11342520453) (lf 131951059927056) (lf 11342520453) (lf 11342520453)) (node (lf 15839232173) (lf 115455096930340) (lf 15839232173) (lf 15839232173)) (node (lf 15101272279) (lf 9002857866071852417044) (lf 15101272279) (lf 15101272279)) (lf 16980599019)) (node (node (lf 1220629) (lf 105564391079976) (lf 1220629) (lf 1220629)) (node (lf 138001260109995) (lf 1004413780731969604) (lf 138001260109995) (lf 138001260109995)) (node (lf 8302034753247350751392) (lf 1099005860212703268) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 9445859000902036996286)) (node (node (lf 121508719730843) (lf 123157785346106) (lf 121508719730843) (lf 121508719730843)) (node (lf 127008023109831) (lf 990866690986311688) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742795) (lf 118759872987196) (lf 7315742795) (lf 7315742795)) (lf 3359031)) (node (node (lf 127005875314855) (lf 860280996443275272) (lf 127005875314855) (lf 127005875314855)) (node (lf 16174948559) (lf 13959299084) (lf 16174948559) (lf 16174948559)) (node (lf 132507057856721) (lf 8117513249515194957880) (lf 132507057856721) (lf 132507057856721)) (lf 3244397)))) (node (node (node (node (lf 1204363) (lf 3441021) (lf 1204363) (lf 1204363)) (node (lf 57728185999369) (lf 105014769303564) (lf 57728185999369) (lf 57728185999369)) (node (lf 119861130453138) (lf 972892974139195404) (lf 119861130453138) (lf 119861130453138)) (node (lf 9224480056519836713138) (lf 8707854098070271393852) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652997286160605188) (lf 117658213859356) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 133602945163411) (lf 12819251250) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510321755) (lf 1098969576328445988) (lf 6510321755) (lf 6510321755)) (lf 139105067245805)) (node (node (lf 12416376969) (lf 123156845821996) (lf 12416376969) (lf 12416376969)) (node (lf 139101174472891) (lf 945866978798223434) (lf 139101174472891) (lf 139101174472891)) (node (lf 7315693637) (lf 9002893904764476096550) (lf 7315693637) (lf 7315693637)) (lf 3187075)) (node (node (lf 778255) (lf 9298023806540972556346) (lf 778255) (lf 778255)) (node (lf 1053962173398212746) (lf 6789149491433807593480) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139104396091627) (lf 114362765934666) (lf 139104396091627) (lf 139104396091627)) (lf 3227973))) (node (node (node (lf 107762072748165) (lf 92368640737296) (lf 107762072748165) (lf 107762072748165)) (node (lf 96218878664843) (lf 9932890132) (lf 96218878664843) (lf 96218878664843)) (node (lf 6241853461) (lf 1098959680723779604) (lf 6241853461) (lf 6241853461)) (node (lf 7986798647) (lf 9003074065242245660740) (lf 7986798647) (lf 7986798647))) (node (node (lf 44531361882121) (lf 138548935098396) (lf 44531361882121) (lf 44531361882121)) (node (lf 135801968418967) (lf 13960208464) (lf 135801968418967) (lf 135801968418967)) (node (lf 139103053766813) (lf 882806686598234148) (lf 139103053766813) (lf 139103053766813)) (lf 9445872513900345131228)) (node (node (lf 972878684649324680) (lf 123156845821996) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 516151) (lf 1099000918584492112) (lf 516151) (lf 516151)) (node (lf 6912794663) (lf 134151828045866) (lf 6912794663) (lf 6912794663)) (lf 3522833)) (node (node (lf 6509830173) (lf 123159127523406) (lf 6509830173) (lf 6509830173)) (node (lf 1695823) (lf 8560117987306438590472) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167084) (lf 134154512400466) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3178833))) (node (node (node (lf 7305658333200028598407) (lf 105562780467216) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59926403964941) (lf 1062930883168428052) (lf 59926403964941) (lf 59926403964941)) (node (lf 119311441649815) (lf 127553281785876) (lf 119311441649815) (lf 119311441649815)) (lf 13872528069060857757784)) (node (node (lf 5570453523) (lf 95668786282536) (lf 5570453523) (lf 5570453523)) (node (lf 1531963) (lf 15838576735) (lf 1531963) (lf 1531963)) (node (lf 106390194929471084095537232) (lf 1044942872669356068) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 115457138689183988937637950)) (node (node (lf 14698373275) (lf 105564793733166) (lf 14698373275) (lf 14698373275)) (node (lf 9445602264933595545760) (lf 1044956066809110620) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282160193960349040680) (lf 114361557975096) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3211559)) (node (node (lf 10773348923201055662084) (lf 9298239990318203011150) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 8781650092566125265038) (lf 294924) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040714415) (lf 7674728341350577111096) (lf 16040714415) (lf 16040714415)) (lf 3473761))) (node (node (node (lf 2885787659) (lf 8265123208911926280208) (lf 2885787659) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 120952655151140) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 104576584825608357357961242) (lf 8560172037099036901396) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 16846315707)) (node (node (lf 10537312389) (lf 123156577386536) (lf 10537312389) (lf 10537312389)) (node (lf 9224227824150619963546) (lf 990899676537126980) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876645) (lf 107763280150566) (lf 876645) (lf 876645)) (lf 8658067553)) (node (node (lf 121508719730837) (lf 138551351017536) (lf 121508719730837) (lf 121508719730837)) (node (lf 117661570228358) (lf 7231790284410349322248) (lf 117661570228358) (lf 117661570228358)) (node (lf 16846266603) (lf 134153036005436) (lf 16846266603) (lf 16846266603)) (lf 3391803)) (node (node (lf 127005875298439) (lf 1004403881100640264) (lf 127005875298439) (lf 127005875298439)) (node (lf 16175079633) (lf 15838576652) (lf 16175079633) (lf 16175079633)) (node (lf 1153054011731837160) (lf 8560280143281303289912) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 1035927981531652230) (lf 936823495659749384) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1728595) (lf 1044936275599491084) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 7748515319844572790844) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624270987) (lf 92369446043676) (lf 13624270987) (lf 13624270987)) (node (lf 131403384938639) (lf 134155384815652) (lf 131403384938639) (lf 131403384938639)) (node (lf 121510733373595) (lf 9002956945263654748180) (lf 121510733373595) (lf 121510733373595)) (lf 2072701)) (node (node (lf 1237127) (lf 8855446054063609479208) (lf 1237127) (lf 1237127)) (node (lf 68723839311931) (lf 909835982755938374) (lf 68723839311931) (lf 68723839311931)) (node (lf 1990885) (lf 120957419880486) (lf 1990885) (lf 1990885)) (lf 8657969249)) (node (node (lf 990895282651873428) (lf 1966192) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1486246157188972619) (lf 747672307484622856) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 16846250187) (lf 118760409858116) (lf 16846250187) (lf 16846250187)) (lf 3277117))) (node (node (node (lf 2483101701) (lf 3506559) (lf 2483101701) (lf 2483101701)) (node (lf 101166412513416) (lf 115455096930316) (lf 101166412513416) (lf 101166412513416)) (node (lf 5973368901) (lf 1098997064119549964) (lf 5973368901) (lf 5973368901)) (node (lf 958565) (lf 7969939303522319876164) (lf 958565) (lf 958565))) (node (node (lf 9731956875) (lf 100066027552796) (lf 9731956875) (lf 9731956875)) (node (lf 133053390676114) (lf 13153894463) (lf 133053390676114) (lf 133053390676114)) (node (lf 68725718605853) (lf 13153894436) (lf 68725718605853) (lf 68725718605853)) (lf 139105067049149)) (node (node (lf 14563942549) (lf 8264961094718503436332) (lf 14563942549) (lf 14563942549)) (node (lf 139101174472877) (lf 1044946171204460618) (lf 139101174472877) (lf 139101174472877)) (node (lf 15906709733) (lf 101166478721066) (lf 15906709733) (lf 15906709733)) (lf 3211529)) (node (node (lf 1564833) (lf 8265123232001670463546) (lf 1564833) (lf 1564833)) (node (lf 15906463941) (lf 107761266884616) (lf 15906463941) (lf 15906463941)) (node (lf 15906726061) (lf 134153975529546) (lf 15906726061) (lf 15906726061)) (lf 3227975))) (node (node (node (lf 4764803079) (lf 94567664025616) (lf 4764803079) (lf 4764803079)) (node (lf 837765199746654346) (lf 1004410478975811604) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 6241689621) (lf 8707610881700160389140) (lf 6241689621) (lf 6241689621)) (node (lf 16577781943) (lf 8117540285406610391122) (lf 16577781943) (lf 16577781943))) (node (node (lf 114908697059465) (lf 6420241649148895789096) (lf 114908697059465) (lf 114908697059465)) (node (lf 9076653869361651826838) (lf 14966997074) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1135030266232520860) (lf 972878680487821348) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 9445872510601273245884)) (node (node (lf 6107144219) (lf 8855401020266358947884) (lf 6107144219) (lf 6107144219)) (node (lf 1564847) (lf 1044950569250971730) (lf 1564847) (lf 1564847)) (node (lf 15638257831) (lf 101167015591986) (lf 15638257831) (lf 15638257831)) (lf 3490077)) (node (node (lf 10805813393) (lf 131955757547606) (lf 10805813393) (lf 10805813393)) (node (lf 131405666967755) (lf 8117513223126915891208) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584210991) (lf 127558113624156) (lf 7584210991) (lf 7584210991)) (lf 3359067))) (node (node (node (lf 9740061023700435124228) (lf 102264245534736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11068532865973856059404) (lf 1826852) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 9076798002144061571222) (lf 7748461254658811691028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 13872528067960540692536)) (node (node (lf 14161191059) (lf 1376296) (lf 14161191059) (lf 14161191059)) (node (lf 103916399648939) (lf 972882535221231672) (lf 103916399648939) (lf 103916399648939)) (node (lf 141302345474265) (lf 1098993765584617508) (lf 141302345474265) (lf 141302345474265)) (lf 2105535)) (node (node (lf 51129237020685) (lf 138550143057966) (lf 51129237020685) (lf 51129237020685)) (node (lf 15369543813) (lf 1099008066416705644) (lf 15369543813) (lf 15369543813)) (node (lf 1080992019110461608) (lf 129754720993336) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3391789)) (node (node (lf 10846928735012546469894) (lf 127556167467103) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 62127843434513) (lf 11140382732) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132323242064) (lf 7748542339243313807416) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 3228003)))) (node (node (node (node (lf 155659) (lf 3506553) (lf 155659) (lf 155659)) (node (lf 57727112241189) (lf 990866691188293640) (lf 57727112241189) (lf 57727112241189)) (node (lf 63228026216531) (lf 972880879511109644) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 8117504244514963456060) (lf 16443662547) (lf 16443662547))) (node (node (lf 909820593553129611) (lf 8264916049926136627228) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1071961176664227982) (lf 1099000915765919782) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 138003407790235) (lf 9003001981259928535060) (lf 138003407790235) (lf 138003407790235)) (lf 68726792364093)) (node (node (lf 14429642899) (lf 8264925065921484406828) (lf 14429642899) (lf 14429642899)) (node (lf 35738221912093) (lf 1004423676470984774) (lf 35738221912093) (lf 35738221912093)) (node (lf 133056612319460) (lf 6936804525309719674918) (lf 133056612319460) (lf 133056612319460)) (lf 17249050849)) (node (node (lf 270351) (lf 123159932829786) (lf 270351) (lf 270351)) (node (lf 14698537163) (lf 891787497707962376) (lf 14698537163) (lf 14698537163)) (node (lf 1941613) (lf 134153572876356) (lf 1941613) (lf 1941613)) (lf 3440961))) (node (node (node (lf 4630618117) (lf 7600761199080276983824) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468488) (lf 120952655151116) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7852499027) (lf 9932406804) (lf 7852499027) (lf 7852499027)) (node (lf 16443654372) (lf 8117540277710028996676) (lf 16443654372) (lf 16443654372))) (node (node (lf 11745222795) (lf 105563585773596) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407757334) (lf 13289119814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8389369885) (lf 14093533220) (lf 8389369885) (lf 8389369885)) (lf 141304224653533)) (node (node (lf 12416458889) (lf 105564659515436) (lf 12416458889) (lf 12416458889)) (node (lf 1135012671898730668) (lf 945870277333106768) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 15906676933) (lf 111062083518506) (lf 15906676933) (lf 15906676933)) (lf 3178765)) (node (node (lf 1826971) (lf 119859653066816) (lf 1826971) (lf 1826971)) (node (lf 15906611409) (lf 118756383326216) (lf 15906611409) (lf 15906611409)) (node (lf 16980517101) (lf 127557308317776) (lf 16980517101) (lf 16980517101)) (lf 3195211))) (node (node (node (lf 11208302727) (lf 7600833256674315042832) (lf 11208302727) (lf 11208302727)) (node (lf 1053944579064422538) (lf 936830092729516052) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 48934106587207) (lf 103364025614356) (lf 48934106587207) (lf 48934106587207)) (node (lf 7986815033) (lf 9003056058540317540434) (lf 7986815033) (lf 7986815033))) (node (node (lf 114358941237384) (lf 94569274638376) (lf 114358941237384) (lf 114358941237384)) (node (lf 3825655849) (lf 14765514844) (lf 3825655849) (lf 3825655849)) (node (lf 778327) (lf 1098979471933243428) (lf 778327) (lf 778327)) (lf 1056863)) (node (node (lf 10537361547) (lf 8855446056262632734764) (lf 10537361547) (lf 10537361547)) (node (lf 96718788228421268288241696) (lf 990910671653404760) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781927) (lf 120958225186866) (lf 16577781927) (lf 16577781927)) (lf 3178789)) (node (node (lf 1581217) (lf 138553095848026) (lf 1581217) (lf 1581217)) (node (lf 131405666967695) (lf 9003001974662858768392) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175194343) (lf 134155988795496) (lf 16175194343) (lf 16175194343)) (lf 3539291))) (node (node (node (lf 9731907719) (lf 117657408552976) (lf 9731907719) (lf 9731907719)) (node (lf 15839109290) (lf 108858027065380) (lf 15839109290) (lf 15839109290)) (node (lf 729175) (lf 7231970434992514236436) (lf 729175) (lf 729175)) (lf 8255332411)) (node (node (lf 14161240211) (lf 138549740404776) (lf 14161240211) (lf 14161240211)) (node (lf 138001394393259) (lf 1004423675799896124) (lf 138001394393259) (lf 138001394393259)) (node (lf 123709622460577) (lf 1044956066809085988) (lf 123709622460577) (lf 123709622460577)) (lf 2023615)) (node (node (lf 85837127663781805736280076) (lf 138550679928886) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1468220762757849094) (lf 828737101985054728) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 1925227) (lf 111063291478076) (lf 1925227) (lf 1925227)) (lf 3522863)) (node (node (lf 96218610196615) (lf 666607518017028104) (lf 96218610196615) (lf 96218610196615)) (node (lf 1513271052884099088) (lf 13153894412) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 132507192107217) (lf 9002920936257845018680) (lf 132507192107217) (lf 132507192107217)) (lf 3539303)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 1062972116733624328) (lf 31338833158153) (lf 31338833158153)) (node (lf 133605092909203) (lf 945863679390810124) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 8560262131081817030716) (lf 16846315731) (lf 16846315731))) (node (node (lf 9887652990688889487364) (lf 102265050841116) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1378164162030886930) (lf 936853737262678058) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 9224371956933029609626) (lf 846767993437601828) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 114852675792889672121417788)) (node (node (lf 10134659209) (lf 1409068) (lf 10134659209) (lf 10134659209)) (node (lf 11658900734477227884572) (lf 1099000917913403462) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 7047258181) (lf 8560136018197622521894) (lf 7047258181) (lf 7047258181)) (lf 17248821441)) (node (node (lf 778267) (lf 113261912113206) (lf 778267) (lf 778267)) (node (lf 14698504331) (lf 1044909887320260616) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314407980) (lf 120959567364166) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3547567))) (node (node (node (lf 10000343173) (lf 92368640737296) (lf 10000343173) (lf 10000343173)) (node (lf 10994736874783114616842) (lf 81370236092436) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7852417045) (lf 972858889278357524) (lf 7852417045) (lf 7852417045)) (node (lf 974935) (lf 9003002007648207601732) (lf 974935) (lf 974935))) (node (node (lf 13892968591) (lf 119857237147676) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669479) (lf 13556768842) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977949) (lf 15838576676) (lf 123709890977949) (lf 123709890977949)) (lf 139104664527037)) (node (node (lf 828750302433935496) (lf 113261241024556) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1135012671898615964) (lf 1044949469739343952) (lf 1135012671898615964) (lf 1135012671898615964)) (node (lf 7449944167) (lf 120957688315946) (lf 7449944167) (lf 7449944167)) (lf 3375377)) (node (node (lf 8191210140627507527822) (lf 9298239982621621616704) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129757137731786) (lf 134149546344456) (lf 129757137731786) (lf 129757137731786)) (node (lf 139104127590573) (lf 120960372670546) (lf 139104127590573) (lf 139104127590573)) (lf 3359055))) (node (node (node (lf 11208417415) (lf 95667175669776) (lf 11208417415) (lf 11208417415)) (node (lf 59926403964965) (lf 990873288258060308) (lf 59926403964965) (lf 59926403964965)) (node (lf 135804250415315) (lf 115458653700116) (lf 135804250415315) (lf 135804250415315)) (node (lf 7852466233) (lf 9003056064037875679324) (lf 7852466233) (lf 7852466233))) (node (node (lf 1204243) (lf 8855211866882985787432) (lf 1204243) (lf 1204243)) (node (lf 12416639145) (lf 15570108511) (lf 12416639145) (lf 12416639145)) (node (lf 1827031) (lf 1098981670956531748) (lf 1827031) (lf 1827031)) (lf 974959)) (node (node (lf 14698111123) (lf 105564793733166) (lf 14698111123) (lf 14698111123)) (node (lf 141300197695649) (lf 1062968266563772504) (lf 141300197695649) (lf 141300197695649)) (node (lf 7584161895) (lf 107764488110136) (lf 7584161895) (lf 7584161895)) (lf 3309861)) (node (node (lf 15101075617) (lf 8265105228598277226574) (lf 15101075617) (lf 15101075617)) (node (lf 8781650092566125297862) (lf 945837291111350284) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943791) (lf 8117414170323392626744) (lf 16040943791) (lf 16040943791)) (lf 3375457))) (node (node (node (lf 11342585993) (lf 138548129792016) (lf 11342585993) (lf 11342585993)) (node (lf 1433647) (lf 122609640030244) (lf 1433647) (lf 1433647)) (node (lf 15034163414) (lf 7748515297854340235284) (lf 15034163414) (lf 15034163414)) (lf 16980599003)) (node (node (lf 1946329107) (lf 113260972589096) (lf 1946329107) (lf 1946329107)) (node (lf 138001260044443) (lf 936856481008582724) (lf 138001260044443) (lf 138001260044443)) (node (lf 9445746397716005191840) (lf 1099008059235991588) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 2105473)) (node (node (lf 103914654638229) (lf 138550948364346) (lf 103914654638229) (lf 103914654638229)) (node (lf 118211393151111) (lf 1044909887320064008) (lf 118211393151111) (lf 118211393151111)) (node (lf 7315742763) (lf 120958896275516) (lf 7315742763) (lf 7315742763)) (lf 3424567)) (node (node (lf 100617059360903) (lf 12818907144) (lf 100617059360903) (lf 100617059360903)) (node (lf 14027448465) (lf 14496235532) (lf 14027448465) (lf 14027448465)) (node (lf 141303419347153) (lf 9002956965054864048184) (lf 141303419347153) (lf 141303419347153)) (lf 3342701)))) (node (node (node (node (lf 80273610948740) (lf 3506557) (lf 80273610948740) (lf 80273610948740)) (node (lf 101716168335497) (lf 1564684) (lf 101716168335497) (lf 101716168335497)) (node (lf 133055269986450) (lf 990907372917112844) (lf 133055269986450) (lf 133055269986450)) (node (lf 2007157) (lf 9003002003250161090620) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 119857237147676) (lf 1171471) (lf 1171471)) (node (lf 133603213598867) (lf 12819300408) (lf 133603213598867) (lf 133603213598867)) (node (lf 68725987057755) (lf 11408850980) (lf 68725987057755) (lf 68725987057755)) (lf 139105067245789)) (node (node (lf 14563860617) (lf 131952938975276) (lf 14563860617) (lf 14563860617)) (node (lf 103916399599773) (lf 1004418179181199434) (lf 103916399599773) (lf 103916399599773)) (node (lf 7315693605) (lf 8707809049979369701414) (lf 7315693605) (lf 7315693605)) (lf 3219847)) (node (node (lf 86441664369572614215221262) (lf 113262180548666) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 14027415749) (lf 8560036922513145774088) (lf 14027415749) (lf 14027415749)) (node (lf 16175177963) (lf 118760812511306) (lf 16175177963) (lf 16175177963)) (lf 3293509))) (node (node (node (lf 1105927) (lf 7600815242275805528080) (lf 1105927) (lf 1105927)) (node (lf 129204361732267) (lf 14966489108) (lf 129204361732267) (lf 129204361732267)) (node (lf 7852466245) (lf 91269397528596) (lf 7852466245) (lf 7852466245)) (node (lf 7986667575) (lf 7969903275824812474438) (lf 7986667575) (lf 7986667575))) (node (node (lf 44532435656717) (lf 7896134290838605381660) (lf 44532435656717) (lf 44532435656717)) (node (lf 135801968320663) (lf 13959422032) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 891813885987192868) (lf 16980386013) (lf 16980386013)) (lf 9445872513900345131196)) (node (node (lf 972878685320429704) (lf 131952938975276) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 516143) (lf 972892974609006674) (lf 516143) (lf 516143)) (node (lf 108203214782563847118569510) (lf 9002839863767970807850) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3490067)) (node (node (lf 4362346513) (lf 131955220676686) (lf 4362346513) (lf 4362346513)) (node (lf 44535523139655) (lf 8117414143935113560072) (lf 44535523139655) (lf 44535523139655)) (node (lf 1957999) (lf 120960775323736) (lf 1957999) (lf 1957999)) (lf 3211601))) (node (node (node (lf 1122313) (lf 1179664) (lf 1122313) (lf 1122313)) (node (lf 33538124849165) (lf 1062972117538930708) (lf 33538124849165) (lf 33538124849165)) (node (lf 135804116164807) (lf 129752305074196) (lf 135804116164807) (lf 135804116164807)) (lf 13872528069060857757752)) (node (node (lf 82814444134824463330082835) (lf 7600842277067709333544) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 33539064487979) (lf 15839518828) (lf 33539064487979) (lf 33539064487979)) (node (lf 106390194929471084095537184) (lf 1062957271447273508) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 2105595)) (node (node (lf 8043618171440365453450) (lf 113261375242286) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1153027620231151776) (lf 1062970465587028060) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 132506789404841) (lf 115461069619256) (lf 132506789404841) (lf 132506789404841)) (lf 3227943)) (node (node (lf 1315106069458231300) (lf 8265123247394833252438) (lf 1315106069458231300) (lf 1315106069458231300)) (node (lf 8781650092016033906830) (lf 101158828146700) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 7748515317645549535288) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3490145))) (node (node (node (lf 5033271307) (lf 9298140877041540218896) (lf 5033271307) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 122610311200804) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 104576584825608357357895706) (lf 9002893894868871446548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 16846250203)) (node (node (lf 85771907383428) (lf 131952670539816) (lf 85771907383428) (lf 85771907383428)) (node (lf 9224227823600260169882) (lf 1004423676336767044) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 108862791794726) (lf 876647) (lf 876647)) (lf 8658067521)) (node (node (lf 846764701413228692) (lf 1687630) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 126457663250566) (lf 7674512142180183867400) (lf 126457663250566) (lf 126457663250566)) (node (lf 15906726091) (lf 108864805060676) (lf 15906726091) (lf 15906726091)) (lf 3440955)) (node (node (lf 819750800968704134) (lf 882780300131205128) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15101206673) (lf 16375513100) (lf 15101206673) (lf 15101206673)) (node (lf 1085498367919587536) (lf 8707854095871248138296) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3482023))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 945830694914506760) (lf 1384489) (lf 1384489)) (node (lf 6107619411) (lf 1062950674377408524) (lf 6107619411) (lf 6107619411)) (node (lf 7718199347) (lf 7969876248729490063420) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476885643) (lf 92369446043676) (lf 11476885643) (lf 11476885643)) (node (lf 855780147877691534) (lf 12819152934) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003407855819) (lf 8117540251321749930004) (lf 138003407855819) (lf 138003407855819)) (lf 68727329366109)) (node (node (lf 1499287) (lf 95669054717996) (lf 1499287) (lf 1499287)) (node (lf 33539064438813) (lf 936857586962661446) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925351) (lf 127554489745446) (lf 1925351) (lf 1925351)) (lf 8657969217)) (node (node (lf 990895282853224596) (lf 2064508) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1486237360290619402) (lf 9127100424) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 16846250155) (lf 120959433146436) (lf 16846250155) (lf 16846250155)) (lf 3350935))) (node (node (node (lf 4630585349) (lf 3539327) (lf 4630585349) (lf 4630585349)) (node (lf 127555698237606) (lf 122609640030220) (lf 127555698237606) (lf 127555698237606)) (node (lf 7852466259) (lf 1098999263142838284) (lf 7852466259) (lf 7852466259)) (node (lf 138554908754148) (lf 8117513256112264724548) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 9731956871) (lf 7084387479601361141788) (lf 9731956871) (lf 9731956871)) (node (lf 1089973376620322962) (lf 13154902084) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8389402717) (lf 13288128548) (lf 8389402717) (lf 8389402717)) (lf 141304224719085)) (node (node (lf 12416360585) (lf 7084387488397454164012) (lf 12416360585) (lf 12416360585)) (node (lf 139101174472861) (lf 1062960569982378058) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443580645) (lf 103365502009386) (lf 16443580645) (lf 16443580645)) (lf 3293449)) (node (node (lf 1269911) (lf 9298167921729048674362) (lf 1269911) (lf 1269911)) (node (lf 15906611403) (lf 111059801817096) (lf 15906611403) (lf 15906611403)) (node (lf 139104396091621) (lf 115462680232016) (lf 139104396091621) (lf 139104396091621)) (lf 3293511))) (node (node (node (lf 4765048839) (lf 6862963493724590800912) (lf 4765048839) (lf 4765048839)) (node (lf 1053944579064430763) (lf 891794096455729172) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7852498965) (lf 9002758786880050085908) (lf 7852498965) (lf 7852498965)) (node (lf 16577650871) (lf 8560262143176444936274) (lf 16577650871) (lf 16577650871))) (node (node (lf 114909770817673) (lf 94569274638376) (lf 114909770817673) (lf 114909770817673)) (node (lf 9076653868811560468630) (lf 14497079384) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 990893079265738788) (lf 1826911) (lf 1826911)) (lf 1056891)) (node (node (lf 6107127827) (lf 8265123224305089069100) (lf 6107127827) (lf 6107127827)) (node (lf 1581121) (lf 1062964968028889170) (lf 1581121) (lf 1581121)) (node (lf 16040911047) (lf 107764085456946) (lf 16040911047) (lf 16040911047)) (lf 3522845)) (node (node (lf 12953329821) (lf 138552827412566) (lf 12953329821) (lf 12953329821)) (node (lf 114912858300559) (lf 9002956938666584981512) (lf 114912858300559) (lf 114912858300559)) (node (lf 7449927727) (lf 129757136912476) (lf 7449927727) (lf 7449927727)) (lf 3391835))) (node (node (node (lf 1188972292462395396) (lf 105562780467216) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130304812884139) (lf 105015708942372) (lf 130304812884139) (lf 130304812884139)) (node (lf 9076798002144061472918) (lf 8117396136133673811988) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056315)) (node (node (lf 12013723795) (lf 119858042454056) (lf 12013723795) (lf 12013723795)) (node (lf 103916399648923) (lf 1044940129259290680) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890961569) (lf 990910671452045348) (lf 123709890961569) (lf 123709890961569)) (lf 2056439)) (node (node (lf 51131384569877) (lf 102266795671606) (lf 51131384569877) (lf 51131384569877)) (node (lf 15302434948) (lf 666607512983797768) (lf 15302434948) (lf 15302434948)) (node (lf 128108541542568) (lf 134152767569976) (lf 128108541542568) (lf 128108541542568)) (lf 3359023)) (node (node (lf 10847144907794660253702) (lf 129755190755423) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 62128917192721) (lf 11408850956) (lf 62128917192721) (lf 62128917192721)) (node (lf 13577380161132323209296) (lf 7969903268128231079992) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3309923)))) (node (node (node (node (lf 1161938600137375748) (lf 3539321) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 31338833174537) (lf 1004423672310235144) (lf 31338833174537) (lf 31338833174537)) (node (lf 63227757748243) (lf 990895278289027084) (lf 63227757748243) (lf 63227757748243)) (node (lf 16443662515) (lf 7969939299124273365052) (lf 16443662515) (lf 16443662515))) (node (node (lf 15944059559947) (lf 9297933718055750565916) (lf 15944059559947) (lf 15944059559947)) (node (lf 1378133375436873746) (lf 12819185706) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 9224371956933029675210) (lf 9003056024455457079316) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 114852675792889672658419804)) (node (node (lf 12282159239) (lf 100067101294636) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311917) (lf 1044943972181205062) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 7231952430489609371686) (lf 1876069) (lf 1876069)) (lf 17249050817)) (node (node (lf 778273) (lf 138553095848026) (lf 778273) (lf 778273)) (node (lf 15772278987) (lf 936823494652755976) (lf 15772278987) (lf 15772278987)) (node (lf 62129722712109) (lf 111063962566726) (lf 62129722712109) (lf 62129722712109)) (lf 3473729))) (node (node (node (lf 2483200005) (lf 8264843985735028801552) (lf 2483200005) (lf 2483200005)) (node (lf 127555698237576) (lf 127550328922124) (lf 127555698237576) (lf 127555698237576)) (node (lf 6241804309) (lf 882786895388770324) (lf 6241804309) (lf 6241804309)) (node (lf 138554908754148) (lf 8560262135479863541828) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13892706443) (lf 9298023790048298139676) (lf 13892706443) (lf 13892706443)) (node (lf 101717107957927) (lf 13288333382) (lf 101717107957927) (lf 101717107957927)) (node (lf 12839492374438441861148) (lf 14496235556) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 141304224653501)) (node (node (lf 14563942537) (lf 8265006130714777223212) (lf 14563942537) (lf 14563942537)) (node (lf 1135012671898730652) (lf 1004418179583852624) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443547845) (lf 114360618450986) (lf 16443547845) (lf 16443547845)) (lf 3244301)) (node (node (lf 1237135) (lf 123158187999296) (lf 1237135) (lf 1237135)) (node (lf 15906611397) (lf 120955406614536) (lf 15906611397) (lf 15906611397)) (node (lf 139104396091565) (lf 129756331606096) (lf 139104396091565) (lf 139104396091565)) (lf 3244363))) (node (node (node (lf 13355786375) (lf 8264916043329066860560) (lf 13355786375) (lf 13355786375)) (node (lf 1417261) (lf 945837291984273428) (lf 1417261) (lf 1417261)) (node (lf 103367511432038939215151174) (lf 107762072190996) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8658001977) (lf 8560280160873489334360) (lf 8658001977) (lf 8658001977))) (node (node (lf 114359947894926) (lf 7600833269868454576168) (lf 114359947894926) (lf 114359947894926)) (node (lf 4362543145) (lf 14764728412) (lf 4362543145) (lf 4362543145)) (node (lf 778319) (lf 936852081955274788) (lf 778319) (lf 778319)) (lf 1007735)) (node (node (lf 12550643867) (lf 9298167914032467279916) (lf 12550643867) (lf 12550643867)) (node (lf 11806492703664705601568) (lf 1004423677678944344) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15503777959) (lf 129754318340146) (lf 15503777959) (lf 15503777959)) (lf 3195173)) (node (node (lf 1843361) (lf 131956428636256) (lf 1843361) (lf 1843361)) (node (lf 131405532717255) (lf 81366276538380) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194319) (lf 134156257230956) (lf 16175194319) (lf 16175194319)) (lf 3178845))) (node (node (node (lf 11342520455) (lf 119856431841296) (lf 11342520455) (lf 11342520455)) (node (lf 129754989961386) (lf 111057050353700) (lf 129754989961386) (lf 129754989961386)) (node (lf 6510288983) (lf 7674692292762348781588) (lf 6510288983) (lf 6510288983)) (lf 8255135803)) (node (node (lf 14161436819) (lf 100066832859176) (lf 14161436819) (lf 14161436819)) (node (lf 138001394393243) (lf 891820484734795844) (lf 138001394393243) (lf 138001394393243)) (node (lf 141302345375905) (lf 1098999263142838308) (lf 141302345375905) (lf 141302345375905)) (lf 1958111)) (node (node (lf 103914386186389) (lf 105565599039546) (lf 103914386186389) (lf 103914386186389)) (node (lf 1468229558850871302) (lf 882780298318807048) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7449976939) (lf 114361826410556) (lf 7449976939) (lf 7449976939)) (lf 3162419)) (node (node (lf 127005338443943) (lf 105012487553032) (lf 127005338443943) (lf 127005338443943)) (node (lf 1513271053890756624) (lf 13288128524) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 132507192074449) (lf 7748569360841078079544) (lf 132507192074449) (lf 132507192074449)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 57728185999397) (lf 81370235961356) (lf 57728185999397) (lf 57728185999397)) (node (lf 133605361344659) (lf 972885277557686284) (lf 133605361344659) (lf 133605361344659)) (node (lf 16846315699) (lf 9002983988851651575868) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887652997286160605194) (lf 105563585773596) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 102816619585683) (lf 990885382885965866) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 882796790993436708) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 114852565098911132447113276)) (node (node (lf 12416376981) (lf 113261241024556) (lf 12416376981) (lf 12416376981)) (node (lf 106115557187757) (lf 936859785985917002) (lf 106115557187757) (lf 106115557187757)) (node (lf 7047258149) (lf 7748515307749944885286) (lf 7047258149) (lf 7047258149)) (lf 1157563658807279808)) (node (node (lf 188431) (lf 123157516910646) (lf 188431) (lf 188431)) (node (lf 15772246155) (lf 1098953083654012936) (lf 15772246155) (lf 15772246155)) (node (lf 13429788191944845590572) (lf 129755660517446) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3178821))) (node (node (node (lf 13221568645) (lf 6862945479326081286160) (lf 13221568645) (lf 13221568645)) (node (lf 10994736881380184383498) (lf 747678908379611156) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 6241853509) (lf 990873288056274964) (lf 6241853509) (lf 6241853509)) (node (lf 974903) (lf 8707908145663846449220) (lf 974903) (lf 974903))) (node (node (lf 7600842263877932630150) (lf 123155772080156) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 14966931530) (lf 100617327796375) (lf 100617327796375)) (node (lf 16980353243) (lf 16375513124) (lf 16980353243) (lf 16980353243)) (lf 139104664395965)) (node (node (lf 972865490509791368) (lf 117659287601196) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 532543) (lf 1062963868517261392) (lf 532543) (lf 532543)) (node (lf 7047274567) (lf 127554758180906) (lf 7047274567) (lf 7047274567)) (lf 3457297)) (node (node (lf 2214830097) (lf 117661569302606) (lf 2214830097) (lf 2214830097)) (node (lf 129757137682628) (lf 7969822176946659196936) (lf 129757137682628) (lf 129757137682628)) (node (lf 15906676909) (lf 127557442535506) (lf 15906676909) (lf 15906676909)) (lf 3490127))) (node (node (node (lf 13355901063) (lf 100065222246416) (lf 13355901063) (lf 13355901063)) (node (lf 33538124898317) (lf 1004423673115541524) (lf 33538124898317) (lf 33538124898317)) (node (lf 119311441748119) (lf 118757188632596) (lf 119311441748119) (lf 119311441748119)) (lf 8657903673)) (node (node (lf 3422724115) (lf 9297933724652820332584) (lf 3422724115) (lf 3422724115)) (node (lf 12953526441) (lf 15571083368) (lf 12953526441) (lf 12953526441)) (node (lf 1827023) (lf 945863679390810148) (lf 1827023) (lf 1827023)) (lf 974943)) (node (node (lf 12550627467) (lf 1425454) (lf 12550627467) (lf 12550627467)) (node (lf 869299194305118368) (lf 1098997069152944216) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7584161893) (lf 108863999754296) (lf 7584161893) (lf 7584161893)) (lf 3326245)) (node (node (lf 1315075283132653572) (lf 9298122896727891165262) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 8191291231262545068174) (lf 972858889278226444) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040911055) (lf 8560136028093227171896) (lf 16040911055) (lf 16040911055)) (lf 3408225))) (node (node (node (lf 756683911430455428) (lf 9298086833846011674640) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11142112669538808283150) (lf 118753631862820) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1794139) (lf 7969876226739257507860) (lf 1794139) (lf 1794139)) (lf 16980598971)) (node (node (lf 1243008891726479364) (lf 117659019165736) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9224227824150620029098) (lf 945863680263340100) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 9445746397716005126304) (lf 101166210285606) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 1056893)) (node (node (lf 121506840682645) (lf 1572928) (lf 121506840682645) (lf 121506840682645)) (node (lf 127007486173319) (lf 666607514057605128) (lf 127007486173319) (lf 127007486173319)) (node (lf 7181262891) (lf 127555966140476) (lf 7181262891) (lf 7181262891)) (lf 3522871)) (node (node (lf 127005875364007) (lf 14966390792) (lf 127005875364007) (lf 127005875364007)) (node (lf 132506252353743) (lf 14764703756) (lf 132506252353743) (lf 132506252353743)) (node (lf 141303419314385) (lf 8117540271112959230008) (lf 141303419314385) (lf 141303419314385)) (lf 3285391)))) (node (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 128105521160359) (lf 778252) (lf 128105521160359) (lf 128105521160359)) (node (lf 133055538421906) (lf 1098993765584617484) (lf 133055538421906) (lf 133055538421906)) (node (lf 958579) (lf 8707908141265799938108) (lf 958579) (lf 958579))) (node (node (lf 3154255887) (lf 123155772080156) (lf 3154255887) (lf 3154255887)) (node (lf 102266796662930) (lf 14966784056) (lf 102266796662930) (lf 102266796662930)) (node (lf 53332555816989) (lf 936842186350477348) (lf 53332555816989) (lf 53332555816989)) (lf 139105067245757)) (node (node (lf 14564139159) (lf 138550008840236) (lf 14564139159) (lf 14564139159)) (node (lf 139100906021037) (lf 972888576562495562) (lf 139100906021037) (lf 139100906021037)) (node (lf 7852564549) (lf 9002956955159259398182) (lf 7852564549) (lf 7852564549)) (lf 3293443)) (node (node (lf 1319067) (lf 123157785346106) (lf 1319067) (lf 1319067)) (node (lf 14832771275) (lf 93467615510536) (lf 14832771275) (lf 14832771275)) (node (lf 132507057873069) (lf 120959835799626) (lf 132507057873069) (lf 132507057873069)) (lf 3342661))) (node (node (node (lf 1006706695) (lf 8264898028930557345808) (lf 1006706695) (lf 1006706695)) (node (lf 102815948431499) (lf 801722103908155412) (lf 102815948431499) (lf 102815948431499)) (node (lf 5973254165) (lf 7231871355800711905300) (lf 5973254165) (lf 5973254165)) (node (lf 16577880279) (lf 7969939304621831503942) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035172900632860393480) (lf 8265069172313467502620) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7010591510958326464662) (lf 14966980688) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 909828284765110308) (lf 15101304989) (lf 15101304989)) (lf 9445872513900345000124)) (node (node (lf 972878685320413320) (lf 138550008840236) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1581247) (lf 1004421478253002834) (lf 1581247) (lf 1581247)) (node (lf 16040927463) (lf 7674692304856976687146) (lf 16040927463) (lf 16040927463)) (lf 3293461)) (node (node (lf 6509830161) (lf 138552290541646) (lf 6509830161) (lf 6509830161)) (node (lf 100949364644900102929465358) (lf 7748515291257270468616) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7584211051) (lf 127557845188696) (lf 7584211051) (lf 7584211051)) (lf 3244369))) (node (node (node (lf 22541129293831) (lf 113259361976336) (lf 22541129293831) (lf 22541129293831)) (node (lf 59927477723173) (lf 1099000914557960212) (lf 59927477723173) (lf 59927477723173)) (node (lf 118211661586583) (lf 134150351650836) (lf 118211661586583) (lf 118211661586583)) (lf 13872528069060857626680)) (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (node (lf 67624059232299) (lf 16376127604) (lf 67624059232299) (lf 67624059232299)) (node (lf 106390194929471084095471648) (lf 1098986069003108388) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 2105591)) (node (node (lf 1286173) (lf 117659421818926) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 1099000919389798492) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 132506789388457) (lf 118759604551736) (lf 132506789388457) (lf 132506789388457)) (lf 3162411)) (node (node (lf 1315106069726666756) (lf 9298140915524447191126) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 1712209) (lf 107756703219724) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 8117450199120411656248) (lf 1974385) (lf 1974385)) (lf 3514795))) (node (node (node (lf 5033517067) (lf 9298167898639304491024) (lf 5033517067) (lf 5033517067)) (node (lf 96218744414351) (lf 127556167467044) (lf 96218744414351) (lf 96218744414351)) (node (lf 121510733439179) (lf 7969939277134040809492) (lf 121510733439179) (lf 121510733439179)) (lf 16846250171)) (node (node (lf 3691175955) (lf 138549740404776) (lf 3691175955) (lf 3691175955)) (node (lf 1548349) (lf 1044942872669577284) (lf 1548349) (lf 1548349)) (node (lf 1594336947366314084) (lf 111061815083046) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 1056881)) (node (node (lf 990879889489084564) (lf 1753174) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 126458200121478) (lf 7748299118475156291592) (lf 126458200121478) (lf 126458200121478)) (node (lf 15906726059) (lf 111063828348996) (lf 15906726059) (lf 15906726059)) (lf 3506491)) (node (node (lf 1035927981531660455) (lf 1004410478170505224) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 16174948497) (lf 846777889042399244) (lf 16174948497) (lf 16174948497)) (node (lf 1153054011731837136) (lf 9003002001051137835064) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 3506545))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 31338833174565) (lf 1004418174752014344) (lf 31338833174565) (lf 31338833174565)) (node (lf 7718264915) (lf 1098979471933243404) (lf 7718264915) (lf 7718264915)) (node (lf 16577896691) (lf 8117450201319434911804) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 94568469331996) (lf 13624369291) (lf 13624369291)) (node (lf 1071961176664260774) (lf 14966636582) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 120410684874907) (lf 8560262109091584475156) (lf 120410684874907) (lf 120410684874907)) (lf 68727329366077)) (node (node (lf 1761431) (lf 7084333445201925619756) (lf 1761431) (lf 1761431)) (node (lf 68723570860077) (lf 936857580520210502) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990887) (lf 129753513033766) (lf 1990887) (lf 1990887)) (lf 8657838145)) (node (node (lf 270363) (lf 123159127523406) (lf 270363) (lf 270363)) (node (lf 1486246156383641610) (lf 828737101985251336) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 15772246187) (lf 127556503011396) (lf 15772246187) (lf 15772246187)) (lf 3375425))) (node (node (node (lf 1409392645) (lf 85771570872336) (lf 1409392645) (lf 1409392645)) (node (lf 127554691580040) (lf 118753631862796) (lf 127554691580040) (lf 127554691580040)) (node (lf 5973368853) (lf 1099005860212703244) (lf 5973368853) (lf 5973368853)) (node (lf 138554908754148) (lf 8560235113882099269700) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 11745239183) (lf 102265050841116) (lf 11745239183) (lf 11745239183)) (node (lf 1499191) (lf 13154115652) (lf 1499191) (lf 1499191)) (node (lf 6510321693) (lf 13556596772) (lf 6510321693) (lf 6510321693)) (lf 141304224719069)) (node (node (lf 14563844233) (lf 102266124582956) (lf 14563844233) (lf 14563844233)) (node (lf 139100905906333) (lf 1099000918181838922) (lf 139100905906333) (lf 139100905906333)) (node (lf 15638241477) (lf 107763548586026) (lf 15638241477) (lf 15638241477)) (lf 3326217)) (node (node (lf 1269903) (lf 113262583201856) (lf 1269903) (lf 1269903)) (node (lf 14832771269) (lf 114358336749576) (lf 14832771269) (lf 14832771269)) (node (lf 16175177957) (lf 118761215164496) (lf 16175177957) (lf 16175177957)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 7084324422609508073488) (lf 9597689991) (lf 9597689991)) (node (lf 1053937981860438154) (lf 909808494965243924) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7852302357) (lf 93468420816916) (lf 7852302357) (lf 7852302357)) (node (lf 1112522164304265398) (lf 9002984000946279481426) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 87970662170760) (lf 6715389554328785485864) (lf 87970662170760) (lf 87970662170760)) (node (lf 1515577) (lf 14496292952) (lf 1515577) (lf 1515577)) (node (lf 794719) (lf 1044936275599491108) (lf 794719) (lf 794719)) (lf 1056887)) (node (node (lf 6107389979) (lf 8855419034664868462636) (lf 6107389979) (lf 6107389979)) (node (lf 11806208975238779568160) (lf 1062972121699680338) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911015) (lf 114361155321906) (lf 16040911015) (lf 16040911015)) (lf 3359007)) (node (node (lf 15100813469) (lf 123159932829786) (lf 15100813469) (lf 15100813469)) (node (lf 131405666967751) (lf 8560262102494514708488) (lf 131405666967751) (lf 131405666967751)) (node (lf 7449731119) (lf 134155183489116) (lf 7449731119) (lf 7449731119)) (lf 3440987))) (node (node (node (lf 1188972292932182022) (lf 8265006115321614434320) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 12617883818) (lf 107758515421220) (lf 12617883818) (lf 12617883818)) (node (lf 9076798001593970114710) (lf 8560117993903508357140) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8389615707)) (node (node (lf 14161207443) (lf 123156577386536) (lf 14161207443) (lf 14161207443)) (node (lf 138001394393267) (lf 1062972119954849848) (lf 138001394393267) (lf 138001394393267)) (node (lf 141302345474209) (lf 1044953867785797668) (lf 141302345474209) (lf 141302345474209)) (lf 2056431)) (node (node (lf 51131384569869) (lf 105565330604086) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 74769206706184) (lf 1630279) (lf 1630279)) (node (lf 131957033582760) (lf 107764756545596) (lf 131957033582760) (lf 131957033582760)) (lf 3408175)) (node (node (lf 10847144912192706764806) (lf 105012487356424) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1513271053890756686) (lf 12348489740) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 13577380161132188991568) (lf 8560199078488010473528) (lf 13577380161132188991568) (lf 13577380161132188991568)) (lf 3424615)))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 1044909887320743944) (lf 57728185999399) (lf 57728185999399)) (node (lf 133605361377491) (lf 1044938474622779404) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 9002956967253887303740) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559941) (lf 95667980976156) (lf 15944059559941) (lf 15944059559941)) (node (lf 1378164162030911539) (lf 14966669354) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 8191345281055680184474) (lf 11140382756) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 114852675792889672658419772)) (node (node (lf 14429642887) (lf 102266124582956) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311901) (lf 1062958370959122502) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 8560118003799113007142) (lf 7315726437) (lf 7315726437)) (lf 17248952545)) (node (node (lf 221207) (lf 138553498501216) (lf 221207) (lf 221207)) (node (lf 13893197963) (lf 972852292208590856) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930605) (lf 114362497499206) (lf 68727060930605) (lf 68727060930605)) (lf 3506497))) (node (node (node (lf 4630683653) (lf 8855139796094808195088) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 129749620613132) (lf 1400875) (lf 1400875)) (node (lf 7852417093) (lf 936830091722522644) (lf 7852417093) (lf 7852417093)) (node (lf 16913440996) (lf 9002983993249698086980) (lf 16913440996) (lf 16913440996))) (node (node (lf 11745222791) (lf 113260167282716) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669491) (lf 14966898758) (lf 135802102669491) (lf 135802102669491)) (node (lf 15101305051) (lf 14764703780) (lf 15101305051) (lf 15101305051)) (lf 141304224522429)) (node (node (lf 14564139169) (lf 8855301941074556616748) (lf 14564139169) (lf 14564139169)) (node (lf 9298023808194401632412) (lf 990906280049344592) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1099008067021611204) (lf 115460130095146) (lf 1099008067021611204) (lf 1099008067021611204)) (lf 3293453)) (node (node (lf 1564823) (lf 131954281152576) (lf 1564823) (lf 1564823)) (node (lf 120960239354052) (lf 127552476479496) (lf 120960239354052) (lf 120960239354052)) (node (lf 16175177901) (lf 134154378182736) (lf 16175177901) (lf 16175177901)) (lf 3293515))) (node (node (node (lf 11208351879) (lf 8855211853688846254096) (lf 11208351879) (lf 11208351879)) (node (lf 33538124898341) (lf 1004418175557320724) (lf 33538124898341) (lf 33538124898341)) (node (lf 103367511432038939215151126) (lf 111060607123476) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7852597337) (lf 9003002018643323879512) (lf 7852597337) (lf 7852597337))) (node (node (lf 936836693155233928) (lf 8043555127638289121320) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 106115288719529) (lf 14967079004) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843423) (lf 990895278289027108) (lf 1843423) (lf 1843423)) (lf 1007727)) (node (node (lf 14698127515) (lf 100067235512366) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705568800) (lf 1044953873624399960) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 9076870068535266164902) (lf 134152364916786) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941)) (node (node (lf 12953329809) (lf 138553498501216) (lf 12953329809) (lf 12953329809)) (node (lf 113813078204559) (lf 9932275724) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194287) (lf 7231970454783723536440) (lf 16175194287) (lf 16175194287)) (lf 3342685))) (node (node (node (lf 9731907717) (lf 123154966773776) (lf 9731907717) (lf 9731907717)) (node (lf 129754989961386) (lf 114355585286180) (lf 129754989961386) (lf 129754989961386)) (node (lf 794713) (lf 7969840197942238478356) (lf 794713) (lf 794713)) (lf 16980599027)) (node (node (lf 7748434236364146507923) (lf 102265856147496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816351084699) (lf 909834883244310596) (lf 102816351084699) (lf 102816351084699)) (node (lf 9445746397716005191888) (lf 1062977062656868388) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 1958079)) (node (node (lf 121506572230805) (lf 1523770) (lf 121506572230805) (lf 121506572230805)) (node (lf 1468229559387742214) (lf 891787497707765768) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 8255283307) (lf 115461338054716) (lf 8255283307) (lf 8255283307)) (lf 3227955)) (node (node (lf 100616656707719) (lf 74773166325768) (lf 100616656707719) (lf 100616656707719)) (node (lf 15101206735) (lf 13556596748) (lf 15101206735) (lf 15101206735)) (node (lf 141303419347177) (lf 9002947957855609290808) (lf 141303419347177) (lf 141303419347177)) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3416479) (lf 1204359) (lf 1204359)) (node (lf 57727112224777) (lf 6375637004) (lf 57727112224777) (lf 57727112224777)) (node (lf 133055538446547) (lf 1098986069003108364) (lf 133055538446547) (lf 133055538446547)) (node (lf 16309182643) (lf 8560280145480326545468) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887652997285959254020) (lf 1277980) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 133603213631667) (lf 1062972119015325738) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810525) (lf 1044926379994693668) (lf 1810525) (lf 1810525)) (lf 114852675792886373586534460)) (node (node (lf 14563860629) (lf 119858310889516) (lf 14563860629) (lf 14563860629)) (node (lf 106115557187741) (lf 936859779543466058) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852630117) (lf 8560172046994641551398) (lf 7852630117) (lf 7852630117)) (lf 3162371)) (node (node (lf 778263) (lf 105565599039546) (lf 778263) (lf 778263)) (node (lf 129207314800843) (lf 91268592222216) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788193594314358828) (lf 134153707094086) (lf 13429788193594314358828) (lf 13429788193594314358828)) (lf 3195205))) (node (node (node (lf 13221666949) (lf 7084306408210998558736) (lf 13221666949) (lf 13221666949)) (node (lf 102816082665643) (lf 12819005460) (lf 102816082665643) (lf 102816082665643)) (node (lf 7852499033) (lf 1044916484390027284) (lf 7852499033) (lf 7852499033)) (node (lf 7986896951) (lf 9003056050843736145988) (lf 7986896951) (lf 7986896951))) (node (node (lf 1187857) (lf 131951865233436) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 13959299135) (lf 135801968418983) (lf 135801968418983)) (node (lf 14832853149) (lf 846777889042399268) (lf 14832853149) (lf 14832853149)) (lf 139104127525053)) (node (node (lf 972878685320429716) (lf 119858310889516) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 516155) (lf 1062972121565462608) (lf 516155) (lf 516155)) (node (lf 7047274535) (lf 129753781469226) (lf 7047274535) (lf 7047274535)) (lf 3490065)) (node (node (lf 4362346525) (lf 119860592590926) (lf 4362346525) (lf 4362346525)) (node (lf 129757137731780) (lf 8117396129536604045320) (lf 129757137731780) (lf 129757137731780)) (node (lf 16980484269) (lf 129756465823826) (lf 16980484269) (lf 16980484269)) (lf 3539279))) (node (node (node (lf 13356032135) (lf 102264245534736) (lf 13356032135) (lf 13356032135)) (node (lf 59927477723179) (lf 1044916484390510612) (lf 59927477723179) (lf 59927477723179)) (node (lf 135804250415303) (lf 120956211920916) (lf 135804250415303) (lf 135804250415303)) (lf 7047159865)) (node (node (lf 5570207763) (lf 95668786282536) (lf 5570207763) (lf 5570207763)) (node (lf 105565532897448) (lf 15839256684) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843297) (lf 972885277557686308) (lf 1843297) (lf 1843297)) (lf 909407)) (node (node (lf 14698111115) (lf 138550143057966) (lf 14698111115) (lf 14698111115)) (node (lf 1153027620231151800) (lf 1099000919121363032) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7584161833) (lf 111063023042616) (lf 7584161833) (lf 7584161833)) (lf 3162407)) (node (node (lf 1315106069726691365) (lf 9298167932724164952142) (lf 1315106069726691365) (lf 1315106069726691365)) (node (lf 8781650092566125297806) (lf 990873288056143884) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040911023) (lf 9002857885863061717048) (lf 16040911023) (lf 16040911023)) (lf 3440993))) (node (node (node (lf 1138699) (lf 8265105194513416765456) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852390) (lf 122610042732580) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133398278219) (lf 8117450179329202356244) (lf 51133398278219) (lf 51133398278219)) (lf 16846315739)) (node (node (lf 10537312403) (lf 119858042454056) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029082) (lf 972885278027612228) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397715736690848) (lf 103365233573926) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 8658067569)) (node (node (lf 121508719763613) (lf 123158187999296) (lf 121508719763613) (lf 121508719763613)) (node (lf 126458200178887) (lf 81372987424776) (lf 126458200178887) (lf 126458200178887)) (node (lf 16040960235) (lf 129754989428796) (lf 16040960235) (lf 16040960235)) (lf 3359035)) (node (node (lf 127005338427527) (lf 860288693024784392) (lf 127005338427527) (lf 127005338427527)) (node (lf 132505178595473) (lf 15570108428) (lf 132505178595473) (lf 132505178595473)) (node (lf 9445818464107210014928) (lf 8560262128882793775160) (lf 9445818464107210014928) (lf 9445818464107210014928)) (lf 3375473)))) (node (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 108858027065356) (lf 128104447402121) (lf 128104447402121)) (node (lf 1089990970954113170) (lf 990910671452045324) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 8389566565) (lf 9003056046445689634876) (lf 8389566565) (lf 8389566565))) (node (node (lf 5301739535) (lf 131951865233436) (lf 5301739535) (lf 5301739535)) (node (lf 133053390700723) (lf 12819333180) (lf 133053390700723) (lf 133053390700723)) (node (lf 8389369947) (lf 12348489764) (lf 8389369947) (lf 8389369947)) (lf 139105067180253)) (node (node (lf 10805747849) (lf 7084369473998944649260) (lf 10805747849) (lf 10805747849)) (node (lf 139100906021021) (lf 990902975072010314) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564517) (lf 9003056034351061729318) (lf 7852564517) (lf 7852564517)) (lf 3318163)) (node (node (lf 1319063) (lf 138550948364346) (lf 1319063) (lf 1319063)) (node (lf 15906513099) (lf 101164197019656) (lf 15906513099) (lf 15906513099)) (node (lf 16980484331) (lf 127556905664586) (lf 16980484331) (lf 16980484331)) (lf 3162439))) (node (node (node (lf 1543577607) (lf 8855193839290336739344) (lf 1543577607) (lf 1543577607)) (node (lf 129205167038635) (lf 828743701672427540) (lf 129205167038635) (lf 129205167038635)) (node (lf 7852466197) (lf 7748380189865518874644) (lf 7852466197) (lf 7852466197)) (node (lf 16577880247) (lf 8117540278809540624454) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035389081661512728588) (lf 8855364982673246896156) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 9076653869361651925158) (lf 14094426194) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103322218653) (lf 936849882931986468) (lf 139103322218653) (lf 139103322218653)) (lf 9445872513899808129212)) (node (node (lf 1269787) (lf 8265069181109560524844) (lf 1269787) (lf 1269787)) (node (lf 1564859) (lf 990907373118521426) (lf 1564859) (lf 1564859)) (node (lf 16577798375) (lf 8560136020396645777450) (lf 16577798375) (lf 16577798375)) (lf 3375389)) (node (node (lf 6510092321) (lf 119861129461846) (lf 6510092321) (lf 6510092321)) (node (lf 100949364644900102929432590) (lf 9002893888271801679880) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211047) (lf 129756868477016) (lf 7584211047) (lf 7584211047)) (lf 3342673))) (node (node (node (lf 9740061023700435124228) (lf 138548129792016) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 59926403915789) (lf 1564708) (lf 59926403915789) (lf 59926403915789)) (node (lf 9076798002144061571270) (lf 7231952420594004721684) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 13872483031964266987576)) (node (node (lf 10403094675) (lf 102265856147496) (lf 10403094675) (lf 10403094675)) (node (lf 94905178124558541550665754) (lf 16375513183) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471083827036192) (lf 1098992666072973348) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 2105583)) (node (node (lf 18143888187405) (lf 119858445107246) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 1062977062656868447) (lf 1613893) (lf 1613893)) (node (lf 131957033582820) (lf 120958627840056) (lf 131957033582820) (lf 131957033582820)) (lf 3244331)) (node (node (lf 1368103) (lf 9298167937122211463254) (lf 1368103) (lf 1368103)) (node (lf 62128917192783) (lf 114354578292748) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129722695761) (lf 8560172056890246201400) (lf 62129722695761) (lf 62129722695761)) (lf 3539297))) (node (node (node (lf 80396297311661228071944203) (lf 9298239956233342550032) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131403384971431) (lf 127550328922148) (lf 131403384971431) (lf 131403384971431)) (node (lf 138003542139091) (lf 8117513229723985657876) (lf 138003542139091) (lf 138003542139091)) (lf 16846119099)) (node (node (lf 5838921751) (lf 8265069178910537269288) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026797) (lf 1062957271447494724) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892581) (lf 114360350015526) (lf 1892581) (lf 1892581)) (lf 1056865)) (node (node (lf 8117414157133615939732) (lf 1785946) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035945575865442438) (lf 8117233999950018412552) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16040943819) (lf 114362363281476) (lf 16040943819) (lf 16040943819)) (lf 3522875)) (node (node (lf 1035923583082487942) (lf 891787499385962504) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 132506252353681) (lf 945857082320945164) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011731804368) (lf 9003056044246666379320) (lf 1153054011731804368) (lf 1153054011731804368)) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p34621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ad275fc3411d7d3e8e29286269f43173c2ff40cf819e013c0ff4f9f9972111c665428983f608042a382889f3b05b40d94f9b8a0e189a3b9c8070ee53e662e785f8988b05340bd4c3d987a31127cbc1cb06b53e560278f8f03fd3e4e2cc85a50a153e46378828303650dfe02b854d06fd3e3e05780ab00353e36263870709b53e2e62b8d7302c22fd2731c1551cc530fe61f8425087e10ec6394d1586023e2a61fcc3f086610bc63a4c3f98fa111c7114c3d987a30fc2238d14987b10cc2178c3c9f17129c7b24f898686029c7564f8788663892713c4470866389a7c2c157014606ca7c1c5230ac93e0637f846f094e3db40dc87df02d21d163c987449ecb06fc7b24f7f828e19b420284789efb19d417a44df898e137a7bdc03506c93de626984cf08e53dde2a185649eeb172c2e4850a9ee70d0408282bc9ee3131c37f86650cb23dbe3eb8805900e20127b6c4c70372129c26d4f6b8a8615827b3cc8b1c6610c47244d1d8dba1b9435c4d198c2e3d9a622cc451a3a10c468c4e0f98e2383c2188e089ed3362c62e84311b713d9e076841a9ecb131c38384db1dfa0d327b1c5870a150bde19f82f69ec306740d281329ebf038c20e4f5d9eae3d6e02582009eb3134426984169eaf152c2a386f09eab07040994f5384c22f627a8c0e308353d3e33a82f69def1c2477b43598e1a0d62392c7d10e493d360e4813a9e9704141614f498a820dea7a3cd971b460eec6d74e958a8607f23b2ce950ec93d1604e827a85f30cfc17c4f43867e19d417c4f41829a060279fc58701120922145c34305153cf619e81c506a93cee1438f398bae174c2854f3780f208d21aec71306b93cd61cc83c3076d3cce5cf80b917cd3cc637b86909787041c231471f8aea1c7c5e14e7d833a069409a4bcb867e182430682f4978701f411a479b8fa21e6a3f1c19d034a04ea39ec7d10e791d7e29486b30c4d1d6e35a86288e8f1d1c222842d17891d1e5e1843317951cd628285070d011c762a68e7c8ccb11bc26d4637867a1c4c0e9835881fb0f940de8703098e170c19d809d05b21f4c3ec88210ff61d1c3b2881f0e6a1fe4796827b017e03042f185e5045e14dc0208079003e15cc28782350ec21d7c3e888010e3a1f8c3ad800d09fa079c07e863703361b6409f866505f13cbe38981d306b53cb62e1833b013a09e2795c0a701993ca61928f278e1a0d6a792c6fb06953c8e263870307ca1372790c1cf06b53a4e28c83608edb145c74944f78e2613da068c80f0ed9032e06881a1019513de26781d309ed03260e480a9019138e6790851f0a3638e2790ccdb0a2e337209ecca3041233e209cc139033e04f278fc02506c2018439187969df70cd477d4f1d804a0d8278dc05101660dfa78cc2ad1cf90a6600d8e8705320b0278bc4d31d12006c0a481b29e2b1e1c789c8210ec93c46615820918753c3e3ea8741902e1d02786c1cb1e17041c09d4f098ce219bc2854f07995233fc1048ba69e0b0cf41ae4f038a4a1582780c5c30bc90f5e26a80b307ad3bfe26381bf1df6137477ec78f0fb71f743ed4efb837e0d3a77cc33f0cfa3bde2e486f09deb134419f867f0de13bce30b80ed05413bc605381cf018d0616303862a8307060c0ce81849da313f476885949ddf14540ed4eed8a7201141b74eeb83b2018c774c74d0e4720443914ee78b9e17f2772c25d03b93b8e02180649dc319d43784edf8e121ae276ec7f10e9d3b6e10b81d89db3007c05c80929daf1c643ca4ed589fe0dea769c4fd1da31fbc40787e09d9f00a412f81dc9d9b097c765c5df1d9315c42c84ec7839604da762c2e903653b0e1b085951d831e643f8c8010fe13afe322811105811ea63d4880f0f293af63d4880f0e953aee08f811303653ae630a867f05453ade28f81dc9d6b191408884628e571ea4407872a9d670fc4758c5cd0bf93abe0d0819f05161ba41614ead8b9e0a2a755c6610ee220844014ea98ce61242753c4cf09ed3a962a1821d0b2f0ac42c9c053040113e62cb84f90b253a8e0908601822a06ca2fdc5fb0dbe1802750c5710b293a7e28585db0c121bc274ec4fb0ab1037606f80dd03650f5e2ec83d69d370d0c14446c389aa17641ed46c18d821b6c3614e9989aa0f5a3d2c7d10f493a5e36c85e5103e3a5641087f68f3f203c3d447198e321e7a3aec80f0eb91e863d087aa9d271a1c2ca47ed820e06ca38dc71b0fd91e8638d87a08e3f0e1c38f87609d2316543d7c7a9101e1fba3acc8110eb10a161a182848e3f1c7c3d74757901e1d5a3b7c76f10021d7a747c0e301f53a363ec8e8b8ff61cd2744c10b021e006a743c10d0212006a742c1030202006a1adc33d06b53a0e339814f09213a0604e80c09cff17f429185fe9cfb015c1004e7b89a20fc41c583d69cf30c5c0e2835a869b0cd41a6462f81c20a8205ec091017918a631785030c5139de5f2825f1a6d39d65ec8cb304b2326a739c25f17f539c60708e6f8c1a0a82736c19f034a0602735c1c1020a04ea734c1a1034e0602733c441085237ca732c507052e080a731c6e30db608f417c4e618dc61b6c0a682f69cbf038400d4e5d9aee177c6ba4e5b8dc61b8472cc04f00a606ca72bc2d3020a04e25e6c423086a31fa5b2ce5716ca007c0118bcc96cb395c5ba802916c9395e0108027005a2d9a12bc25704ba326a72ac1bf0695) (ReplayFast.packedGroup 6 0x6fc7e6508781460332842c5010a1218aa83ac23d20e9420e3388248a1030b4431b507f869a05ac3a1878ea0fb35b45f8825b19513fce3858ff290431c3c410507b8e1216b477350798e223e5a83bc5cd206941d614a801a9e431c44790503f828240fa839c1490296006a81fc309207d41c6035801a9e4f073c793506f829a3d0a836c52d0c5541662e1809d0f6e1ecc39c876b0fee3cb482c80bea0d71b7437286bea0d31cc43f950678e1619d435f50658c7a1bc2831c5c70779418633c82f70c231844378505f86ca0ed282ec71106b5416e0e28f40a0b309642f150578e361d3282ac5b704e1414e3c787db09bd414633e82f8a09f19cc25886bea09b00343a581dca09702742e18efea0930c3c37d834c85bf06d4823830905bd411e25486f9067141163868f96a0873e5c11b86db0dbe0be40d39008a0831f643f38e8b0fa63c4c04e85c31e021fa410880c0a07f19a4170503d8e1e13d281dc57d048940e629683648fdb134c3f650378e1e3d2a81ac7110bfd40ce1a6869320631f943c4502f81f203dc00d502d88e23c2a7e0cfc10bc540ae7c78e9a9f871c2c25d8fc28ba70a1414585d3049140a63aa879ca04f3c4c3995025835a04ca811c1cd09e53fde3848ff6a0433a1c161501f858e04ca80ec59500ca1c9c3f94f0f89523c3a80dc7112005406633f8494a007072c8014f0f83720f940488f231e1e1f640c88e8b017d20562d4850a8c7301cc06545c58b5e17ea16fc66902820cdc25486f90372131c3e987d50eee1d043f282e105be05a40b586930d22205403c85730c0603542c887ef0eba034427e8233052218e42e28748a02f01cc80ac1c9018d404e1f28fcca0230414160500f87020eca806c71303a6400a805c34d1faa02fa804c2371d35401e3ff85e2a00b0e641d8500385aa3c1240ec745103911ee0a3847aa003092c1354fff834206b409a4ffd839203327fdc04b03fd3fde1fc8ff69ff3150c0ff4ff789763fd60e684f49fe7071c25f84f49fe312ec27a4f4b838e3d2a7f7c54107a53fb60a784929fd717041de4fe98286128c333847a9fcf0e2c2494fe58a36097c7678fe39dba1652787c1b91e1d3f861c7808a9fbf0e2c1eb4fdd815203327edc1311e091b260ac867f0925179e37484648bc3179c36485e09fb306dc7ebc70506993f5639b878e9fa71c1c1a64fd182c63162787cf231e1e05aa7e7c0a71f653f363838fc906993f2e09c810505ad3f2677e83389f8f14942b24fc58fce17923ffc7910ffd3f0e0e883fb09e93f063fe84de9f7707047dd4fbf809201d27dec1311d4d3eee1fd8f4a9f73050c333840508f13ede2e085e49f6b0ce43fec7db0ff93ece2e78e9a9f63176474d4faf8b8e09ea7d6c5270a8215927d5c44716ed30fe61f8f689f23199c23c4f85835a04ea7bfc7e50fa93dc67918e8d01813d4e1088cb086bb0cf41ae4f4b897a13d27a2c1c51e090126023804903653cee29185609e4b072c7824eff817e178c39c87fe9def148c7b54eb78b9a17da757c09f01813956651851d1969209637c84a909b5208e2178c4c904316bc773477f8efe1f7a40fc0ed0c2e0a8a40bc00f002e03ea40ac6910a2e1a4a07ec33f01f920461a18f9085330d0414c480f88de3dc2403c3411e9520061a18f3a8ccb1bfc3324335866a3bfa05ec1b501791fee2688f848ff313247bf47f58ce23bda38fc07d0e3d1fae12e8f528fd30cec7a247dd866a3c923e8c1a31d5d1f260168eb6869f0cd41a74279867609e226ec1bb1d010ce626384dc85570ce4155427b867609ea13ac33b04e909de19d82768f270cd472a434b866a0d2a1a4c33506910d1e19a834688f7132423d43bd899a0ef23c8c7930f211dfe3c9877e8eeb1e4c3ba476b8f261daa39cc7930e71066e3ee819a81b71f7406d47438fba1d0a3dac7dd0f691e163ee87c88e6f1f7439b47558f0a1d52398c7850e611c9e3c287268e5f1f4439747e78ff61fe239dc8070e751f0640387c08fcb205c40a47c5902e1f123bcc8170ef11d8e40b87628e9320843a447c390421f0a3d9c8210f651dde41087768ee320843b847838fea1e0a3dec8010f791eb640087ac8e5b200439647bb90221eea27ec80f09f90036407800c8db3209436c47e190461b623a4c81f0db114ee3f5853a8e771f9c29d47298fd214ea27ec7e109f91c5e3f284fc83371d240cd40db8e76036a03fc72900fd003638b800c9f530e641e083b69dcb145c77242df866e0b7a170c33705c111e62648478889b132c226444f8996113a1dfc4cd077d136e26384da89b3131c26c4bcd887a2f327c6c1bf1f193df619f8f7c9d5313447544359867a0d621aec1d306b92f0e2698bc29e9f0cfc7a74f198a9a3c62791c1bd1e453bee3838efa9f4f073c7954ecf8a363b3a76ac04d1da93ab61a18eac9f4b149c1b24e8389723a0a143c343050d0f6e26a83da891b134424643d589aa0f521e9c4d507a50f6626a83d8857f0d0415f42c386820b0a162c34105890bee19f82fa85eb0cfc17a446789a6119a232c4d308c9118e2698462857b0d0415e42c186820b0273cc33f1cf1117e269845e88c3134c2304357867a0d5a1aac33d06a913ce26784f29cf7173473d449589a21252248c4d10921123e268848e8927134424944f1899e13c2277c4cf09dd13d626784f49e5307147944eb589a6)) (q (ReplayFast.packedGroup 6 0x2a145a789e7003a2aaa4f3d1a914be2a141028217236900768d489f113ce007452f851503b21d2c3a9874f0e9a1e7c39787f10e362a444f889e7236e007452f91a90a2a286c55c839b074e2ac450c8aca952314d4524c5df0ab12866750857121e927c656b8a1b036246dc1d483a3075a279c00e8a5f235214545428b4f06820d0c0d489f1227e012c01a820504060764282874b0ea61e7c3978a190116006c546807922ba2a445828b15149215d4071838916520e1a548c079150a2d3c55591af156128668db83ad13ce0074542833f0686466c132824b00ee025c5658167153d27c68db83a913ce007452f91a90a2a0cfc1a189f3042e2d840ec87530e5e463404989f100ee468a4f8c9e7003a297c8d48515150a2d3c50c8a9113e22a4c021821701723baa8dbc9e7003a297c8d4851503ba007452f91a90a2a1d4c3cd8361154946668cc8752a36b44fc4f951af8aea0eec1c349e7a35e297a00eca8514be00c400e83410686279c025820309fe0d9455249e794be008c01489e6a3670eec1b6400585b600128d4d1a915a146c629a85588f431e841c347618ec21cbc8ae51af950a09348cd8a8d04a2286a8d6cee9226546ae305841aa3530d0454283430a86080c0078fa5154a2a141a083431d2a087c4f98a5f0a420d0454283431d2a087c8d48543040600ec1029186a33f467c0ed51a9806200944f651a78a4a1ad48b651a584e2099c8d1c57d049546860ec919f8ea61e6c1b0519d8be2157a38bc7a50e2d466e19f83410686460e1229183048546663928ee2854b038415251518a5245428cbc02d042644728cac5090c4d464e3058f50a323010c8c3d18706c1463e1a0833d05ad463603c8092a3171c6c2ac51898b0e022412551878f3a1c9c032518580463bba597c575070d2ca61dd8b2f08ee2ca2524cb2f02c629225b0c0b915712d5677481d8969f0d041a18ae98a9a015c1014ae395c62ba45aa8651169d2ba632b865316c12b8e5718ae50c9e2ba28c1c505002a080a8c0c51b03ba3b7475050f580f643d404b517f8e961d4c3a7879f0e5e1fc41c3809307c616428bec07b22e10da629a8368a2f7177c2c8517988a245de026837ca2eb01f42ba8388a2e701ec04b51718ea645be3978096a2db182c312516b867e0d040768617054945a601b8fa48edf1cb404940058006001411a876f0525459e19f8343207545961fe80cca03f06bc0d1901ea2c7183414f5161860225ca8afd069012d457603c80968e5b1cb43a7515b806e40e28acc22122af06bc0d18134a2ab182c84651538d6218a28a8c6b10c59453e44a8893060622821b7c53500860dba8a6c4511ea1452e22891498a820df28a3c03706c945162968f7aa287149c7bd51418c163d7a89fc341068644f602581faa257170c2f1474987ea44aa19bc3370cd21d2289dc1a1034e05ea89cc975060625ba89bc705201706ec80546d98f221b62434d13710d226e41f1886e90d30f941ef8868a26f21c44dd83e1139944d6283837b0c2b104c23346118c2a1842349c6690d25429600d8f8f214944ce01681d4a2631c3c0e883ff09e944be0e6810709e61b74232512d83a20ffc895c70f1d4d44a60d28494a0c702848315127820e04d2892c6dd0dd217e2891c083076144860e58354a23f008c109851f223b019488dcee903b544660ac867f0921136e37c84daa22f028c052801aa22b052c0a4907180de41c2889c1cd1fe31c2c7f84fd59faa0d3a858c1d32161444632182c4a21f071c279510d86420d6a72dc6df1cb60a2a885c63b01fe0aaa884c2131961441e5cf8d61042e327a882c6350555440e5fb825f196144065f3825f193d203e310880e97ab05940b38bd4911322244a4849d1119222624d84a911113ede2ab8fb6a1ff32b46df825f17e543f60888466a1f732d47398dcca1f303ac07381b2a1ef06047a0814b049143d62518388a1e70cfc0a681b285f3053417c50f1829e0e44249467d8db619e433e8e7f0a1543be2ec80b307b143b61288a5e9fc3052c0568fe0a1d732845f482511a4943a617090e906993f4e11882ff0cda051c7e982e121d31de43c450e78afa091a837c31f20dd43960df8fd288f719b423d50e3864e4152870c14d1e9d437e306862aa1bb12fc0e38f408ad306ec79687051e261e1c1a745678ace13fc2b450db87320ed286cd0471d1b3a3405f50d7815e07cc14550cda19a054c14e50d58a52189a85cc5d92171434e0d682c4a19b3bcc866829ea1a3161412450cf8cce1a4a866c6150921432e3728eb905813cc62528f30a1930c6c7a050c7857a18fc15150c581c20a72861c11108c9430625286691e633cc47bf8f22a17f041c23244db89b63dfc34850bd9f1e0a2a85dc1ad1d3542e6059828aa16f18343af50b587ae3cfc7d843938726055c24950af871642ba859c153036542c638984f4a15f1b6c36f90ad892642ae0d38e98a1530b3c78290a18dba1b7c85050a7903a05aa852c2391d35428e0d38492a13f07a414382850dd2427a850c1e90516427e0d682c2a13b153402b837ca0870c548214fb181663ec284dc0930e621e7284cc71b0f2d425e02d81df0aa208aa84ac52506c9424e0e3903ca0c30cfc83050918066012400d508f9c2a31bc2238e04a11b14943154fe78ce63f9a845c5ad0bf942263a0816a8967053c25981809f9b) (q (ReplayFast.packedGroup 6 0x1b9c30c8f74963719dc58d4b2d80aa0de2593c1a5033e05f258dc14f081e12dc2484b13802e042c89a4b0b8afe0e62580c5770a46142a578c4b708392bae2a2837a95cf1bbc37484d3021e1194572c05103652b860f782c295b708648844ac39b4e2eac05c8bf2868f0d1c78a87e8957b070c05281b2956b11042238c88955f0074105820715c92aa61048eea9543007410489f2953b3d5c72c8200952f06ac0d48a8f8c220a8a26ac4d5015206ca543c54d1e112a0e1918f268ba317442854a7b895e0e2c53bd0af09ea06740d0849314e71b9c74c4a69813a0f947468f22866b1c1c19a4a3b813e0f8c2e083be9463074c38984f294531b7c37386b8944b07243fd907109a242ca509c1d107fe0332504c3f3140f02a44fec1cf0199101e3ef87911df50dfe203852d228e0dfc51d47ef8d660cca203cf790aa20dfc2038a290aa20dfc51d840723a62aa2391c60d0c4d0dfe5098a09005a14543f7837f144a281c39189fc940f4744016851508621c8c5034a2594264744504802d0a2a289421e8431167a04c45708215233d28963f78aa894271fbc55484cf09a6111c21e847316ad28263f78a0914d2111c5414a09941247445394a098fde10c453447ef9412140c2968f590fde2a0c2198a728fdf0dfc50485031eb214b4547852b07420e9c3f78433142528267bd8a0894272c9c5188b6304be29ea3f7c515144a2c6c5968b4707761fbc7664a0986fe134c2688a871426281c2138f791411284e0788b65142629cc2138f7914ed284e28a8723842e3b8c391874d14252a3e5478b5d08662d02547c445085a2d22543caf108311e968da87a50ea50dfe26984d5155e0dfc5434a63863e1af252ec0e101f5296e007836494ab077407ac7530e7a03d2509c21703b527e610b918493eb086c7ad47a78e4e1e9a4a3c0412239250e018919e8dc300c41b04407880e298a205c01901f5101e2038ad513ea2a3c2058a5b0dc2134c26a85370a6a2952370d1ef13f200a428a86e11426297410b8acf0ea61c943cd80631e3a02e4580839b166d1b8626a851523de27e401484cf0dc207643a9874d0e5e1e6c38d918d06c2156405b8b010bba0e6c4348b368dc308540928ae6881728ec547840723de27d44fc8ad50dda1b842fc826b1586145420591e9155d102e2b9853508162af41cd839d15d5102e26984d10bbe3b4c4a1840b128d2a3e20391ef151d27e612f8251152d27d620391ef13ea094454749f580522b5428a89f50f3a0d8454e49f589a2101c26a857b0732005403b801100522b5428a87310eaa024c0ec8acf016e081410a89f9147604944fa49f980ea27e254ec40707462aa2203c4071476298c550802915aa145455a8adb04be2a742b8807b16152a7650c8acf042a2a744fa4aa180522b5428a83ad15520d843ce875516722c4c5504b39899e13448e64b1384b647ea54ec12515392c461dd91f494f7143c59c8a7b1d960eec3f7c7ef0f3e46ca585c4cf09a21d4c3a7872f0fe2025c2ca8afb82ba1a0c2614acf8a2a3b6a544c51503b1297626984d50086010452acb1106fe2a22527c57d0491290e0df8707069e3bf47c64407880e2b3c52a8a4f14ba29542208a42949f297457d842b149d2bee26984d123e12bc60098364959f2b3c20391cf1ef22bc45ab842116912bc656a864f08562cf2561d1cf15852bae8ff8ace9517141c1bb4a7b89a61354545837f1625283601b84098a560d92203cad523a228ec8ad8af100f647f45a08afb0a2600ac1da8423169a049c50683610f2a1e743cb879f0eaa1c6c53d8389080e102427e800d0a6a48045854a7b8a5213ec2b58a7b042e07642ac824d04b617742dc86b315d5480601d84d309aa0de28fed1fd23ff10a455451fda3a22b0a590c57d0b712bc68e88b1b164210a457851fb8a2a00a40ee51f98c1a47de07082a2a1eb148487a51b78c1a46da8fac0450a720db28f9c7ad236547c620c8f590026140c1b2441f8a12107a8f7c4d109aa47b60448587073147ae30682a2a3d3134c26884d506ee0de428280150731479e2d58400a3cb06e48f1d1d9067147862d585f8a3bf27041f089b4a3bb1c142e081bb07c6476e7e2834ea3b31ff42f251d78e0a0d227e2cfc50f1947568188690a3a7108c51291cf89a613448e751d18c163d628e7c0e30831473635b81790985443e0268378897f1c2c25f910ea0671bec3339032a06f0fe481b51cb898e129431086651ede1972770c7091dc1472616982c2a13342642ac51c7a1f2106a8e2c25f0f9145fe03d857122fd45ee37485f69da73b4c8bd51c38ce612328e0c2470a0a07fa8dfc3b907d546f605c8098a37701ec04951b9825e04740d951b785c60a8a8d9c07b236546d629a804306d946ce2b8838693cf14d44f34f378ae6096479b51af855a08028d4c2ad054143f632290fca1eb00c40ee4e9180f615c47488386a1bb0c7c86e4b6d8052008c5b6429381b20a4c87a81dc8eb31d643a651a388fa3d7a8cec135044204da8b1c70106962c1432e50f581a21d2a862c60b0c5541fe0db907e96c31ad41964b4f81aa03d2594c5730b292c561818910960b1e444064ab98e020d3a494c30f1251259e19f8341067a25944b3830111212aae2b985909527148c8ce4a91867e0d048b14a85867e0d048624a1984be07624f8cedd0b21279e02191b2803b) (ReplayFast.packedGroup 6 0x463478e4cfb8086010467d52fd84be3f8a966c617259903261f980c8a5f7146471c4d379952097c5f8425784ae4bf24cbd2fb115624ac182899684af095c69b824f19654bf66928d7704a632827ecc70323b13f163828fc51fb14bee97d830b0602249a97dc88705fe229a97cc1b7069549ae9358132a5ef303c12f8cd0a5bb1c0496e834ea5eb43e420c4c7f98fe10bc63b52f38e0a0d3a978cd83221632b2977cbf70ca22fea976c7050bc5208e4118c528ffb1ff42f052eb9aba36f43288dc09f831c0c7e04efd837e1c1c26f8efd21c94ba61c583d4a4e71ffc7eb503f9efa49cc7a7444d8c6611323bfced30efe40fa973c07104594b960d281ad01163a12376c6ef0dda160412592b5010206ca971c62108de129426d52e187c2269a96fc4bb07f20eda96ecb050cbd4b6e40f90fca5b30f844ad52d78b5e09aa96ad18904d54b4e2388136a5a306fc26f45b38b66142a914d22900354b3e116822500da080a966c0ed08394b2e25886b8a593444c31452c7a526119a1a5c63505920d2a885c52122154b1642f830f104d4b0e0e68ea6a58317a494e4b5596aa019295fc3fd07614af614a832ca57703b487e52298dde1bb40729228a57308f404552b78582086c16252b5810a4aba959c62b0d710d2e380834a9dd7008c77552b1930a260424d897ea4d3132c93452af8b02092a956c1d11d4d4aae292925ea553149c92f52a78a8a0dda952c1d109e547a60cf91e8a53713fc94d52a395c20a62950c26b04e20c6c125529f88d626a294ec52324bd4a6e28085da9123482c4485299911e0c3c4ab528d8dde1b9c37686df251948ae37786ed04fe0a049154ec58dde1bb4940924b1d894a5e007801101694a5600780faa52701441bd52918b02091a8fed18523f94a3e04281b2a51b3d5c101528b87ba444a944c2a305894a1e3288e4ea4e3067c93852858b5647ba4d1c66713454a0e0de920aa503160412245d3802a02bc2e948038a8a200a93fc073020a0b4c7a6527d87f23a9a935d26b027149ee2078618a4f306f41f084de8fbb06dc18787dd160a497293bc5070a12176a93ac4c10b5628a2086c2c1057e04340ff527382aa091a938c1ad0199499e37386e9052e499c162526f87fa032a36cc6330db149b62d586b8903b12ac40e526b820e11ca934c633066d499e0d282faa4cb070c05483f30199498e2bb85b89027204c34852618a7a158292fc53d0abd17462ea85d0a4bb1bd4310865ca4b711ac49a52598ee24614741525783d6016292ac46308be043c1bd52538c2e142a854c2cf21521b1e0f487d088f324e41ef893281330b2404c41478cda051c23c46639d12119232fc6630d8e197a928c14f02f9493e3108690a49b12d4249523188ca48c422f524b8102091a924c3fd0bf52076348881d02d1033e7fd80cea48f12e47f6524585c60912921c6ff09bd49062d3923f87f217ea91ec019002e02d291dc111058903fe07f844e90970f941ef884aa47301341ea5237895e13ba91ac1cd1d4e0eac279523389520c3c8e85231821610727e4c493091a054c20d47938e0e3f243c9522f8e06137a916c70309b148ae8fd81b2a237446c02f522981d206ca554c0411551489e08882c2a44b14b41da51a18062076a885c03123413ef60e68fbc9d573aac885520581d24812911c1b7061e1f723e2c7c50f1148860e883fb0199487e01480950e5b1cb40ec50a78286429c867521da412124a75ecebd0711474e1bd80af050920fe79591d2907720fc41d921b87be20f28e9d1d301994866120832aa42f207c1625215829605541985213896a1ae2908c15905f5483e02b81fe86970d2c906cb050cc1482e31a8b48a3f7069c8fd8284a41305640a78330a40f015422c837ca40b0b9415152038e42018a8f7c6e70dbe47ba900cc79156a32328ffc2d50acd47f6098811908c9414e0df905290070f1c02b837a8ee311c485f4189900620343b88791055606241a551fb85d202142e951f185d209228f7c4bb0d7147a60d680c6a3a702a42ed51d19f1a3bf43c950538e0e414c3c951cf839e3c128e6c1e91eb1026631a8660812b02640018094a39701347a4494187c225028e4c0a70509471e13f85daa37b06740d380c6a33f070c0bd518d804a1e743938068a30b01341bd5135a1320d82897c3c715d5447627084c283cb09cc0f2510d8386031a884c015048d43c613f82449553008c55442938c0a0a4a861d1d1238d19f6373867c9e6b15fc79a4ec38a323b0a1a3c1bb068d29262878a48a16700ac1b04b498dea2d22824c01f2379411e8818dc89ebb44fc7ae4b018a7a2c0254bc0e9152d29a60de8a68943300a450c502d805a076a770c33f1dc1396e0578e5a9e1f0c447875013837a404a7dcc4a11f71199626386648dc314843704e3b84b238ea7f3c7111e092b860868ae0959f008c5674f59820a47225b6c03116d9185631e86149e4f11c48974f15896e43c276dc1b7209112ce0e384b29da706e48234ecd896a3f9a741c1cd20591e4e383879294f70fbc53d44d189a23a0a765c19d034e0332746c32b1c7f0ccc0a682fa9c7b144c78e4e3b80f215cc1194c8981ba03ea5b1c38f015a0f525aec64521852d5e29e853f0de12d360e2910c969311bc8e54b47938e21b41f089b69683053c2484b3d9c7e38f423b8e3a9673071c2784b378dd2)))) (q (q (ReplayFast.packedGroup 6 0x4e249c58321064e4e0a9c5cf3f049214042be905ea71312f459381c726f204cc0be814d0296069c1458e9b001e4e2473e8471213a4e1c0c1938527054e263898b4d20060b44124850504014e1e1f790eea70b12f4385832704921404284859f256719c49595383838e12f40be93791cfa11c40d3828b164e04cc81b934703be3a6c0a7814908320b1c234814b029a060c17e832b04760e649be81e90313260c37e897d130a25d44b48633031249729bed37d11c54e0624f8dc6a6fb18a423b8984a6f30d0c0e384cf26f2044c9be814b015606ca9bec1c7097a4de409384f30dbe03e407b937b80363e3c025828aa6f312f481b81c7030605f40d3814f029605249bd8f4b09e60fbc23881311e0a4de419393811d36099411d839926f94e06314841916164df41d48822a6ff01c400d537d876a450c01a801b00da012c47190db1a0a4ce29bcc14f029210640a5814d034e060c8fd937900963a6c585937d076a00d400d537d83060ea419586b310454dee0e384bd02fa069c910814b029e053459381830dbe0a2c74d804b26f613c409b83ef043601d401a8fd71e7e09242be83b49faf09947eb537b8dbe11c42749379213a099411d83d907320eca23bc98312fe155c3108476a6f33cfc124857d0a023dec1da53499306216c934c3e312f547be68e86b923de153c784525780da495a86dc55713052a2e07c8a8b03e640ba545c2c51cbe47dc54580589faf08ec86d4e6b838e12f427883fb07de13cc37186db0dba1fb43b88bc32526014428380b507263d7a725c2d31cd539060dd834c8db344e44aa8e4112de25f42e192690f0d12ce23881c7096606040a48419130a1bd4314895d130644e419d85c312fe25f472084c90cce1b62720c97510b606ec7eb44779c82394c23b8e4aa0c7170c2f1876504f5257e2e39063269209ea4aec62112ba257c24f84051c91076e082813281eb00b407a81daa6ef06ec96e53759b5231442168da4a6e7188449e53718a0e18aa9b7c5250abe141c846536d8a5246542dc536b8c16105a9b4cd7f1b52110c62853678c0e42329b2c22326c7150c2af53618a0e157a646cc8d1c6d4cd699a9315a6364c529afc91326bb25d41868984a6b7141c9495359888636029abc55723b94d5627f85050b714d4e03a8047009a0f6289bc3e3226d4ce66b09339193d4d461be80511d312c564878b1512394d3e0268074a61f0b34987520da41a0d3a9a6cd851b6610c462b534b864e16dc36050a7836a0c4404890a6a42f15e42dc50e98646411272ec6e70db617e23bcc11116ba3ad490792168ecf39746b642798dce1b6c2fe418b820a0b120c3c2ff04621c142e1818704f2062c0c890e8830f1d9c78987790f0e0b840c38fd6a6931ed43b44ad58ab61574784437f86fe2b52803c705200e0d222b1c5410ac54d1e10e8566a3cb1c0c8f2534582c6059c6254fd19fa22fda9a1c8ef110a0c0447849b38e061be44d9532da65a36146e3844718ad4d065fb933f84a234d299ec51321654cee28c90b29fa706fc7e951c78b02471a677c52119dd4bee2c592faa1e316048784b138c7a2c4a50cc51b1431491e3399246a44f1914913520f8a9a483a30ac10b0c293c5633d8f14a1c30c7c8704fd99fb248ba682cd05040e32c2991d32313230b2c1668990a61717a49855339841633d299bc5450a153ba6688820b199539de97586530cae372a73ace751dd239dc1288bf8a61311bc9845335a62a4cce21d843d18b94cc60268aeaa65f04640d94d3f8a7a176a607ccd1181e094469f531f995a36f41058d00a30b15141e69184a62f012c6f94d3d84a234f24a1c52112853236725843119193da67b4931f18713da621784471861208e98b88231ed14ca69948d74a65b4cb462e844118994cb622284431b154cae6548dab041633fa994cca1041633da993c0a7018d4c962a381fc9f6b1c0c7da85e2a64723c416488eca38f151c8e3447988f224ea990c92b066a24e2976c8f1066a23e2814c8c90592231a774ce7504a639da72acdc91762085c6594d0fa3d23d32676c545078e176a670c8f311f20f7c47d4c97a3d204d2631c8f111960c2c4424bb997723f5a61acfc113592ee63ff92ec965f01f45974b9b99c230d42198cec9733317c634842f18c5247e16682cb123d2e5e1098b96972743d481486e080c3008c0308ee903b92e1e28f8dcc9707325c5cc8b931706083c5c34b99973208541038b9a97332e645dc4c979a1e08641068213192d343e6878c910422331a687c2170412343a677c5190a2633ba71ac5150a36148471a4df38a8e07fa5dfcdcd088e316a5ccc20b17312ef672a851f0a42362a5c0cb81088e10c46f94b819bc210cc6ed4b79977a2de45be842f17012ef65de844708622f125decbbf08662ef298fc43119c5446e104911aa63b177c5d8531b9b82111c62a53159b16360c21f8c4c9ea73d4c5d7931517093d4e98d8f53191d4c6e10b82091a094c665d7821517094c5e7b48433088e360298ac21704162e5a66accd5185a10cc66e5313975634041048caca62336b41298d2ca61f155c96e530d9ada397449d530b8a7a3cea984c46b13814c1e5d58cad042e36f2982c473020e119a8f1c70323c523d647c846d11e94c0e47c84a711094c0623788f8a237010488d529184fe4a4288dc02322354bfe742813aa31b) (ReplayFast.packedGroup 6 0xc9c9c74a8b8a02142495944b3824e045c094905f1e52053c0a5816d096616dc2d881a904862a2c35e86e50dce2a5c1609257045a4d5a545c5b10b3e18ac28386071d3d12ce35f86c10ce219bc1cc92250c55062625986dd151640dc25e818906ea061c9108477169a39ac0a6814b0656090c0c180f9024a418c03a804b100e4d5a5a6c18708ee071c25e9037099e2d340a690f302fa041408181151fe6432c92bd3650acd47be2a18222a19708b40fd92469fe713fc1019378969b40dc2598a8b030e488423b939689672a2c81b84bd0312061c9108477038e133c2798b4d065612ca5a6c14d21e6045c0be4a8b831211dc0e384bd1e5e42c418b91ef02fa052c1219392831306243898b4c831312f40e390c9030e488423b903715163fcc25e81c7030e40dc267818902fa04a408b905f836600740ef93788313071c23b84bd2192052c8d2816d0292053c20c8375030e488481b818909d24d249ba4f4b81722fea0c4cf4b0292053c20c814b035206942348ff3097a071c8648477206e133c17e816d0266062495a91890496141428085090b0a157c378937d05a6191a0c4c2c704d60e7c82f82d303122a4c39a8b568313089c0ef8188a0bf159c9be4ff3897a061c735814b038e432423b8ff320be168c125826702da18a4996506380da41ca82fd2d507693fce01a83650a5614048004fd78a020e62735c1c7099e05f475d81270dc613ca545c1c72731258e73e817c86eb061c23b81c7097a40dc26783ef216213d47f984f10dbe0f6474c909d071e0e344b18103009a0dd4879824b151609ac2da8fd695170cac9c1818292c70fbc0c384bd038e13d436f8e99071e0f641be902f02fa0e3423b814d0496060c7f984ff0a0e1894858832b04d60e8c9964187838e12f40d3817d030e02b436cc0b1205d061e0d3895d030e1b6400a837892bb12f40e3817d08ee11c473546d9897a069c0e3817d01f2061c041938b01022a2c8f78e69036206b404d8477206e133c793905f09e612fc37986db0c520e4c36c83a904d639d449e9373270224da36cc17d01ee106407c938b07ba0bf41da858b21963efc092895d15261b649aa495d844a077c314898320c625744b150cb8b1618a41ee813b058e1b64865929f1306401c2e085c312b5432e6e08d3117e632b412893728db3432436c505f897a069c0e3817d01f2061c041938b002a03dc73481b1035a11dc81b84cf024e04a4274905f076a432c11682230a862a4a865d25703f607fc7ab86430d42432c80882e70e69417e0e384bd034e05f4094812701f2061c041938b010203dc1b28527075213fc116826b1f2a417a9c5c3b308120eba0c3c1c7097a069c0be8a8b08ee02d40288186951712f40e383fb09e2049c0654187897a3c9c7348187064e2a2c0e381a702fa47bc0d881ad08ee40dc2678abd27164e6627993978de61b664c186d913094e366e08dc7086a362a9c5c04f034e011c25e81c702fa40dc9c1c12926f3088c92bc567248f3d4c4714187951612f40e381a702fa47bc734847706563f0c05a8051030d47be518812906b9061e02781a7008e12f454581c702fa39a423b9037065612fc09491ef248e088c2b38f5311b2260c47788cb11ee23c43368186a0bf071c25e817d01f20ed482f852704463d4c73a88caa3df1c2c0e38ff1097a3c9c0be9037073e42ec1cc85050a0214242af862b23dd42ee268867323261ae2545ca8b038e12f40d3817d206e42ec92b8399223219fc17d902f1a3201447935257897a39a418d8a8b038e069c0be80f901ee06c4267925706ca149c2959091205e39d402792a79ea6089c4655257a06e12f40e381a702fa39a418d90dd01ee06c423b84cf076a0ebc9aa83fb152602d4848804f271142ee07b81b1034e071c26785050a024244817804f1faf157c9c44a8b838e12f40d3817d01f239a423b8a8b0636492c87385010b0e417a545c24304964624132850120bd11de7eb80f701f23e3c7eb90bb022e071c25e8a8b01f20d0c26790f30366052c0b6938b04e216dc7eb81c7097a18a485d9037099e045c54590f3068606cc07c814b27163eec238921924ae159c11d814f270e0e6407b8419130a11dc4715219a13a0a2c2ec92a6a177071c25e8a8b1fae03e407b9379099e28c427984bf0dbe3e3c85d813b1cda04ec08192ff214a486285dc28b022a3eec86b81eb05ad2a2e0e38fd701f203dc25e8a8b02524e0a545d379097a071c54584f302761b7c85d4a8b838e2a2c7eb80f901ee0d0c267811704ce05b47c781b29f7703e407b83431f1e06cc0a5902e95173f5c9c6812906ba11c407c80f726f240dc0e384cf20561b7c7dd80f701f204a48158fb10dd2045c1a18f8f21e606cc142814b02da40bc54581eb26af4c8c6918c9f26ae093c6a8538d9fae03e407b84bd038e4e0e27986df20553f5e9c186df1e9617640e384bd02fa052c0a78b0b26f239f42388b270266060c81b8fd7271a4e4c9c7939587521acc9965357925624ec465884926ae24ca9c9c17d029e052420c862910464e461d4938f9cea244a9c6c1830292052c0a78327034e0a149a3841904d60ea401c937d03d6006a7ebd3830bb2071c25e817d0296053c9bc8b27030640dc91591c71fae4aa49c4cf53044e238a9c1c1c7097a05f49bc8e7d08e2052c0a681a703060a2c74d909d270e)) (q (ReplayFast.packedGroup 6 0x111c2178b5b14b22d143d48451161e0da438c879506c200ac51747a981c6132c2638419095e27023bac3e90f521dd455346d780561b5a3bacadf0eea2aca3d4c9bb07d22b7c1d28aa70a2211042238a2b14a600ac1b087970f76049c3d449e388822d2a4ddcac707d22b7c21d8aa687d32b641d683a300ba2b7c1f487b90f3e278c03f8a2b088a26ea4f1cb1f088a451c52343e980ba3dec56f87a9088a26ec1f4877a9377451c50a47a994560fa4505477ba28e27aa1f4c4cd098e02e41f447758a22287439dc02b00fe1cc63d483608daf288c5408a1f13d2141c36b47298e164ab236bd179144d1b562ef84cd098e0f9c3df875513f1025626684c707060f9c3dd87aa80bb017404a85270a561b5c1ee85fb0bbe1b5236bc52b15b11b5626684c9098e26ec4e68a7b13910dae26684c70bbe0f9c3df82ab8eaa3b3a04ac05d15be149c53f8a2d005214ac5af825f0a1a133426484cb098e0d8c155815d0b1a2d6434284ad0f9a1f3c38c87310eaa025c82480951432001c50780b7040a0dac9a78b0c8b1b132426384b7097a271a155ca2d00522d7c12f83dd05560e84591853ba2fe3b3a155ca2d099a13245ac83b308562d0c15588af071622ca155c1631d1e295a0ccc5731fc5017602e8aa681b7133426385df08560f9c57a87b90e320da45768445086e29048a68af680bb2b7c02e80db03310a3e26684c70bbe0f9a0ccc503099a132421d828f0f2a1e7438c879f0eaa0da40cc838100fe0e1403b807d085e298429d82ab155914ee12687c915010aae217843b15822b1c280845105561b24124844115290aae26484cb137d0a3e370844114f10666556843b15662b1c0cb842f1581065e26484cb08a2065c1c589be832f133426589b481b7017456f85030a1a036c0cb802b087610bc1b087950e321e7c1b4807f14e229ac5368a7508fa114420b4197942e036e02e85510a5e2874286803106c21e543cf807f074a2aca03fc4cd09924eaa02ecadf0a06278c569852314721e543ce89e50f3e1d5402e8a1113de0e0c2178a01140a11f47af89e9238a27aa02ec7970f7613342638ad907d20f9c05c8a1700fe01744a1407f888e132c3ca8719099a0dac3cf8383004a10bc3ce87270a061cec88f8065040a0824510877b09961c64266836b0eaa3b94068850d0dae1b543688193032e01fc87a82530b1a0b8427e828f0a761dd4155407f89961c64266836b0eaa1e7c1c1850d085e43d436b86d50326065c0cc82530b1a01fc27e800d01b61ca239dc4cb0e3213341b5879f07061434012842f0eaa1c9c28186d70daa447c032820504121cec87a858d09fa28863018a351446468c5104a35948a28fc51e8f1914692a065118a15143e4534513428f8c060a3a51cc50d1e3a28444f780311d2527964f28441141527963ca87190a061334265842f087611042238b4b167e294c8a693a51611278e56f89e30f2a1b84223843b1466049c53a49e3885e278c3cf83830a062794093843b08822d2c59d91a3163927962238a3893c72a0421786e10f2a1e7c38c89e30a462d149d889e5088e29624f2c9e5099a1324262803301c6006c03b8385275e2c929d8c4cd099600ec026836b161d278e54086e10f2a1c6426684cb088e295c4f1803b009a0dac58649e3885e2d0c071803313c61b843ca879f099a1324262801b00ee0e1459193af810e020c75d4a8194fe148c5404383899a13242b8838280c7018c39387be86d313342658368a75b085481653ab80f60e129d4c0e300354e9e38784eea74b010c1b54799899a131c3cc53a38c0a0a429a5c4c126954e8638683569e9b01ac7a6539f8ae20e229cec5c1094e0f7c8f2495f8e060ce2050c0a112bd1e4e0df8792a737462474c48158b3a20529cac05727294e660e684f0a72f1c3c2e684f503420f6272cce5904054ace38885cf25664a7a9cac54d06f54e4e3208464a1a30bac86853858b9e3ab49abd357050d4e0e28285010ac94ace95983f909ed4e06308829ea5671c448018f2f2702173c38884e10bfa1adc73f835d099e0cf49598565206e16bc5ab82eb06614e061fc90b0a6fb184c30786f0a6f318f4378861308cd4d5e05582488f331b843cc83e6a6733d242a0929300ae3ab296ac54304014ace86e828687db0fb43ccc7bd0f314a7e1fc85fea44b182430386f0a1bb08747bb416b836a0c44048816aa19719d417d468d8cce127c34650638376417e186834c9f5f02847d74ff38b8e07843f44fdd8a46157a2d9c5ad0bf516862d085b29d3f06ec74f41d183a21c4c7824fd5a3761cac8d94e9f9faa030254bc3f50b9a1c3c2ff40698e0601a24aec6fd07ca01a43eb87d9100a1f9c32c84778da61792034c1bd07ca137a033c3f71fb90006034800100cd062627f850324aa48c420e801706f5061e25e81c7030e062408384711e4e257427984bf0352053c0a586dd08c611dc54b896301f245047af850306ca4e34682c62113092a5e02680711e2d11de0e384bd031211c427986dd1462133c0c3810721e63c9c91084770ef20b5c741813701f24d3a259d3391a0a08541078c8e86eb15ec1cc418986ea061c9108477038e12f481b84cf03123fc425f870b21ba12cc0c19395152d39ae2a486f0969b2d5c2af4a97897a133c0e3903708ee061c9108375031212fc38590dd0966060c0be814b270a) (q (ReplayFast.packedGroup 6 0x428e2809194833306640ec49678552259a7edc1cb1fb50dfe1bf9224a0cb134c832509b8a0e140c2b25049814e40c60e19164a03310442334f9d8e1e16bc7cdc3f90bf92ee61f18bb893bb07144ee4f1f81ba03ec08b8f9c9a87348c6a182db1aa13b9601993a888ef1bf43c5878d100a1f9c23b86609d8f10e421b8c5c9d271bec0a184a320fd33d604f913686af1c441ab4b9986464e825cbd39516b92e069aa8f3a96bf1c448e74b058486091400c8b0496a74c9474a85fe96a313fc7cd47fd87ca1ff47914b45848602049474b43859a3bea59dc20704122e7a59ccb9719e92c962e180698e0601a41f291d8961f11fc20b453b8a3614ea586cb8117312c1628285090546043257fc62111d52bf696690fc81b303649d14ad38dd24c5c1614ac78dca119a1bac3af06ea0eda560c17904e12ace211843b183914ee014825f0a752ab628285010abd2a5625e8b3895032d74907922694ff0d0c38785cf0de129de839817a94e70f048e54a6d804e058404b4a3f8a3627c450c4a3d8a6e156251cc26522cd28d60198c8902de3aea517cf050e22159a516d345179e05945f44a2ba0d24572513c0b91e3d288e03c800c9443426c78e4a1f88960dba50bc2d51d8d28560e6813694231c442fc4a0fa41e02cc9ca44db895206e426d45d78686175c37840959eea17fa02ec3dd012a4b2402e4a058a820dda4f5c4b11d51277e0ab8a1093bb0c8482e49db820e0a3e0e08134812b261c147809500ba0f7485786a70c51262e10f8566851f025414786d69313073c1aa47dd8a4a157a147c70b051d1eae38486288f5340c41a6479987a6277474c43978cee142c1cb8492812b0f7404a8ff5051e12ec04a46d585921f7232dc6090c162d0204ac05d0c52132426384cb012a276c02e83dd096a132426384cb13b619cc1c58fc90c1627aa1c1c54122ed02561c184c9098e271c04a81a107ba11c475343e9960a196a1c1c095034e3b34147c62900b9025614783dd13be0254147838308a201741ee83cd13d60f9e25a862887070f74974428f8daa025206dc60b1785025604a84c9098e0f7496189c6812b0f744ef80db0716025206dc05d07ba036c30585d0812b0174296852507ce0a3c5778afd0bbe0252147c28f07062c8c53685df0f310a3e3cf87950f561eec14786e114fd0f9e02e852915b1036e374898b08c60f34502405d87ba0f9c1f48989246e0fa44c484af00ba0f741f383e913121b6c56f84f1033a283c249405d87ba0f9c1f489890f521b7450f80db00ba2b7c1b284af001e00dc278819f08ca3d2450a47a993120fa41f38adf099a132c1ee8a170c421ea42778ea7096206844ef89d48f532b7c310898907d21334265870b0f51287e4c48a7b07d1285e4c483e907ce0f7436f9236942b2d4421f8a569423054c00d4a0f941e10ec21b842515f211f457a4a0f95ee10bc2208b3b08fa2d2a4c4c4cd098e26244dc49ef881e18f492a498987d20f9c02e8adf098e0f744c489ef081e174450783710a160e5c74c81a71d9a18844e74a0f8ba20f4c1ec8397035a282e9c9850a93df132c26389c09313132c26389ef131128160d281ad14e612524f7c3e907ce0f744c589ef0dd21b9c1e6912908c527be1ee83e913de06b44ef49ef87ba0f9c4c583e908c61b944ee89df87163a624eec1a7079e12524c5c46108be06b437483d8898b1c2c25d84ee87d31b5c1f38adf09920f741f484c509dd0fa636b84bb15be13241f444c58e160fa21f3c4c9098e13141f3898a8f7b0f4c1ea86e9035a119a1f3c9dd098a0f9c02e84cb098e27ec5028a0b13de1ef44ef49ef93ba0f9c1ee8a0f096a27ba507c4c5140a132c26384511381282e26584c707ba3a641e981a708a23b344ef4a0593ba0f9c26289fb07ba27ac26389ff896a273a4fdc62115bd27be1e983d50dce428a4f5c48d091e1b9c85549e582b240624eec4c5130f131c26689868f7b103c2e847a994f62752262c47115be131425784c9099612ec31089dc898b11c43d483e707ba29dc1ee847101b6017456f84cd099613144f287bc8cef19dc33d850a9377173474c43e787ce036c02e8adf0f7a133426589eb13760e2c1f383dd098e274c02e8adf098a27964f2862113a927ae4dd84c7099a0e2c238898693d31c2493649e59fe21c2c33981a324da2d324ddc6d50f511efe05483d88f7b2d64220844515fa451c52b47b98e1e3fd23d4c3dd15be132426384cb13b6188488989dc87cf132426583e7137e133426584c7095e0e2c4e9477b8eaa28623bac0a91ff91b5e26484c7138d0f9e1f386d58992131c23889c687d318844e543e7899a131c257838b130d0dae29f863d0a15036e06d8adf07d21b5c55340db81b60fa402e8f7b07420f9c2ef809506d629b21f3c9e90daa285a06dc0db07ce0fa402e8f7b0f52282a1f3c3e915be01741f386d5088a0d9401b8a3287cf017456f84451ef61dea06dcadf07d21b5c57c8adf07d21b5c2158af50f721dd42ef84cd098e036c1f385070f7e45e43aa89fb13f2299a3dccadf07d21b5c2ef84cd098e1ee43de8aec8f730fa42ef805d099a131c7bd83e70f721c641b489ff0daa29aa3dec3690f461ef41f347a98daa29e23bacadf0c9e2b1a36bc511051e10ec3dc87bb0e321e5c1b484471d263c7421786d687d32b7c28883e90eea2bfc21d8b530882) (ReplayFast.packedGroup 6 0x31de33992128fef32145e68c768f6f02747b8476b8946488a39ccea9073108460de809d0e06170c3db87b320b21dac39c87f71e5a09ec06080bf22561794020801f0ae6143c108901c8f5f2ca43d791748e831d040b55481896e053ca3c4ae58a4616e202ac05515c9429e25190a6a0170244805547fa12205f2a3ed07302f951ee0448587048d51e60e1817ca8ef07047b0817aa8eb02c400d547386163f32a38c1bd25c5488e0a18f910f8a488aa37d20f07ae4e527b8c3e5037a3dc290dc3e3243551b622f8b5d0c7a0a8238bc71706d951ae2a1854100b2006a855d0ab272a489aa34c50b0fea157a735c02100c915162a28e6aa8c31a1427c4c8f991e0ec253ec01d14fa083c532545d8dce17fa0d5c1a903551a4e37d8692a84f06ec1a7541d8df65182712c4371c49505e2e19426a0830d14820522b8396505a749c30f1d250dfe00e837e93df141c4f74ec5a4563b129d6c15128b94b46018941c961f1c1c96846138c262c3a550caa114bd0dce0588372a2cb173c8b2524d8ce649329cbc7111dcd4c4628a93ac9e9b040c7a652f383764bca53fc4cf14fd292e1fa939693671c1c4d9405d80ba292a55dc05d15752bce02e8af2940701745014b3380ba2cca598c05d166129be02e8a6e966b017459a4b1780ba2c5a595c05d16552c1e02e8b069cef0b1c73b4ec58b023b12951c63f2545430e30590c2853318fc14c52df8b564b7a04cc7010131323e1db84b707312ce659c8c8f193e08345c2504fa62232a269ecd3d1a5935be6b784291acd412e0548e988f5b2f941278bd88ecb1c0c82546058e16413a2f1c5c30e063cb43b285e285271eb459740058c0a0014149546784122e82a32c5570bc9432e8658328a0c71bec8314e9f813e3a7aa31c4a91f99476e166855723b52ee60dd8bb8a8c30c0c7204d3d97e20944654463987fa18e2604cd3d1811517e33986bca10f1c0474f46c58392032c84390708d2f053419581828d2b1a5c3628694a8bb0a5417d545b8a86087c7ad545988a24272a2bc5eb0be64892a2ac9cf116a128c4e35453a7ba201aa28c443086237c2569c5cf15a5513e29085131961513662a8ec718ad512e6d28daf289310cc62851d5806a01d27c5c6fb23aa0d22712c43b084a3892705c437086a10847144a2d945a3e2a636cc091c16058c6364867837206dc0da8866a88f06b405680b102763b9409b51db8e0a476a825c1bd07ca412a203c707080d18ee093822c81ff18ec07f518787b6100259dc3fb01952ce659d8b389f1b1b9c35e444f804a461a0c7c405089e063c7c84f7f8dca1af2349c6931efe3e329fcc669037e4fe2a22d0fd08e503fe20280fea19f0b2477d45e387ca178a37cc6f9061a3e347bf90cea88707040bd4407880e4b42a20c70d239d50fe0e19326a87b348c64f825117cd50ee36e8806a873077c7d754378e1e0ffc2fe4145828a3e42a1ac4271c492ee62e08bb8a86710846395431993e442c6a9542f838205eca16c1a5026d50ae0db9032a85309c413583150495509e38285e4a84b199c37d8690a0ff024483f5423995a34c41288bf2835706ac37851a1885a110c7114c15983230528b0ccad040e34028a7c52123414136014807b209941068a7916081fb03f41f29040a843008c28d89f103b1507e35a862ca83b14840ec541b8dca1aeaa0cc1bd07ca3ed2a0bc2d127920b8c1aa5415856608029e4c1cb05a204149e482c0a8271ba414354118e1a3c92a07c31920890d660e2832506b150362e08fc0a81708dc1365409820e1182721ce431c5610bc72754078b9a0f4aa02c6e526091b0e05986c2a80747ac40f80e91d51204e3338fb90dea18843e18812a803184c20b53ff8e3a42e29fec1c121e5453e187914ea2c345848a753fb83961c441688f04a4a3070492853f986064b8a9fbcaf102f94fd685c8aeb05154fce378848524114fc6355869f0de14fbe1328332a7db14a49e353eb865a09c29f4c4af083948269be841c85db48241768734a7cf46241da53e58bfa17fc9f1c5411f054f8618d8c44a7bf48cc44253dd8a9219148bb53db9d7605f295cc15525714f661ef88f2a7af11c427b469386061a4a9eac3f3221d4f4e2c282eb04954f461d5826aa663173499853cf8aee15e437853b9a7720d6a9e6c5b50b46142a9e5c4c306e94f2636e8f04a78f3ce4285857d1d354f1636d8618a78711f42614941893a4742427c84f1282252a481d0d106a21bc2480c90107c2240a9e0cf37277f03b475a4e358d6a0eda677c60b0839336e71a8cef19b6143c66c518b86423cf2847c74d09f6462a638c1c11f7604da635d08f277e31ac21d8c70a77f10f421f8e08a77b31ec21b8c7698332acc60c842f18454ebe2be93aea777099487353b983420a2a9dbc02f06c14ed601585130a6e44d29d9ccc70c9e332a9d8c6dd0dd217fa9d7ca4f048a020414553ab9b4e4ea66d5864f1b5d4e8e6d78da7087635fa9a2c0a705154ba62d585fca48706f492152db8b564b263848f98a47704142c947eb8fd632cc12d8bf89e6f191491d47618ec23cda947cdcd17f6096469c440d80861c64006840d06dd49b6241815aa46f0f049ca51d98a0e140c2af51a384023a540278e9aa32b1c648da517f88fa10728b2c1e9051544de2358660a253129c19a50f585aa44821b9c5cd06e60f62855d2db1d7d))))) (q (q (q (ReplayFast.packedGroup 6 0x23e2aa6c8f120a623e2aa5c24d066555267ae84b2946313dc1d58a30aa8f3d5c100410b9de6042aaa2c44318e5550e63984471ecd55062bc86798cf2142a9bdc00f26f554fe83286410a151be624d86f8aa7b1bd48534b49837a51c43668b4896272c4c239487b893221ea94fc70f253d54ee79f83b49e370d0c2a28f1aa4f719dc93d5539a1f2106aa9bc6af0de13006600864f18054f0e9e183b0aa6b4c640775533aa66110c2228de0aa6737742238dfcaa631104632552f888e1114715552d887a10fc21c8e32aa5731946fe84331be154a6321863f0a15549e4ef84928b07160c37855258dfa1bfc4e653db83824f6aa91d3af050d54862be850aa13314d484c551f8d6e0ccaa8ed38101dd1d7e1d480ca86ff0dfc3af42e985d20ca2a8dc2e92a330214527551785d206caa8ac3430d5a167c2d893190a15544e35086ad0de154461a18e8527b1387e56a86be9c27020405a4dd19ba2544470f86531c25544632886571c29543e04888aa9baf045c09181b29ba3375c6ea864f1ba154368de919ea82b152ca0a550b83be007430882b7279e142a9bdc01726f554260d381a102fd53dea8394f71155541e186830b1171541610e8f6aa7eb01349ca93f4aa07148c9b1550183821fb2a7fc5230a86087c2b254fd8a6a44d2a7dc6a5244953e610d8ffaa9ef0c444d851358a2644d2895d0e7010244aaa7ac12b023206ca84cc513213242caa79d277160153c67ab8202a9df04b408d81b2a9db41cc0d954eb8d0a1a2c6bc5239808e48e2a74c52d22d9539e78486b8a9cb19dc4cd54e38a120a7aa70c90d05922442a67d4cf109134de69b8daca9bf42fc49a54dd835206c48b3808aa9b7068c0d880cca9b3156c90954d78cee1232a6ac6dd0dd217f2a69c10101dd45c68b881d4a9a309ac1748270a99f24cc1f08938a99b147c81654cba202358aa64c51b1d923b740ec54bf849a39d4a5f8f3ea98f286476e94608e5b00a439694c6a48b15f492254c7805246ea3b7c25f0edd531612f8571147d3af62b88ebca987021c0418ebaa9831c447ed4eab8c6a3aaa8b0d1611ab952fe88c91ec85cb0b94177826ea97b1844150499d900e14fc2b2448b8916266e2c18398891312240d5486390c6266c1f0899ca9770bcc12454b990720f84479486190c20f844c952e1a5c22192a5bc873137a0f844e754b58cee124aa59c67302b552c61fc8566a95f1b24196476f80f61dba7eac3bb1fa952b64c1897b07be2602a55c0cd1d9603bc88b4935926a11b449c54a98952126c459528382aa054400d52618b9a49821fbc3f71d61042608480ee91bb239c94188dca94f070403591150366028c817817c9d5707841658eaaa04b068481254a5868204140d94e3f9c7e0bd2a51c0ad014610029ecc1c9014e06ca3dfc8fb107223e43df93d893df0ddc4f791eca9433d8c2be83b08ac7148c2b1549f85c6207aa4ec70b096213ca897c6f100aa44ba969c70b097613ca8f9c4ab249d320e0e6810725a5014e029804f036528860128a2098ff0bbc0d94c7b86860d048f9801c98e731fc63d8c83088231ca63dc429085631ea63fcc7f1915526e33a83190d7952662e683f11d320f5c925467d8a86516c2f7867d0a1618fc37854978fd63542a4ac0850365136e334830909b5524e0e2814d062e05eaa48ccb5291f372c10b8bb2a48b0994922548d84fe4abaa45c3fd0b5e0eda9e0c64502221de49e0801b222e05540d9547f8c4a4d8430386090bda17d43785361a6c21892267c51b03ad015626780548a8b133c2a2512b899e44aaa34c4cf28fd515e2679468a7fb133ca2b5381899e4e029edc4cf27b54f3e26793cea7e7133c9f95209899e48229f8c4cf27f94df626793f09207133c4814c71899e31c278fc4cf1e3d46e626791b8968b133c5a245d7899e175a51ac4cf14694bd626792f4a6f3133c9bc4a8f899e2a3a5a6c4cf16993eee2678fbaa633133c9be5225899e489272cc4cf1cb13efe2678fbe9913133c6444ebb899e3aea54ec4cf15392af62678abc96af133c5ab4ee1899e3b82308c4cf0c2143ce26790f2a1f3133c87c5091899e4242830c4cf20c1012626780489023133c40847f5899e1fd27abc4cf1ead3d762678f5c9df3133c77c4ea3899e3a8a300c4cf0c01037626780dc8de3133c37841b3899e06ca56dcadb2631493e37a924ea9130704593813686b30b541ac5487859a11bc52140638776010c03183eaa90b133c02a837aa56f133c34c86a50b3e3d5c285460f8a0e183c16292b71ff5520e27d8386a8db012c10f8ff891ff0f9447f476f9d9e00a43b745618a0e15828f9c99503c225828d8cb11077647cc3d149478e9a1c6c8d845618a0615823d3c0230412251a225c7a708954cbe12f910a959314a4564521f8172487a974c023008208240325191806603ea845c02523213de61298b28847f09c4135823f0659001616d8004883f107c1cc444b88963bb2564c57d0d6609942dc4a2181722882267cf79099e2b2277fc525213618aa269c09f0b82163c77f44cf899e134c9844949894a12644a4487b894a21ea7b6c01500e92abe2378f6c94fb1c248454819955e29f20c7c81b0f0a20643e0818ea4470c0c8e852138b36169c285512b810a04ac99750d9a41e2d7282cc53d0a4e296c1bd410ba8da042c230501d812243627b8c70925d1) (ReplayFast.packedGroup 6 0x52a60f48f88a0cb16943848f931e12419273fc3fd019649c4a3682c30dba1ba429f94d51cfe52a2062c0c5018606caa7fd53f0de1537e0398226a95748ec0e4805327b207faa54c3410bde166c90995290c220b12a33cca128ce33daa2ac939080e24aa9e0c5cf26494eb6372953e80cf019c489535d96ba0b5a994c05303fd47f6615820b187533460a78cd083c30784486492392460784485517b836e0d3a492c30912494236912908c925311bc49c4301860224a2689c6e70d7d33460d481ab029a55ea65bc93d061e221a649cd13196e324c1078cd09a2747f410a82071a25380e22384331c050d263808348a26b1b94ac1512d86824f02865d0f9083937de0a8907093ef11a4a6f49eda1960cca106c01d13ee083410389ec99875294043907094cb0cfc89649f7803a27dc1048a64976b330c6fb8217176943664958efd127141260ef81fd1eaf00747ab5031a0a624e261ec6211f151eee5548c3c8f2f17dc75b8b0a8dc3436479b43eb893e2512033d26f2b2a0fac0338f2126b90fae8bd85ab22f6019c3d68639049a0ff41f594ff2b9d0fae12680670f5a45ec2be903107fa3b2c6b685dd016e35d4a2e90491ad20fac6b383a3075a44c46b98493262d0fae29a8ca117d200a437091350f2e08543dd95bd07d604941dd8c4b1ad60e948dfc4431ae54126033824d0f5a45ec2be903107fa18e42ee80b726624a7c6ba8d6d194241246b383a3075a51bc6b99329245141263708b110f2e33dc3dd91bf272940c6824924b2061385e70b9317a8aa52a445c849d139548a647e88f9095222128fecd0b04163752896d28329dd441e0c08183006641ca70bcccf1776085c70b4fcf91fa0c344784cc5a4e252aa5dbcbb71bf2085c662406787fa019c0654adb95b6441a68fc6c90839282e9bc8a0a9a1b19042a74cb99a1a32e41058dde992b083c10a8c94966f081c68f4415882a3aa22bcc5cf262d073e914801b21f22cda033c24d07fa49c48bd81c91d9643b49ec958100de3ff40e7945d0b5618e403385792abe4eb488b40678392019c9d890350e22473ca6085cb225a508c7d3d1fd261115e612683fd24e245ec0e48ecb21da4f64ac0806f00d6073c9d886391f4e201c098912d278215e27d3c24d07fa49c48bd81c91d9643b49ec95810c72574255ecbfb0cfb32d41288d38865f0cfc0d941cf849a45ec2f89271065e3e9c0e795810bde18e42f480cb27ca552c37294c1225a42fc2bcd30928450cbeaca917b0be2536c9388ecb019618e41978fcf0cfa070c55e80cd0146552c2bc806f2136529c25b86812b22574616b93232879552e8bd85f10c7217bca6d95a88cfb5654aa5432fa2f617c4938832f22f609340e190492b010cbe8bd85230afa18e42f880cb29b617a4126832f0cfa573e7c495ceab2b16ac8bdc3fd2ba217ea859c6dd22f50fb61f690b2962300c429b820b2269120e1cc8483076d296eaca911880fb15d403e83bb0f422c424ccca5b1e9122b6742801b01ba04da454c585048922964cc88a9114a0c1c45655d1849a0ff43f58e750c72573c7d38ee7014e1c2406681c30665573e9c1924b1ff957364788efd11f1572e478840711f157264c08f6512e9571e50d8ad704be297a673d3231ab90bce1a081110c8a06cc17986f0972f2e5c79b4c7f868231fa5c7cce704322e3a63fc11118fe3afaae2cca11aea085c5d048a985fe0c34454499986160c441828998ab871c2435d55c19b7e097465655bf951a093c52f50eb849e34b23d6d0eb0f5a096c12a8c9aa1db09348b390ecab7b35445f3825b193d1fae3f58ca117d2097c6bb52f9932a4be445a55bb995a250c6c153ada75a0caaadcd393040543b654690ed143556de289850f1b1156d616095af0dba1ba473f4b878a362e1aad9c57b1d3156c692a81ad1d3156bea9482c0ab5b072c7f355abaa524042ad4cb571f05569e2d5832e91bb23744755599824e5662a9ac6112a693a960d68ea5051547c604291f0a1a7434c75655a5a7860eda802c4af2009568e2078b0aab430ec41db84af23d9567e0be8332ab3b54a416241c5838a3f9a93ec70f039a49f2acdc5890a1556660948222ab17562c1115597810a0922acacef3242155fe291957eab272d5c78155919ff2006caae93aca5f73ddc88846618dfa1982679c51d0a424bec679558f8a4a1a745a6558d8a4a189e9128626991754b4645558b8a863962ac4c5231fba4d5435686a11699561e13f8222a77f4efc75f55858a824e4a33cc33f0de23be433c55838b120daaabec6e52af9545ea8b8b44ab03439ca8d9167014606caab9c7092ae61bc2abfd3cf0b7155be2c2956eaafb1624a9452118cfe4842abdd3cf0d014ff638485f88c5b14a49fe862caaf316c42cf9528aaef489486a42fb9ec20beaabac14d2ad555ce2a2837d0c7a3e4aab8cebf213955be1758244aadb4c6420d556b825e04a40be5569871e3a62ab3c1a30362031aa2ec6db28b9308e27f8e58984330843288c22aacb01541be5563803202d2ab0d2250c5613fc323555f80a607eaaaec6e505ce0b12aaccf571cb11b5631a86d4aa6f1a8ca9b519ba3360684aac555b9f92105aaacd24b0a0a3962aabc51501e95556a9486f0aaa71b9417382c09c7f0cac14b8e3eaaa30d0c1438e9b009e551aaa7c04f04014dee00a937aa7bf23d447888fd27be)) (q (ReplayFast.packedGroup 6 0x4e7646888d3119a4e744405625865e06cab11c3d901623fe2b10cca9174e084c6ac561f9e6635625e3cb570a152ed6a9482c2965b489c1bb8b2d0a920b0a5c7cbb5171e08545e3561d90de024445a51a38a86468ab0dc3952b2158668a383b0ac2f1bc42a28646ac2b00540ad8052ac27149c7b5561180220d92b07c10d1d2958365d88b8504be2da2b05c6c925990bbe177815aac130eec4dc4c019802301a5e3c213178d581e5d58213195958160298ff8ac071ad4a74543582da014aa19c06710b54bde75a871d08be11842a58592821f2a040fd920f03fa043c9c94fc18b863f0263ecf6705452f362e883d2860725c4181898e8fef2f343fb843928651fde5e694350fed31d663a8c7d08523212645cc8b1ed9387697b8e1c91ff142447f56018aae26ba89cd13913093da64bf898512ea25f444b876b880a1daa647cc8f2b4933562e7859b242654a40fa854e90ff3da466a41d78416075a43ac87f10ea21f41f189d690eb0f7c1f28874a81b0f7ca064c13884a304aaffc6a50d325552a45c1a5291505de0bb8171036538a67148d60aafb277c24a51bb8d3a2d5a4f0c6e92af927661519277151d21fe43f89e107c227627b3c0e5237538a62ef8d6298e73d9c63984451c511dfe4c2896f0efe225aafec321030557ee4658557127557e629493cf0d3216e2afbc58504d557a613595e904e157d64c0840712e957ce34d867313360ed2626cc4d0852314a8e4c28923910cbe244954a81d339bc30680e901ca0cbc14f50dba1b6238aaf8ce7505c61faaaf7c43d0846314a900c6b3274138c62db826b04e20c748c44ab5a4022ad471855eda8f60c548c44583a4ee48922bfc57f0b0554fe41988e907ca239a9c6c5d12aa9326e2b98c9a9c4309349c64cdfaa7e00bc0158bce8baf38848858cde8387070c9f045978bae165c40855eb84163422af4c2370659579e20c8c3eabcb39fc15155e3a1ce1eb28f5ce7f23d5282e358936c8bcf179c5054ab5a4022ad42218e52abc332dc49555df83420f6aaaac3412aa94ffe9ff90ee983f307c0b08c84abbb106c61f55db9f623cfc3614a138a0a140450955d98c863feaaebc6f1268a4f4a716ce2d190e111c72855cf894e129445c47bf87ba1efaae0c14d2a85544662884451b5d47d676b91f4a71b51ec73a5005a00a0eda723c4291c8d4bae2958f7aa4374e3490d8d83088236ea90dc43b086e3612763cec7289a10fc6e34d03a1da544c3d649019a06370c1058cae91ff140c2dc48c1aa22361a45fce7725d635843278d64905f22fc41783e1118120ee41d89011076486c47f55818ba20f62aa2cf39051554fe5f58027189954be5fb8cb104b635d2242c48508fe0eba71bc5571ac138c671b84451c6154b66508b931acd546e39a8f56aa2333e41058ca2851344fc025913d014e0a22a79c3f3209552a66a98b93193d528670a8c6f088a3842a4dccad17e6096c6b84815902a4492a45c19f02f527be28389eea56f16c495b500b8616402a944c1052511063e24f818ea88f0684a234fbb83823eeaa21c43f2a5d466e13e919aa86f17a4a79460f8c2e183a7bcc51b1ef108461f282108eeb1dd454d4825837220929ecc34327b142ee386949a955f1bfc557482187f2208283fc2652a353d5e0ef8f5692070cf4481483f80ce20fa7dbc6fd1f6d204e185907e8ec31284409425984b21d8251fc25f147d12e625c90ba8ef319143bc49638382258a9efcc49277b354c2238d649a0330ac6238251179d01f66c88d311b4e366c03e8d00a5f757046b8526f9946362412f8beaa26330ac62d825f179d410691d8c710665322e21a8c8a9edb3db4a9693bc9edb38ac717844518e9322e21d8c8a94271424a5044839bb231842238dee87ff120c1d843fd8e1e4b0a1fbc0111ed9019e1fe83ff00ce171403385af24de450c1fe83ff22621c3c1fb94371426028c1d884af161511f6820847c9d0f3a1c1605249a05e510a23ed13913610ff61fe806708fa171231cd2fb0ac911f61fe9581249249c423e94d50c720d0416285431d9652aa96bc26b1cfe092a924c3fd08fa560431c86c50026006407482952a224922714c42d2a8a38a2924c5fb00ce4e0c8004e7f84d60b8c138463980ce16bc92492d700ce16bc23e9249295239fa23ec63908f94afe98c84629f13146c775447d88fa49ba2d9c31d049511f62d9945b1f12019c23e85ad22864afc135831d2b9d16ce03385b308f94afe2d68270a37703a40d94f21a45223e43c988f088fb49bc033847d2b0209c25afd1bb20d23b2223ecf2116be4c8c23e4775803a081c52f447daa7e450c033958104d654fca2d8f891e422d7c1fe948b257e5354938918906361dd48e591ed08fa4c1423393df26124582aeac88511fa0c3c47855d3a6465532ae8c107217e1bac50552f9a5f226b22d9c3fd0b6531ee63d88f8ab9f462495f559ba55e005494641cf8dde073aacace8908c54eb69d68bc2ab233dd4acd4f219e4254fc96bc22124dd3c8696b8f2105ad4b5e937953f0392516c7c481192706019c16b833d062a4b5c2f880c304d606ccaa1c08504954b5e0338f8927061b1400c824b25ad44de31991369f0f2eb46818209195d3d9e7b395431f0e31caac1c4d7261156062d78066aa7f0ff4a9f557b912e25d418789848ddb1bb4135554ba1f24822a9fc5c500cd) (q (ReplayFast.packedGroup 6 0x111c6e556c9ad5616dc09296c78c524cd2b62ca3502f5579e00980332bcd5b0e1a88714ad83008c02f56bfa3a62ba2b5ec5411fb95aee81481fea3a73ec48e95219a43202bc0598378a6b707ac7dd51d3a6b64e5427f91d2ad5716dcb55824d0a46157c28390d50ace0814b5456b9996a34241048bb2ad6f068427a56b586d642fa5cecb2f1739059e291936082cb05940b38bd0ab271a643529592ad671a643528b4c850b3e3c14256b184fe4292b57c1b909bd21e643e849f10f15ab69ad920ead5716dc31485b7049a34146c58cb5291e442aab1c8171912558c07d56a99a0a5a62864d57b2272071c25e90c8ad4f359c6bc843b1ae15a960c08f412a8536066c08d8b085636129acd34d085a4d62b51c7f7269a36c42148d82ad43328c6c3821717455a7e35285838b0618aab4ec22705a62ba2a57d4af262d53c611382d329e15a6ea94818aa46726144ba89812466225a6f9c3d507a602c46f95699996a442c6c5535b9f624e54400935b05095a5e654910b1afd5a3eb46968e884310846c056959a0a35e2a1ac1df03f60074a1a5693995236ac10b8ba6ad234c049785435a86a205ab47ccaf22163612b46ccaf1b86085c5d64e3397861bac719568ba22e4052b44cbcb21a95a1e4bd885b12ea2ee44c15475a41e07ec992804f07b51f862e187e09c5f14747174e099c121bc27c6c0ad28e934362e88d0c9eff1b7c7c6482b8dba3dfa1efc3df1055062e0c582d69a1b0dc468648db8b86170446d56858b86401ab40c85b07ca2602a8dc13502eb05d40b781b29c133d5c2ed4e079c12381a75cc4512c89391e33994009c5f01e45104e25aa3607fa70ad3191ea12f865f08e249c172614255889696833ae45a04be19c1638542208be09c2b382c7238e2e9c13385421a84371c11385670a84411c0939260e0967e9c873ad416b4e33820e118c4bbc6dd2d010c0e18189768bcf077c38e801d08ca1b742f34e259c86389471984231c91381e7088e1b0876381a2f0c5570bc13c062ab8f00ad07053c2475187873e461ab40c6e50dd253fa317c62f0542040409a567f83063d048fb567d88020dd2b3dc41724ee591214fc29f24ee4e0245ec5b70c5120b6417882d07c622f2711c6e50dd21baca7f4be18856388a10ccb6704322f82b3cc1f32cf158b6b1688c4acf304147dd8f549d8340bc7aa45919d821642675c1fd1eae19d467554b389fe141428391f72b5533ae0ef801d03fa07ecaaf8f57002a005ca59499f842608646754305860a0c444cf4e27ab5a0caa646c16d1ec132064c08efd12e931e66468e27190210bc63c54bb810a52eab3bc0af205d59d633b8494ace705e468e5671810640bab37c015149d59b645a83e1115d3c86aea8f20acd7063c3464c278ca6195c613501d837a4072b0ed50f1f9a5872b1ed63d11953c56403932296373c5458d850aacd3088cb2f566788e635729bcc10726f159966b18d53193e4cbc5f356638102375ab30c4692ca546ee8dd8fc6acbf2ce4471565d9e121aeab2dc51b0f4d596602a81b3290a02b400d565797d235b405c8ba09c3f1c2470f5655aa52201ab29c8f111da23f436a8884aca3129c521549581025252b27c969059225d2267c4f91dba133a3f7c3b70fde0ec2165c8c505962432b26d24b2a2d585e0708a8eabc3115cb0b54f7a9ee57821a5c1bb069558ee56a8edea7e7114c9f955339eea17f2a98c41b16193f3e7e788c4aa1f543c43252c585e258ea493c8870612249a911d47b076921066bc8d770d0a35ca41ecbcf0172314241bc94317b120d641e88371082488c41a4c69a58a216262fd53318be54c463455a3ab463dd2799cf33080d592e97089ac9d833b041b04f93a9f61a642a28f92ac9319d4194564791923bf446855858b0e0224a7294fea57f5614285836b257d27c628d89f103b9591698c8416ac87149c7bb487788de11ac43b5635a17e23d2b19c5cf217926767bb899cac532a0447156158ae250829a8d35114091fbe1c584c2841b1fbc1068adb119540a600b96149bd7379c3278dea923f247c814420d8ace08341fc83fd04191fbe106963505fa0d74b14858b2c6604e47c281cd202a2b6c3f7939909e61c3c1f796428fdf08341ae81790fdd590e41c88f111e62ee447d5633ac520834b198566ac5308341ae87e31f0a0734a529628ac832a5419944ef8e161adc277563f875a4e9ab1ec83901222212b1dc5850d0158e647d858f11f958de7ab9328ac6b083431b87e31f0a0734a5293232b7958ce2f883fc965b4e5459640db820e53fc2f386e901b64cda673c105020e339a3f7c7ef117d083610688e2a97352e447c4c6398c65732b18c10716ba4e4c100510986fa4864884562f8a820f6a673c8f519cd4eb62cd93acac5758a446553ada6324eb2517c1cb145d3e160d08f84ab6b1504ab2420d841a2b6a540c2cd12e9083610685672c0e2ce42a18f7724763e0c292813b034256d42f685f52c5658bc49a8ebf0c8a3ad454086f1103e0bc47d9562fac0e532c32990faac572ce42a1923b0276072c7c19607125258a699194caab6b159c59c8543247604ec0e081cb1f06581c9c196292b6a58ac49456298ace2ce42a18f8329aa48ec09d81cb2c0e1c744fb899129952daeb148b6aac5b0b34488562b8fd657c419456299806085c5ed5627a44a18aab03d6071ab9) (ReplayFast.packedGroup 6 0x19d477993050dba1ba432094f1211a55642af850d152639d435c83a70f7524867a4969c8dab248449588870daa24f2679ccf31c71592602b801a91172534255888aac7323847b288e69a833504378540dac72221447d88f311f206e4a064c659bba51446325641935e3bf44e64bb7939e3bf44d841db83be00740ed8f611cb1267e35c96490d8125164cf8bb6911312844448944ac17489c239537189fe4dc2afcd4e128a92de631480670a520324b4f4ab5a1b62ad243fce2308cd1eee5bc87bb10fd2aa66518ba3155233e2755d0db12d225f4471895526123aaaaf0c9971e9e53da755d5251d5540fe53283309bab159c45f48a79e9e229a493d03f1641229e991856721b6265c6ea4305924e0c1445c8307114d249e493893cab8f0af4160854b019d4af695e91169c8b23d4ae94ddf9c8a23e2633cddf1bfe111c6334d17840e345a956c20f042a194464c51af80e601bc08c8131039246bc0d980c5222e4ab407686dd03152276afd96ca883f0c2c44e40eb81d6107aadfc6e50db657e220fc087090e107a177c341294a3d9c177558fa95a34f2943c657250d558647a95ca800b15cc00242ef810a0bba33dd1191e7e092433d848c9de30cf48de8ef12abd538e72284072c01394673f94e325ad39162ab89cc990f436c7228e510866321a144c073051137de0398901051344f47ad828927b21414acb415582aa37daaaecfff202d541e2e18fc4893b11b4458849d137d248e85d8b44919f248c468449b919e234424d88d4a89b35fca268da6a89f513c65185151b0d4d069a08cb082172d7408554bd97da2fdca7e8beaa8ff56fc54f44ef89de13dcb20485183d242e241bc83717d52116b6694bc8d272144423884d0d262112a3ac441085236e2a2fc9111486246278dcfb32a9e0a1a44dcf1b05152266450889928be226a9fcc845109a211c9fc8850a8bf1bd431086332cd5513621e8c50a78f10b46ed49d3898e132c26689d2a25744acb2a53b59b5632a410a8d58a71b3feca59913ca37f0ea48cdc5af2d55373e7ab82029a17359c8df8c4a97fb37546e78bfd276a342a4d1c669134544d6b6e8da8a257542cad54e139b6610bc6e34c118b5e05925e4c27d1c25123e1d5839f091d267e4cf8bc9042a2e42269c49b1821093e37b84d2800b093c0024c8b88d2322a0ebc51503ad1fde23487f6882b054c20a505b862e416a82fc6fb20bd42ee87695c68b03069c8cd42818b020a02245c087091503f638180fc9a831b74ab04cd38dd244d2661c1c9198532de354958e984b459c8954c1b8a4a51fa608c30d1ec9134e1f184d2927f541c65b484b90963042427d03b21762c82425cd4104a2334a417c84f109621341f1893e905b3dfc93143df87be12ac43a43df905e20b41f2882f07be20b25ebcbd7184a10cc60d5171805245c2933c907080e242a91cd35511fe4f1a875d073030137867338de09c5f354c5f38d23173e35947178d58a07f15f481f903a9efb1aac34f95e126f933367be857d207d3026229967484ab09548758c0889631c2c258945e85030a049254c9d85a6076a5efc1e9244d09565ef8c9d04aa3332086c5070c7e0432810cf391d3507ce86b81f30dd2408290fcccb221637828cad1950f29388e36e8e229bd72b6c7b58b38870b1e7c1c24de59bd637926facdfd1bea193c6fc51d587a60f5436f96b69777303405c8bbaa2af06c43778e989f933a641ea85d506f93da6b05881e9def5a044c1471f875a5aaa278c27f1ff10596b5896ab02ca0e8c1d483ad0e3e04ac09884f12a2221a491c91d49d8f012c8ea471fad560eb41d483a302ca5ac42b395110e3e061c623c8691be63d4ca9f471f849a5ac4b5583a3075a3b1c29581650b6e099477b856705fa162c19682d90d923da4238836500261064b4390db188e0ee438f8d9e9ed35aac1d183ad0b6e3b1c19696b1075214ac0b28ef705ae544408e85a30e2a21a46f9969b2aba0a5c9c64ef79d8e09942db96ab075a0ea41d181652d6214ac8ab8fff2732258c38a82d7065a04147b48fc91e763bdcaae8b569f9321a49d54f699be63a6493385d09d8f16dcb5583ad07525ac40c18a2d2af6595c4134d2f9d8e51346e084451b75187e38e86c328e90596b55852b0c3e0e8c1d481651ef60bf42c582271fba4b042a083d32d0d0596b55852b1ef60b1cb5596b10c3e0eb40c185b707520e8c1138fdd2582141c2a083d302ca3c9c7fa86db1f923da20b2c8691b52059444b461f840a5ac4b55858b04360e8c1d483ad0b6e34bc9ca861f05fa5a1a30fc24d030628b445c861f243d34be10e821b05a60f5cb4e8d2e9be70f5c9078df2aa2354446d456e19f1a174474c56dfa40a05f290fcd6d1e8f20a445b83e3115d187eb6f8f470d12187c5fa8caf243e2eb27a3cf47115d5b7e6d786891b5134be1e983d5009e4a32636cdaf174e32a467f851f0f4d2f465e88027005a2f7a5e8cc2f00522f42623cc471a5e10b4699416582ca31b2b6ecbad01722fd2b6dcdb318ae10cc6e356b1941a5aaa43dc1eb2d6121e643d8878adb336bc6d4842b1b495a6eb4d82d6a35f0d0416b51a9a352141c8d756d782e605b402456d589d21c52b12c45508a65892b69c2af05ce1bc2b64cf8d07b15aaeb5581312d915b466288da52d9f10c46bf56cd867e0a72ab4c01b1f1a55a2b65cd8718b2)))) (q (q (ReplayFast.packedGroup 6 0x1b1616380c900ce0b5c19b86afa612203c6de462f8392032464b43379d6a527c37041b1836207240399327019249fc8de955d22d20cdc8a341b1839201cc99381b1039201cc99380c7014618bc48995e30fd518be03383edad5609c20d8c1b105aa0ccc064927f00e646f41f686af0d521ab41da947b13da3bcc5f041b187f60b54064927f00e608140e48067016e093480b93272d5646f405180a504d64f4c0d887150c5255646798921155106c6b55826b27a60c74445824b03622ab4a7843ed85aa0ccc1948675019249fc03981c900ce46f48f493d92ab2089c8ec8aad0c5e59344f643379846089a144c1bf1f8106c635796c2819f3dbc33040c9866e072479594db0ff60a2419b81c9019a028c93880cb024e01bc06481b108d2019c2b388d511da135c0e88fc3019e0fb4ae392bd0d8a0a548d243ed80ce159c05b89911aa635846248be70a260fb44409601088e057c98740cf83923dec25984ff019d23b603381b10ace0cdc0659271019211cc54984b291ab019c0d88567066e03249da47fb866e07249388ecb09aa23543fd8289066e072406680a3019601bc93880c9036211a436288ef11da07447e196532b8e0a5495e91a491db49c403380b708e61efc47686e9203123be46a8337039203340658127221e4a4c2289371104523563fd806703620a2419b81c9019a028c065806f24e2032423480b71ef6102427f8501253650a494992d70f7e571c7e196528ff70a240d883370196049c03381c9019a032403780a311aa49c43fd81d108e223bc0e495c71a3258a463048ef80ce0a240d880c9066e032c03781c9019a028c46a87fb1f860744b3047fb866e0a2436281b10196072406681270ff6028c93880c908e62a4cb0588ed08224c1463086dd1fb64c8a476d3cb0b6e38c41d848d59ef61024138850128520bf4474888311c2235c86d95068ff7443c949845118a213fc6d28f7b2d9d0cde03381b10ace03240e483f307f611cc083833706822cb475f90fd15fa03b43fd907111190cde14481b101920fcc1fd847311aa019c2b3891f00d601bc061913d09660cda31ac5672646338219bc8f911e6221447d88ed098e549455785c114ca18d43e987df11de1e4419b90cf11fa43a4478491f8362238c0d880c900ce159c56d48d5820e07241a19327014e28949fa8afd239208e483890f908ce1b7437286e91eba4d12463c3a9228e1404a14488b8b6e38c41da475f950618a22c0c07b273d0326098828900ce03243af96aa819304c414481c9018e02940518b3b08e6559c064811d0b024f6403381b10ace09c413593d311165b0cb1b9246916f11a4aa6488ba1d20c7416b824b0a0a07fca428f37293e43f2440c8850aae22da407d4e32b9516060d38131202906c680b80a7014606c40d3828900e607240338581167611cc1168223156a2ab42a18ebf1fba4b5a2c0c073019601cc59d901705a6029c05181b1035a069c03984730b020e9c1d58129051200e4b45827104d63944077841108a6130ca9b831d255d160680b80a900ce11cc1698129014e0294051828900e61604101939509fe1414283854b260a220401c96ab2d1609ac40783b491030ea41cd836504d6004c68f824a8b03405c054806708e60b5409480a7014606c40d681a7051201cca6f8aad0b0200e4b55968b04d64b5c1da80ef101f10448f6458180ce2ab41d48527255209c4135836b0496575c18e96d485131604098807300ce159c144835d101e57ecb168d60901f16040398dd9014e028c0338567101e411c6588bf721ce4cfa407c06721b50a26033858100e6159c144811b026211cc549960b131257ec48f94410966222c44088d1118e23540dc8635101d2a4e039806f03922a4c0539117141e44f495d95c6952701cc89f806b144a2a4c100871d0a0e152c71c8466952701cc89f81c91d7e2bf47b38cc328dd26262c0806700e6159c098846909662a4ca208989015250324c4c58102622a4c4c4944100de01ac81f4a9380ce16040398567026212cc2348dd901522a4a6f6c40906ca39d4280924a9bb30a247fe4c6198c237642188dec9c73072451290ca99c3538c6b042898b0201cc03385670b02030c9108581026201cc1448ce1067a44fc48f4ce187e6338248fc0672bf6582c48f8d6099c316040338073051257ec239811b0262338406280c32319338603384b327390a262c08473024e046c0988e39239e1b744c4944100de42ec0628ce10186072403383f323824e540aa8a2508ce0a2496693c8a38342ec8fd95171cea0eac9b6932c9c730fcc2c0811b2176031423980c3026201cc0338e39231b4e540aa8a2505122bf657e8ebe9c7304c423484b3152533861d483651cea1fac28091f0956b562c1164a9399c2318a490c943231a2e12320d4f706665a522c0c64100ce16042b3888d95b6238a320c0670b02159c0e480c7014e029405186412382491a320c0670b02159c09485810392031c05380cb2ace019c32089131cea0eac5bc8ab48c834e4406545818392031c05380670c82492c28285010abe08b40e480c70c82029c925850500ce14042af82d30b02089a320c0cb07f61904065822d0446150c549938e9117222c25384a51119190632087bb8f5a244a320c1c9018e029405380a912420b54169812908e646f4ab380cb00ce02dc199832913da) (q (ReplayFast.packedGroup 6 0xd0419e94db0eea0f74ae940a7aace01aa052d02f026d028e0b6860080d7019c035856700e6031c88680a3014a40bc0638073221a028c05291bd24920bf406583dd23d20724993806b00ce46748129479058e47fc2708aad0756070c925806f9cea2482035c0c900de031c035811301ee06c4a53406b819201ac7bd84ff00e6031c88a94ab030e14040378409018603140e48067016e0334932883f09664d1405194850f7e070c69b88c480d703240398109018e030c7659479018a07249388137019a02a405380a300d601bc53b806703a2524c1ae824308e6563c54984b31189074606281c9026e11a417e80c7092e12f4ae44109818e030c765947903920324035806f14ee1d6c06380c9018a462c039962927bd030e064806b018e072406181091d7628d40b691068213032403581c9018e01bc53b80c3018a01cc033911528fa53bc3ad8dd4818b031c0648131018a2a54092806f0392019c0668ecb0146029c054947902123dec8a283ad09fe14041d094f9290a070c6f6924b08f24ea403e41c383864002084c0c7019204940628ecb28f2072406680a7014601ac0378a77026207443ad810883a301ac0e480c7024a01bc53b813100ce070c19396ab266a428c80040c58192046406391150189032606580c7019203dc07c968a8363445c0ba40c98392325c06381c901923d8493584e128f1032606380c92a19037e36f86e70d7503260e880df023a11a406381c900ce44348de80c9014e51e424b84e1075613041d381b129262d140338d05251e22720d8c2fd058e0f740d841d181be031c03381c3287e0c8419382d72daa031c0e4910d237a0294054947909c252042398e251e6e191440f90fd290a1cd489741b1976e4c8468296410b1e373206fc2d5058e11a41ee80c7237a51e427095f4819346f4a86875b28f1031e0e88073018e072406480df0dc63a9c562846f18f5037e06f80670362074206fc1c9018e3cac14f81d100e6037c037811314ba0af489e84d58966238a14fc1d101be01cc0648067053d0af615e95d920210a7e6ea80c9039204dc082810700e6031c03386290e523aaa0aad64f21b6358206fc0df014e031c7fe40df818e3b2c0e8806701be0464092806f018e03240e484d5036604243148729228a52b4a264109a66a37b448940df83a20724063829f1e5601bc2048f7b0a02037c4fe80a32851037e0e880730392031c14f8f2b1ef613fc7fd852d0a06140403784090232049403580c900ce0b5c8968109034e055471c9543190e037c137410983a201cc0e480c7053e3cac0338f7b09fe3fec296850100de102408c81250192529426a80a3222e4b5c9d58109235e52b219bc1a7256a4e6a14fc06707da07240638f2b00ce5aac0e8812500de032419b82d1150613dc5038351062a0a7cad28cc4866f074403982d70392031c79580672d560494064826b066e18d439496c68c6b4c241db875b26290fee28d92fd1431074606380ca81bf0cb43949308818f019c06380df036301cc2b340e9a6e23c0a063c0c9018e2b1406f807301d220641fd930081d3037c039918f018d037eab380c780ce06c403985670362030c03780c70192072406f810701d1037e0d893d50362030c06480df020e42fca04863d1c71037e0d880c300de031c06481c901be0414074cc89026d037e0d880c300de072464480c70362030c06f83dd0192072409b807300ce375407480671baa069431494410ff6229a06fc1b10186032406381c903a2041c3f690bf281204dc06f863d144a10720e8c1b1018601cc03780c7019207240338c89026e04140e8836507f613fc281852d0b2654e42599301190d074606380c9039206c4061806f191204dc08280731e9a0f740e8912104ce22b411c823d227a18d20e8c1c900de322406481d10ebe0724064806f191204dc08280730ff70bf49b886290eb6164c35492a5096639120e8c1c9026e0414080807300de3d3403387fb03a2473c36f90a5227a12cc98090db1c591fee0e48137020a01cc362d32327bd18d61ee806707f61b14984863526851b1664993012ba518be60c8c128363031c0648d0e818f03240e486c5018e450c2939147192d031e06480c70d8a0fcc7bd8ed50232030c2818e390a5a0fec09281b100ce50249848c86818f1b140e487fb0c5e00dc46380c7014e37b2463c9130ff71b1406487fb202a028c05388c71ffd1fee80a86c5036203247ff803701f6038c72181b1058e0f7406483fb11a91b160d880670ace1fec08c80c501861b140d888ee9313390c1be48ef823223bc16889891e5e4114512815509864c5c6fb88e2931303240e4891305a2046409293350c524dc4359831913ea39d48fd8b44924324e4495892920a523be47781551226247e3f595190f5923be0aa83288ff7019c0d885670ff523b62a2837c91ab23b498493068ff706c446a81c90ff523561fd88d491db4c0c97648d5a3d246f403380c90d8a06c49ec82c707ba244c46a8b790756486a46ad04721fe235498046c58d8a019cb5580c3039204640d98125019209ac042907121f223b43af8c3e91db1b1403396ab0186072408c81b302aa09c4196826b010a41c487c80c9024a30fc35a96a291ab22046ef91292c011b1636280670362159a362c3fb03924c9c03396ab03620f7413582710d8a1fee1688ef1248d) (ReplayFast.packedGroup 6 0x40bc1b5817d0cf206a4832832a911301c401c46938d26156c29190cb0bd217bc182847320060dac33c95a68d27156c291850b219617a42f783050d2619dc239836b0357103c0d584908d27156c29190cb060a17a42f7847306d619e412485ab0bde432c182900308d217c42c580670f5a221c4448693226a049c66150cb8be217bc7fa50a39d7e542c9135031922253848184e678306221a4cec523133937c630894d886db1e7c38c80430776520c1b64de1835a0b04aa74ddda4be58bc2af484195d256e2064c01b00aa3a245738c96818f210406480c69bb7376c6f08dfc9bb7376c6f8842f1bb9376e733842b1bb5108685184211b0541fe67b8ba1008241fa851c429086a36c283fcba11aee359c28c844e8d0f1a1c6b1507188c6390c36e8f96a0d32a840928774a0a742fc984503fad920dd24a4ccaf17ea097c6e243eb92920fac4a6497992d60b244bc50178a1640560f896549f1714a460596b2962b148c9aa855e92db4aac292860b1ee91bbe37786df0dd217a4abf43078e1e3e8217fc30712f2247417f8972860f1a0c58a8307061a25b24d1c9a31f1532069848c80a003475c4784ffd9d923bd603d915e998f05941384cbfa1224bfa64ac06b1f0a02043fd4c3fa43243ba1eac3d305020f5259ec501228d2bee64a8cb8958715f4a4a824892ef277c20e4485998e177c65f445f8e020b3490643899d9e1d4c397874b0f3e00a42b8807b07123f9404b847515f50c162d785e90bde4004182855b0a461214a9092252632117c10e93af12ee088410285f1187e0eb41d193a722324d44a03930915862cf4b6c4c3f860a25dc80a448592ee0c1422f82210be2019c340848492ef0c1480085ef0bd2148c9d694d888bf30fc18290010be217bc2f4852329b2166c98c8ef512ee3ff422f4ef5860a3bd41d69015840a2644add4bab80224e2a59ec0670bba2d1c59e8cad1756366c66680629deb30fc2f883af2286283409c4c3f8a460c1480085e90bde156c2bd850b263248941d183a517c118be4bb845e860b16bc1824627834206b409b43058be2019c182883f2002166c80c85ab202a17bc2f485231eee426c9f286272ba2106c34083f7107e3bd461f862f024a4584b1e4ef58dca33440e09091187d0c1684d92130a86019c80a85f127c6400480c86e50bde17a41828ef5202e48c434050179586405a340c3fd26111216561942310910c16909854300ce166c2f885ab200217bc2f48681275e1214ac68305096e2f82182c30506622d563d68b54a02b17c4b1f9014a03317bcad4501580ce450c2f890151586148c7bb9017a62620e280ac5230b364f8cb5a9308a00317c42f781a31d4e2b142d790bb12513ff62a093512b624afa004c00901e93f0e9b8837a9f833ddcb344f6f8d664db27a6c06b269d3cae0258074928f145410b8947159d3c6e10b804312613c0e3978ed8810f021ca774ef1a9fe23b276ac83f10893b2e02992d49d5714142be8f1a9ca341fcaa84e458a4a2f1c7d14e39830a1bc2716c62b030a182caca4e2581be4ff2709c6dd2835384619388a6978f1a9c34d9225178d37de13c95c29bdb010410489309bbf4c9474a85f89bb35b7c0c14d81ac8a54726a0d1f102f9033606681b29a3f0fbc8f64d139b0251d47094d0f965a43f2670c02922fa2502666c02900462da2662c933125621245dc893a982b45748348b288c5f18bc60a4cc38f5a28b44434c9788ca118436e86e509264822649c033026d321e9d986570ca633c263dc41b17c131be0c3840098c3077c00e8e4b1cb1178e29583ab0a52486a118c2310bc5308e2948523117d307e0898fba983353dc6e84c17845a083225fc183097e221a609c6b12aed302e38485250d3216642f494fb178d2f5629286f115aa189a5dfcef3223243325dbd0b926710fd61fa8eb096f30454a454b55acae212259dc3f51d6d2736314869d1a8126be4e68a43135d078648281e111892b8e93994168fff505c3ff90e4956709945904aa9a556037a549c52526c12a0e36f8d1294cb17b48464a25802a004403ac06b00e9281e6c18b93195927f698392f093eb106c7a880e7026d27b603687e293234c24234927c928300a40ec493180462d5246ace8511a923be07c80f7003641ccb3148d58492091c7c793f0918f176413288c72502439c1d4831f0022006407d8265118e1acc35b932c918f15f4a4c8b20914f13040c1489d927621241f28938907f004c00b8074903316b4b5547fb808e02d23dfcbd916d2085c5fb462f956618bc60b46e38dc6252a3d7c05328291d7e5df8d888e53130436046e3a0a624ba35dc6dd27891a26a7b8ccd132d18d619082708c0339b47a08b44897f12fc5ea8c1e897f31bc60581631c21107e4c0889712ea25044bf429f883e26b2121c52b2d55079e49c91d112550746366925c839355bc76286f083871884b4c41b1a66a138499641098d924c5a066c4552a71032634494eb1b99031e6e286871b8d031630892c50de1030e4928930816f145c2878dca8153143c3d740a78a6e079a039cc7713361ae2035c067018e01ac0548073016e029c092812701d22b1440c8629097e4c0205bc07300d602a403380a7024a049c2b38ae280e701cc05340a980d606a4063919f00d606bc0e480a9026a01cc8c781368153029c098807305fa031c0c3806b08d2))) (q (ReplayFast.packedGroup 6 0x17744c2885b12de225c16f89808eff1dfc4c04a9da036042438885fd0b963b9c83c8a270aca149c13595ed0761289e0848a212036426c7d189131a0a43ea510d0e9122656b483c90e90632042480d871103964e0c51085fd1dce4a0473a4a2186320cf42f68e750e6b09141248ea5292919fea6786811b4d126e51380071441073e3fd81ce86ff00dc74741098b5e41e4ad6901b02120cf480c86a1060a04a47c1837f06621cd425b925086ff406c83c8109067a406435087110b16019c73c867f130a216c44b89132a7a25fa084c49b06fe56b4388833d0b5617fc084957729820494479c3a9266917a631289128937406c471437f8bd20dfc2e685eb0b9656b480d80670bba16bc24d9037146242c423894c102520eb41bb8b652c7a52f224dc5af0b96484c1bf93fb20364f042e685eb0b9e1b9c2d595ad20f2072c2ee88f319fe36ac654849b162235fa24dc3a3075a48746d4849b1a7a28e4612811526ea182c63648f380ce52e21bfd3fb20364f042e685eb0b961ba4ad6810929824c7c1fe8fa68213406c388907927f6072c19e8f53278204243508f2919d6394454e41098e224fec80d8f5320f2072c19e810903fa557c82485af05d9042638893fb20363d4c9e085ff25660dfc73c83ab073e0424b46437fa7f6406c7a98711278217fc83c85af075256b40ef837f29225a840e5833d11e6111c08e812912262b0c68048f38e224fec80d8f5327823aac959871d260e169c37bd5d12611093e46581b5049e1bdc46588f31e1e429c47c8a7b11ed2f4e5eb8bd318ba10b460e4bd3885611145e94b7d88562df25cdcb9b186230e42168ce2986310ac2228c3097573cfc5d58a4e9d734a748b3870b1d4e540c7ee8b570cea548a753d167207619d45ab8fdc901f203c6b04d1788ae486266cd3650459319e732850b03e20a8251cc57d04ca28e4b2645ad8b5a06ac2f491671f0640642a186752a4622a2607c54103563e0a13acf1304e92ff671083b096f7118c230854906f523ae5d780b91b5522660e0947c9097008c0168b7a89c7138c2ea8fff1d311bfe37f870113591d2668b8cd88c4b216c048889689c7138c2ea8e99035a06840d383d306e2412c8ab862520ca3efc019865588e604da2d9c2710b6609aa312d3710baa0f4c1b884e30262049427f8f7b0bef4c2498a44e389fe3dec1d884ff1ef60ebc27f85d507a63a647bd85f7233606847f885410caa138c28384ff0c4a22fa32ac5070baa0f4c1b88a7b082e13fc74c81a11fe218947bd8ea7024e208a2fbc4ff1ef6175482583d31d320f5c83081a10a82141427f85f70e9213dc753870b0b723af4abd8e7506664c322fbc5d520960f4c74c83d720c206841b885490a8215348ab846918ce3df438786f10bee13d42c5869f0c5229ec0c38eb90262049c4258c7911322c3495688330caa23ac85388e490971774102903529ee0ccc607884b0ca22ff27becc670baa0f4c1eb90610a92141427f8e751a0616e2633c5d51d3206b41e985410a9a141c28284ff0262049c5da862b1efa319c2ea83d320cb15342a0822498cf57ec1658c669efb141c27f85d507a6412c1b88e99034206b431585050a9a04c45da81270a82455c38785f709ea3df425e9065107e0b2ca9850658bba081481a94f7066653845fe50618baa1414a3d924b1d313af683285410a9a3af42ea850520c23a6492584ff07623dec73a92a6a0c341942a085fb079e4182832d0651d7a14141c792a0a0cb3af42ea85051d3202b495050619d7a175474c947b0a82153473a9061254e0edc27f8f7aa0c30e8425e889d26565a5a75ed0b90a9a43ba6f8c07b14323af42b8825f19c2128c1fd436d80f6007c05c836d2405365e01a8074998714542ef8e9d147d304e2ef94c496ab4dec03a4947873a1b0a444c2251eae4b3a36acdcb17f6365c65a8bb30cfa251a1b5d4232682193c55e42f58306330a0d5c30506d606ac00e81df2b3106ae2f485ef1be253642f485ef03560c141b5855b0a4617c4033850911121b5423990032b3204a409395ab16262d54aa0906105ea05bc40b8203046e12eca7b4b5596aa16b40c3899696ab048c17f847d04ce05bc02988ee9627595c42d46d58bd217bc98c81ab060a0dac609855b0a4618f483286d508e2130c982810701ee03e4091816f2cb1222618285ef0bd2156c0d5836b1826148c0bc86b7111211cc36a84c2911316bc0d586b706d60c140bc812906ba0cca36ac63d24f51a4e51b8431157d0dae0d583ad111253640d583a50bd217c42f7836b1d32455c0d381ad2a6a3e321b5d4d90b5616bc0d58305075a11a42f485ef06d640dc3499319244a208a349c33d068243b436a436b860a17bc2f885e9035616bc2d594d906d6166c29180150ab6019c801806d08e618f433c824905fe0cac5aa436b86d62c4c00d436b9e920e9423994dd26f106ae18281ab002a17c400c80110bd255a47a494d9219617bc1b59319280a432c1b5859b0a4617a42f7830529fe11ca1b5c5ab0b5e0cfc19e82ff06562a7a0d5c6932196156c29185e90be217bc182859b0b565364239836b219a003c1b98365075e4f2ca7281aa8d27166c2d790cb0ab6148c2f8830508e62c6c349800f06e60d941ba50cf834e06840be50cd8b5e1a4e34990cd205e060a866c6930ab6148c86585e90bde0c1423990030382) (q (ReplayFast.packedGroup 6 0x134648c84a70932221c26889168f0316ac3848eb08ba752946f544b387424e62249cf53096604c498f84930ba610fc65a95eb1b951db601a8f4c8d174a644a945d38ba6124c1028f53096604c498f868b0a5a421431490df208a5a6a3a8c6b5066608dc5b0468b887a23022e9c4931ea612cc098931f0c521ad421c890089273d4c259812523fa3162077c0ef09264daa2b9d18904d90c4e87985d285b7070453b426182120b5a11ac2610ed9000e16d851b0d1615cc18987810f061d743a88235000607723bace4914b90f56877947b07a91bae2e690ef2c451a4e66190571431079602081e48943110462e438599c24b443a584a10709146648989750616225a16fc01d05bd0d0e0368132868339d46d68bf1195234b419fc0290a36305219ec61b075a544219dd5fb11020244438963c835f0cec3f041a980da01c494141a38a3614546e4417b8ca2317204bc08d001900763498add012e45140bd81af15361a4c56e8a91003a077c375833d12cd05ee28c81af153605ec1a0833d22b20b5a0bdc551035e1a4c56e809706860cf423490950cbe004485d880d0f2205ec17e83490c52421448886b30b6505ee85d8a1b0a320cfc0d181a9068605ec8d290648d27249455f916b003a1a4c3ba8ac5035e2a6c0ef86eb067a04c44b3c2270315249628c8433146d1a4e28c8a370d262a648b589248d27146451b80d50d2524962198abe8d2700743ba8ac5035e2a6c09889f30082297c28c8a370d2653343a5851f005a0cfc1a18a1b21764134558918914462a323bac519087e28da349c09722862a8228cc6930a322b72349d15b012d14663498ad1035e2a6c094864f158906be28c8ad10d260b1c04b81af0346450c0994693a2d2025a28cc0970d26456c28c4693a03e14648a280968a33194456e4097812e42ec52f8aa5003a082c88543fb80d6100204bd0cb0d262a9419f81a303520d0c54f8a8d23122ac404b903b048a2b5c50d856b0a3209848538261067e0cf48348a5f19c20fec1878924812f0d0c19f918915622a941268775143600ac03d896702ba025c3978753154a41a483c49679f262a7c3ba801d15362a144b38a988eeb1dd47c9d19b04e11dd612687751f26286a3bac343067e46245588aa51436297c3ba852119c1432e865822f0d26068c0d48a1b28fe05ec1339064a19708bc3498aa520d251fc8858a5ea14f05ec832c8871f273e4c51b4acb80da4dfa349d06515a228dc552844708862b7434991a7159541e69688a5ea0cb41a485d8a5f22162a92831c57307f541862a1960ea09711448d547058e0a45ea810cbf9017236b2807c06b107140162fa85ed2b193d2e7a58dae9c1f0edc1da83f123d9380e7018e0e9f4f3db4a218c8b0886393a7ced4a1087e10e470d4f9382c22a7a438c55710e130be18285668e2f0eec2b887169097212c617802117193cae9ee82c498771bf4a324c2b9c3e15745e3965c96ef30ec5bb9143185530ee61d8527185530ee7958c2b98b230ec6154f7d9be621a2795c2051eee3c421b6c04306d92f3e6158bcf1877081410b820b16ee30ec609c0351e552f3e6098c570a5a31742958c5b18563df4627839b18a22f3c89885df298d3df66098c570a56316c6158df1179d304e2958c5b18560e841d38c4f18a2304c5e74f0f9ef613fc8bc4ebd8a163c249e786be9d6f005c00980749d571834a0f40058a36001273cc6db2af90cbe0d4832e9be3146c6f847af8dd61eba731c24d132d387e0d58e1e88f71c2c23d43f58e1e0fd2728c27f2b352f260278bc8848716a41214deb8402141c27f902103f5340eb628180991f401464740fd837a03f2671c2051bd533569f9956c98eb1aa48dd45918a321642636c52d2c4d30e62d38cd4865f06741974c318d3257ca5ebcd031ce92d0e22f93e496231734ad14ac38e123e4a3fbc7f718e92a7629495fe906301ac4184a279d6e17348464a118a160e44ac846ed965a2d7223dc6732595117e2ff81ab0bf902c64c0806b10b613044c284b712fe199c19c8ef70b9a06f40e083dd092e02c44b7814d25c60bf40bd80f701f23e34ab4810321e502c64c0806b10b606f477b833907ba02c44dd838108f61f0c3e986648163199c035885b034e02b4058924905fa51c219cc98112f652b41f094328133019c42d810912ea06ec2fd855111c602641fe846908e2117c319897c813304244ba806710b6238c4c0809907c225ec75886ed290d0266084897513021c1c033885b037653542fd8a1112f602642fe8ee70b76255419c87690f1e1fa47f9942703be25a416388068673027c3ed87b506720ef424b900e813325ec2a8806710b626043888975144e490c3eb87d30fbe2014789879101322d0c4b488e3239a3d64a1c8954944f11bc4c04a118bf61544a6a806710b6260475887110e1211bc4c289750de6490c3eb87d90fbe201474587910132418c5a189691226238c4288955284e1374a0e8efd058e016c4b782fd2af62b840828e631d811bb624b8709215e4ac216fd495048d07260e090ea8213042416f8a212b5a046489287111f3241e40e5833d0392072c83c82df02121c447cc8a11144256b408c86ec839307249c746ed862a1bb2510c10905be4fec80d8a112782491a4eed09b1f450b7e16f8a9d0bda3e7451342df953a0f7451389dd20f20c541268a2100ce) (ReplayFast.packedGroup 6 0x455c07b80f902de01447c690ed16f6141c7af467f892e42c2330c1cd25a5160e08381c1089a324c78545318aae30ec369866089eb130451444bf80a63d32074c0e902ab1c2484640cb8a4e00748ad81551f16032c9c185650ace3eb42e5853f0e122f1c378869d0fd627dc25f40cb9f16055406586b503ab1fac48940cb819605548ad8527003a07541d98cb70d522992065c15522b6450c293801d07460e6c06581d50d3a32dc3548ab11d6653548629255297e19fa0ead06b0fd6387c25f855f0a8227da0aac5b702aa1c241358271063a1e0a0aaccb704e100760ea8155003a4dbc2db84bb07f2208471883b289e7146c7f181d882ab075488983ef0a6200740aa870b15f6160a00ec70b097613cc1fc84f5033a07542d5815520720ecc008801d218a421439c453183aa1c2c25d83f9207200442d583b309ea06740aa8797218a27aa279c1d502aa12ec499870b222607341d484f3228a4dbc315908515ba183454185312b5608b456d962a8a630474762938e83cb5b6c5bb8c53085631720eac15509761c2c88981cd07360ea4279914706ca3dec63b86b929ce11c4008940103aa24941b141d5926612ec36081870e161ae433a8329049a31dc0e684f308e250043a38b9b0a622d9454591130d0652c42a1820503aa1d2c3ab85b303ca2dfa312c6251887216c4ba898319ea25ea5bfcb7f1a42310c2198d1a96ff146c0ec874f0fe216542b88cfc96fb1c2c94285ab1f351d1e3a38c5d16fa2dfa423c887036e06d44234c4f90b625ec4ba91dd13052f4e4fc802323312f3e8ae90d086c75b6c5bb8b9b17a6316c6f88c4e82ab16c425d870b0a5a1ae48488675030e28a463b83630a0205541258019198603ec5e7415582aa149c8488cb904fa124c25d870b034213cc1b18f8f035a069c2d8852d0d7219d45148d1d18ee11c46c091cd11c5055625d870b19720684279909104fa149c92085b10a5a34744998129100e56640aa4cb986c6061c65c81cd158932e638585030b6214b463b84bb1a3a28a487c83b320aa32e45e7c52d0a4e2ddc5e78c5896ef5b6c21684451b7124965bb8925292145e6116888ca1f316c425d870b0a5a1ae43609091126619d40c3832918ee38c48f69055270d424649985b1097614b4360870b0d7219d40c3826b065141562d884bb0e1614b468e8c77243211c426283ef031132e687c909109d648c257dc5b704d614b482a870b0d3a0614378827f104245149b793888e9332e457d8748944f186c360401d803a289a39ac01d0e693af600e8ebca00b0074802516b803a53d2064c01d0191459e00e958c997f007465f4f8b803a3e2a8b0c01d2985457e00e96d6810f0074043515d803a52526c0c01d1b01273600e89cc9c73007471c4bc7803a2f1a778c01d1de1325e00e8c969c8b00747224c0b803a302a80cc01d203118be00e862e97ab00745ea4ecb803a3b2a300c01d0c0123b600e88ec91df00744774a65803a29922c1c01d0b05028e00e80a2a2b30074b3d40c5803a03128abc01d2a352ad600e8ab4a27f0074b69512f803a4ca2896c01d2c49340e00e8d02a2530074ac95119803a5aea70ac01d1c29382600e8e0882eb00740ba5117803a558a66ac01d19a9445600e9616a21b00749bc5107803a4afa87cc01d2c89423600e908c958700745614c75803a31d2876c01d2cb143ae00e958498db007463650cd803a58da865c01d2c09036e00e80daa1870074ab64c7d803a31f285dc01d2b6940a600e90289ecf00747b34177803a05da853c01d2b7d276600e89d88aff00742bf5091803a552a83cc01d2a2518b600e862ca0d30074a7f48ad803a22b2832c01d2a6d32de00e8cb6a0af0074ab2504d803a55da6ebc01d1bad407e00e94ee9f7f0074ac44f93803a55ca7a9c01d2ab13d3600e95469e3f0074aaf4f17803a5402029c01d00a5306e00e8c1a9d770074a424055803a01522a2c01d0a893a8e00e94689ccf0074a2b4e59803a4e02724c01d27b537ae00e93ce998700749044c89803a4df2615c01d1e3d305600e91b8968b00745a24a35803a28d25b0c01d25e92a3e00e8a8e969b00745a64b57803a4c6256ec01d24492b5e00e8e5895a300747df4ac5803a32223f6c01d0fd92afe00e8eba956300745ab4aa5803a430a308c01d0c212a8600e90f8953f00748484049803a01223fac01d0fe92a6e00e8f169533007475140dd803a0372378c01d0de106ce00e81b295230f9477e4a8d8e1e0fe42578ff4819b00740664a85803a1c243398b5694370a64285493394360d72050c93301422422250c4430941297e00e92772631105600c90850c5610541cc41998a360662511d68d29221104b504a1b9446286c0e992d3097628de094932c9447286c79781d325a63fc425d871307521ae45148d1d003a0c8c0e9811d12262f5ca4a90d094373cbc19183190d66286c2968365210a0044124938e94373cbc3598323063212eca9d86b306464e3a4f9c1ad258d254e00e94950495249622296da8f2723243c988d0881700442054917a6ae5512452c01d256d0c060198a5c81872294443830101852406388845e91830074a4a88ac889b00740e094ec86cf0d9c2264881820a31c2167c2cf173121c600e855b03561c243fa8c2a8fc31fac5168e668f0700742938365211a00442e792ae845700745ab8f570455)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8c426090e30bc2196c35c8b271cea07045e7423182ee196c35686a115623cec0bb865b0d4240620bbc65b02ee1ab42f0870921b6411a0bbc1770462196c18f90e3038204145e7915d149e152a0bbc1770bc24d042f08d01157a196c17e8f29030e193c222963882ef178432d831f21c6124c0bb90f11cea2af49a08d010d6e0944222968c84a315e486d41778bc208c4249865b063e438c12884f50dca0acc15d8adb03820af4265831f22ba09f452781770d7113d632d85e120ca41e44a490fb088a44c2128c2b7151e1bc45eb8019210508c687184f50cb61adc11885e1063e094433e90f1157a1114680467d8bc2196c18f90e31e52061c24981c102fa053c8fd86d084a32c9c6578bf504a234cc0e08ec489eb13d4118c5e10cb60c7c871806b1e52061c33e82310d221a8c33886ca8da3238447388df11ca3f4c46b46cb8bc2196c8718e7503823502348c18700d6438c32d831f0bc23ca433e82310a97130435c42318b161a8483c854b0926548c473883311d2237c11888d68a9741242a582012cde554233ec5ff0bf20f7435090790b321694711932305ae5584aa48ada8cb7196c2f0d0e312250f961f285e08cb7438c39481c129161eb4622857d22ba0922304c5ab10d116369ac8c4d2699133650683651fae0eca250cc8b1eda3e9c2508c84821b173c08693252cd1132ea1e84c9a682194433e92ee88f3533c0338478898f219cb0e947313622194769901d0faa064484444ad939e21bc45a89ad12721bec8058191102510a6ae789cf095622d21b4cb7b06f10c36186964a85570ce4afa41979bc23a6c830418daae25afa03fc4690271017603f8abb073a0174256818d088610c45a58b3f032e2c24155836916b10aae02e818d088610c459f915505550636256818d00ba294c5288429149a065c5228369098e295a0cbc19700fd0da602e8513143a00ac1b48360898f0aac0c6805d14a610a48aa8a4c895b063402e843d086a294a03fc4ad031a017403f8b1f0886291a0b3cf8b02cd01fe50e807f0f3e1e540c6805d098e132452b85130e7513262568abb00ba0d7c26482aa898f12b455d805d06be0aac22184c716b2132660d8f8b0769131e02e8513276d12b625684af095a1f3c55d43f38a521a942cf85450a1506361558629055606343058f510996132432d805d06be13342638673096a0ed429486a50b3e41a42e889b883273c5c07c8f8c831b196c265805d06be0aac0c691c3091a0ed430490d4831b132c32d89e5096e1ec426584b5092e13240788abb143a0aac30d86d1099a064c0c686cb098e16340b4873f0e861ddc40d869113ae26941f982e110fa08bc04893d11299163626484c712e2132426584c7096a0c244c744cb8dae132615584cd0992132c0e6872b0b1a274423892d30c51163615581cd0b1a182c7a88471293a18a22c6c65b0e5603c425789e5030e470c246858d0dca11c45e1472b87de2aea32dcabb0e560fbc32d458d8556186c36884cd0326063436584cb117627542c689a08cb71cac32d82ab099a132c3d28fc31e4e26d23d2c187102d1cae39589868eeb4e5487e472b87161b5a32dc39d15751636184881c885747e43068a5d0eea0c7c31443978a521a942cf86991de1071e29285f51562159202ec42b072e290450e81c700ba1f3457c405d80ba133426484ad07de12bc4db44ad898e26020e3c58d00ba10ac26684c9095a071c0be814f0f4912b621584c9098e49444e3439780ba10ac15584cd0992132c263852d095a1cac24b839b115e271c4dc89c10cb6053c1cb85d102fa0dc4aef48af895a071c0be814f0f9f133426487a587de26da395c42b00ba0e9c256815d143a294c53c802707520e6c5ad8b1f04be01fc3959172895b28741d384ad0f62058c56644ad874e0e6c1d484cd14a6296452387b1095628cc28d8a0080bb10ac50e8af300ba12b43d28b310f9b058c3d8c4cd0992131c45788b514f622ca3d2c3a1075a2c5c59a807f0f621d547678a6e895b057450e805d0b1a2cc41559145140612b43e687cf0e321e7c3aa8b7718a62c1c59a8a6f159e286459982051f5912b615584c9098e12b4341842d29d22caa215caa722b60aae50e8abb15b22b7c266842b0f4a274c4f18af9073629e41558b1e93a71e9456c8adf13a60e9c4fd839d15dd27ee2668a67055746cc15587b093a7145c21d839d0e762c723d2c9fb0f4a138426389ff0dad1e96566842b95be2b6428b84cd0d0a1104215844513a61e9457a839b14e2280458c49d3886e11043428517099a2bdc1cd8a7514022c723d2cad915be1a1424b8517099a1e944e98a6b14660e6c5304a6b899a0e6c8a38503229a29ac5008b0293a72dfc57689d307691e963428517154e0e6c26687a5146629865238a0184be3a423d2d16914c2133412f8e911646049c50087a5159d2b665bf8ad893a711441e0837913a603ac2758054959f097c56740cd89020332629c3a300fe2c5a5e3cb571c2a3d7c229847f0de1278e21d89e2973706ac80c43699dae0da25bfcadf15760eac1d48acd08822a9a5bbc4cd09964e92043c083010d2bee6ee91e681d303a43144a559f3a312a4f5c37d079e1fb2492cfcb051d20860168a548f2f3e3c11c87388f0703e4089844c814b07040d68047015a02923a3c07100da113239cce850365014608381c1051e) (ReplayFast.packedGroup 6 0x39d40948125098210ac0e0818702ba05fc36e86a90302053c8a08bc3126a32b46b88d311b7e35240018dba82ff4234636892913f9037e0e0915d11a90206040816d00521aa407b84c10382037c374908d02fe08b206fc08102da00a434e86a901f2130421580f70382404437880df02ff451475191610769037e1168ab50a4a173c8ec8f38810303e42608029039201b41168e1f26dd01de1138119024a54243a3822680534d2c260802880e7037c70985e080530d8c01480770d820c7c035808102fe061c341815d08020ecc79f8e21068100a603b86c102e605b4014807314523474040822b03f22ad4111822d0a8608c40568fe122ba0e3c1ed811106f908c60148073010201dc3608d1d045640ba0fcd02f015a2afa0f0ce5f1d0d01de0408073005201dc0f0903b03f21ab40b681730d4208c4112822d1ea6014c7ab80332af237ac2d88fe1143508c60fc817f1f7d08ae0b9816d22be2b8455a41f99efe02040f0903b00ee01cc014822b048207e41208fe10461090673483d8846308941168ae9213a015c0938ee51d6908ae7bf808103c240ec03b8073005239a47f0839f07b607e407b80f92c9208920f0c08120de0c7c2be81c12d4901de035808102fe00a4102818702ba0784837831f21ce01dc2008869195241f48b88bf083c3020481d806b1e5205fc0398029030e08ac11881e1044608940939143243508c62c588691b5e36a412a84371236241448c8289122108ae035817f18dd07862cf86ad02da05cc3508e092af23d4a0bfc0290e1205fc93a91e082ff06acb1d408180e600a4260817f21c602042e7832701ee03e4b19902b1f1e07ac79f81c90f0607840d5822c810305fc11884c100e600a40358f29030e02043608a2905fa08ac7d882871d3607ac0d68c7108d21004434904f206108ae0148073098205fc04086c11e7e0c9c0f0c16d01ee03e47c78abf076a45a4116417f838213040a6906f063e09040f0817f1cb640ba040c0290102147ca9181ed0455147e260807300523dfc28f816d01ee03e47c78abf1f7e08b228fc4c106c701cc0148327838205f459381a70e8e3d82115c2310382130403980292a463a6c0f581a7035a02ac7dd8ec102fe01c4356902b1cb25454a6940818382130403980290afa020487b91f102fa2afc35086ad045a08ac7ee4231838213040398029020a427c8e690a10c7e190c8ae8d1d03c2168452741e18cea298a039c1e10462147c18f832700e600a42608a29038208140be81a7029e05240a58e9b04923cfc284841d06c50786118851f063e0c9c03980291e52061c16981e107ba13040e082fd164e04d45a284690d2339d481841e180d6078428f83270462061c34884c10766388444e469180e61304a884135964e070409a817d034e1d1a33ec3a9265908c628f81e100d60c9c03986b7063e00a40c3932d02ba081411841e18b56078428f802924ea4194b1d93fc8bc321c4712451f80e6229a118c3a907462eac77b823083c3130468e4073825207843948173063e0bf42608a292696147c014806b1e52061c16980f701f2045405181251f1e3e345a280731cea45a49fe969d105e42fc49a9030868320bc1a0407383c21ca40b980f701f2028c0358f8d0982061c1da83b7010601cc38484008a3f59cc70941e183c2152c28f444d81f2113228fc4c1141a20640f08029040a061c0e0811502524fc40c0891f09eb24a497841e1941a0782118cd3d1b5e32a45f88d990a3e33820f0c1e10b5613040358819030e39a418f808104620ebc69e80830db221a2118c5ab00d6061c11841e18b5613040358819030e0784118d1e729461b620f0c89d03c107e62d596bc83c335fc6d78177888236a2014d0e302ee00a411881f900d6061c26085ab0b3e16c4734831f0d5a1a8407b80f91f1a479c0d681a1034e3e3c7c689d9219a20bc67f959d03c108c60bb823100520454094817504a3283490d423183f2438c794962d1e5201ac8718d6503f205dc0c381c1046208346ae8a35086e357a118c469024e24444218f33123107e6871817703f213d40b6825109ea0c7c0bb802903f2438c040943d01ee08c2040c081149d08c627a831f046205dc01486ad222a1a840b6817303f23ca407c8f8f219a3dcc99144f58052438c0bb857709ea1eb42be80812cee492a2bbc14d123d13d60fc817721c6094655f8250846308c401481f921c605dc0358f29030e0bf418f817302da13d40d981050aee1b9c36f84bf264650f4527903b002a4e1485c8c1f10d2083459c88b689eb05dc0b681730dce1b7c37481f921c63ca40d682810cb650f4161932283f300a487181771e52061c0fc86e90dbe1b9c27a831f02e605b42f081ad0502196c07b80f902523e341429423286e124c16b877911e9196e40890cc8bc305dc2a5c173014513d60fc823189823dfa0fcd0e302ee00a40e082310b3e16c479482d703f21aac87b87ac83f303e407b95552a52130433786751e124a240fc81c8846300a479482d72af241e2014d0e302ee00a4394831f02e6178473a80a301ee03e408a8f8f124500a639490e31e521a0c0ae831f046258b464f8d651ac62f9c014851f067e348c79f8d5705773bd475042519bae0832118c17702f234740b68173063e438c7948e7529964c8c08294a5160a02bc7dd417782ee08c438485668463)) (q (ReplayFast.packedGroup 6 0x156c1ca822b022e0d8c0d38175068d0d8e1fa812306c50e561ca81a71cf50e562ad855d0cee06ac1fa85cd0682048c6eb80530166080c23986450de217d41c5961886c7375c02980ad016640bc1018473068e2bf44f583b4868f0fd475987090985056e138826b29a232348ae815a868306ac1a0826b271d0d0610f8a210aba43740d5834721fe532c3f589910682593a1a3c347043e28842ae90dd1f0a1f8c8b481ab040a599410294e1294a073427a4347843e28848b4855d21ba06ac1a3964f035609c412691690aba4374102834113224bc21a3c2052cc90d0675a949f1d7d0c7e0e694a485c711f46a842b987e226ea00dc0531d12397c00d81b31d7e038c56b80b316f50a2687f92f0850b1eac758422b87e20eda0e3cd371cea43440e3410b9dfe08ac0d5810b050a0fe4a6a42858e1e2f542f68ff48457042c25d8628821718a49b3855b0a4a1c247338bd50c164cc498240a182aa18a203bd2ab155a4764722402980ee1ad435486b30c1a00a41508bbf003218ac545852d076a3ea479a810b139900a603b86b50d521acc05080290456408c984422ba1fe244a014c60d0d6a028486f8d190a5a00a40e482b9055e01dc126831d23f20a8c0358139026e20fc0e68205261208ac8d087f6845738ac8858ce480531acc0358285014201dc30692050d6a3464754822b0546006401483b484570c7468c95f124b610846dd40a18c8a072403b8b5d1d6a207c35a860d01da107436483cd0d664e548c2831d12da57c4953407780d61acc03b8013236e1ad414283b50512028430692050d521a74082829503420f1494b82e3045604a4098803885c70adc40842959bae407c01c42898d660a1471a40a180d6183415080130d6601de14286b50006297403b8ef30b1901de14286b5076e0ed4306920500ee3b341f783c1259a511203bd0df0a4a140414286b5076e0f741da84690c1a481435482fd00ee0c7418c8295014244fc0e48cd505720adc7548399010606cc09684eb04522e0caf8964681431ad414283b5014201de35a860d0546500c03b40a1a1be0a1435a83b707ba0ed41c0860d240a0bf418e83190512173c96f95f108e6028416389208143489c0ef80a085130a5494d84011f1e13aca5242858c1a0a1414482a2850b0a14144c01320710a161a0860d0a5a0b8c2e8828905090b8e142860d05420b8c296831e86830a1430682a105c614b47ba831f83920e6c4f042858d6a183415083b3050a14b4902831f00524314754431f8d6a1834150852d0d521a745459554858b058c62842858a5a183435a86a90d3a0a147ab82b70a16072477c85d105120b12142c31d05c614b4354869d0c1a0a1455885450c86153c7ba85d10512124c73a8683003a20bc5f88dad1952418c69642858c1a14b435a850b050a0b161ca83b2850b183434e852d05c60a1428583950b121744144c01d08010a16b0d850a848359b4414422ba8260b0a108c8f52b9905267ab81fe81534c249784081a21632ca03bc0190732140420a40298c1a3cd4585852d0ba10016afd889d1b55000e87180031e5208ac0e08029000a020405481b30422052445381c91d8a39d4b1686b5029e33bc0c3815d09a2517c2c6807708d2032a108c005114e00a435a8005038208ac87182111cea42146a0421180521ad40e08005010202a487186dd04561ba484681b30292053c677818702ba134403bcc57195e36cc0d180768153069c89d86b502f9001626090e3000608c407c80f7038208ac0148187085602a41088181029e4504002908521ed00163f584d100090846115800321c600a40358f29030e0bf4354869d039205b432d85bb1d8a06cc14282c51cea3e34b1688c51222084442688cf068e242a108cefb0f0e3c4c4218905122a3fcc48640a981f200a421590e121c6000c11880f7038208ac0358f29030e1a0c36e86e50dd241ac84685f905fa05b40d9809b1f1e3e348668b45092639d441d883111a2232446988c3119a58b43c987ff0932236c10896850ad202a41de4231822a044c08b820c8457070401486b30d62000c8718f29030e060c73681811e82053c0a5857723f2293cb16822b1a86243a115d1410d661ac40949071048101de06b8820800b32bc6d98dc51a6635cc0028d4a800700a40018529030a00a400186b30d62060c11885290d321a94871818700ee182c144822b00f90a265e18241926a05fa03bc02900061a6435286f11bd61acc35885290a162c042a38076846300a400186b30d62438c7368e690aee07040d9422b98162d320d7c1151f7501de03b822480bb01740d741f980ba3a5a0cdc05d03350726354869d0de105fe2688dba8103522c35a8b2680fb04a431d40038982000c1938135026207040be81490052060c34e86a924a2438c0c38cef210a350403e800f007214b471c818502621aa498291d32d3a2bac7598cb680fb130400181c1005249440be814919de40e42c64003898207048718029030e03dc07c808105a604940948115210a4dc406f8e7500061b7c54180a302da3e3c7c685db02fe2b5c00a8083044e14948aa8a651c6624a48a4807c82ff000c0148081210a4dc407c80f70382130454180a31f1e3e342ed816d21c61b7c08a80df1cea04a4092902f009e2b9c11384b9132229942668a068007438c07b80f901020454014908501be) (q (ReplayFast.packedGroup 6 0xfc41d840b187e217341c5879908a2501a039c1ab00b23acc3848473020e073cb3481751eaa409473d84c280b311cc031855d0356156c02c82d31a1e3afc5968afd081e1204929867714220554509405980c6073c03980b1016a306c02c966902ea4f7a02cc073016a306c2f685f508e6041c03181cf0aba156c10e812900720a1433b81550de2069c4ef845700b10a160978129203611cc2ae81ab0ab6130c1a5845316ae44b437886790a1644ecafb832a816b02c4039901b00c606ac142821d025218a417c834b098604bc03383630a1217245788019002e2a8405a8a13050d0d8e1b19123191d0d8e60a814b07fd0d2e031882285f312dc2349232850b06ac03194d5039e1574b348175272a4c148b68339090505562ad855d0cee17d42f6839d18121bc2039c0730163406cb27407380e6000c80d849708d2019c2a880b12c96290c97c40b180c62b5438481ab040a02c42f681552cca11cc37884530252208a058c683035608142ee8d371952133c6d640738e1211cc08381cf03560bf4039815529aa117c4b68467272a59a41638339016105562f681548163018c0d582fd00e61c2422f8d5912da04a4b6840638aba018c1f896110161018e14281cf040a177417c806306960e6c1b18b9116e253145e043638356252410285dd1b3a15c4a108cae8697018c14281cf175a073c142806303560be42ae8999129244d41028caf1b26146c0218eea80c70be48b481cf0aba06ac10285dd074e0e841b2800f1e92018c1a5883d06c634dc3f580b917de2f645f6851b0086465cb0f821d0eb62f8c7a585390c3a1c5a1b1c36301723664b0a8ca886c72fbcb0a8bd886972e942b88b69147e2e12031c1cf16ca06ac10285dd00c658341b1857106962e2c51f8b6e86c7073c5d2434ba9922d9c7ea8b8c80c7073c5b282050bba018c6528bed1b1a097c28d8b5e80c7010c0318ca717de097c7c440638ae2018c5f88a3f19510be61429169039e15740d582050bba0d2c1b183a707420d945b2800f1e922ec46ca82f91b590d8e0d582851b890d2e6e283a720422ec217cc0631b410a16142844508560be424b91690aba156c1a58365107a004c2fa85ed06c50d2e24b855d03560d94007801107220d2ca6a80b1089d0d2e2ae81ab092e0a1430d963b0ab60e6c1fc94d725610a1621582f9092e45a42ae8365001e004c142834b07ad113e2fe8f490e1e4c12142c4970aba156c7a585f50bda0d8c142442b839e06ac5d885dd039e10ac5b4916903560814b068bb328c211143f9877b16e910ae24b90950696003c1ebc39101410be617c855d06ca003c00883d70dba17d438780b11e924c121ebc49705f215741b2800f072206ac2ad80671d6617f47a4839b07f2535c2398879221a18acb1d43918dd21b7c2f685cd15d63fd498242f9892e45a42ae81ab0ab60d2c1b2963b0022004c17c839106c617b41d98b11077b3fd42394391892e15740d5855b0bea1c3c1d98473262e0e44207850a86c733548618cc3296a114c244434b8aba0d94009855b235625b48b6860b08a61c240e48ebc85f3125c033903724a221e2142c49703c908ae30895e4816306ac75887090e220fd42e69169039e11a40338551016211cc228940707b20e2c1d081a703424094ab58c9d058e4c5c89a8c6906c64be2058c1ab1d621c24388827922d2073c234855b00ce154411580b11f6209ac73a8849050a0b4c1a582fd29ee0be417f434b80ce3ac4388834a850b088c0ed81c1066653dcb2b422b83560a12058c1ab1d621c2438883f522d2073c2ae855b016242e442890ef1fbe0f5c86e8057240e0e84b278ec1262e54aa058c1ab22d215742ad8eb10e120fd42e6827929aa08ac1d9879909860fd4058944a86c7474442c422ba8f63d8c2c3822a839f450c0e7422ba5ae18620e7c3630aba042c038806d025a046c0d5822b04d645740e7845f0e1e29f410f83bd217209ac1db83b114260e2c95084c2877b0d8c2ae810b00e201b4096811b035608ac135915d039e117c3878a7d29aa472c5098c8f2609073e03385cd0b9e073a115c1ab06c6535410f8f590aa206ac2348221021608ac1de82fd2036019c215834b9222210c1a5890c8857450c80d81ab06c6042c10f842b067242e45fe442b830e2df419943bda036019c03983bd2c9e525a1dec9111086538448e93770d0e3542115c12706c6450c1154363877a406c1b185ed0bea0f7410f822108d215740d5855b244e11c42158b5708a6142c73386f10cf2161417f86908857049c8a1810b1045105623383c913e50d8e2ad855d0bea17b41de821f0442489c093901b2286042c0d5964f06c50ef61fc847286c72c345ab84530a1657dc378422b9afe3144a268447021636ba0bac1ab068e08ac3ad82710fd6157486f901b22d24374102817529aa4044a70943082eb17b40ba422b84564e548b4821f03560814679823b06c60e545d1960d22150e56021844f24de24c21b1c9431af508ee6518b85211632920bac341068e08ac9ca901b022e11a42ae90dd0356156c03383dd0bea13845e38473073a4c1443f8d0f19a62f246eb81750476093417487ea847757e411d881704050d1e11593950682406c8b4855d21ba06ac2ad83b707ba17d42f683f9076a11a4239910d21d6142c1358e7507222bf4afc422b868245a42ae90dd0356) (ReplayFast.packedGroup 6 0x1440cd87112646066c384871100a2173c15a82e11f0a1f8c75690091d96070419682e285c301440cd85f527fe04ec38786dd2396414a15ac19b0dba0c142e790d72022070c8a181ab0c4e3ecc15a801304e246dc9ef42b58b9e01445aa41ab806606aa0e1c5cf21ae22040cd87090e220c1415a413b9aba066c38487110dba0c1402885cf02764dec78a945b0386220419992fb2c59070e2e7813b26f6066c36e945b202222040e183010c4d070e2e7813b26f6516c440819b0dba404402891430e121c4480481c308fa207c1968c4b1c1a10c4702413b83361c24388830500a2173c7c28ead0a8648ec09d81c1041a0ad67c282a5a0124faa0cdc0510b9e066c152803316a90a96028819b054a3e147568543247604ec0e081cd060a590c2e7820d2012042484d8271056a581c1968c771ebe4bdc98442b580a208341269690854b14947e0419b833613d4152813900a2019c84d883f0c4e3ab4a2d8ebf2bb90a9602885cf0a4a3ddc313828a833701442e7861103360ad41068f850272402415242b580a2173c0338ed48337173c028806703362d54082883f006604dc0d087d11f660adc37882f1151d066eb348051041a0c142e782b5056e1bc40cd82372aa609a20cdd115027105060a0819b0efa0b8229cc30f28c514de5158aaa8a43146c12f8ce085770aec8a28d648577186c1d494cb07360ea46b28c49057630146f48027074e37ec0b191730e5e1d4c3e48cc885770e9c6b2851718922f9c6af8d57004e058c34282ba8a3f304c24945118f4246d227ad143027113460358848899f13fc2829014899b494cad744bf842e1a4a1ddc7dd00a23f1a149c9e707760a4c3d144bd85a2448225cc14d1e2d1226a9182f103150bb61768df6863306ec90542ed8b4a16b47bb909b100107f60fe871d05da576a0fec1fd000633aa176c61f063212247d881fd83fa3c7c17690488913161c8f882eb097d120e0fe849288cf00ac012803116cd118e38f90b088c302e428d89411dd61d4c0038f0288a7489c0f890a2889f37343288dc8885712f485843ff80a217ea1ebd0271d5d0f3e0ce942c87233ba46ff43859a32489c779437b841e3262127c8fb11fa20e4442963d049d0dde385902280eb0e142be90e7010a492c6eb837b06ee15f4122867500e90e161d5838486f717c41bd4385a1ce0054008857d048a19d4a3d952700320ea41c24075a1ce004400c80150afa09142f18c1700ea08944448c672b550e169968cef0b190dee291857d249651ec0358ea70e162bea1bbd0e70afa492c0428a9906ee1aac352867c86ef15f492590e7010a30542f1837722d62a6472b82450cea00546e7834b050a2d321bbc57d048a19d48738085003200549258c150bc6503c1bb92450d5a0524b4d43778cea0bdc8d48c2f06c7124c471434ba1ce02142be924b044a45ac1134347a0b652ca0ebc5710a2214dc27e874b03ad0d06290807b07090be619982f485734ccc98d428580a2089a11fcfa30a4a1c246059532813304149c18099100e2ed429194d481333ddc2918098839f15f49158248838700cc36f86dd100e4044025938d03570384852419f80d654fa0bac9470801055603581071e162f0c09b804d07ee3b9206dcfd9125a2b8c48540cb80a208b2031c04707b50166619844719d1014606d8059195a016406d805122d231540d5805901b60144065806321fe177410291330e9e1fc46df8b871d92366a065d16900c60e846974063819618a2028c05101b6016462a8d83266a10c40318db080a3016493e805081b7157402c80db24fa05540e0930922d23dec893415582ea055438481ab00b2036c93e930929aa117c7589059217d05d60aa8709035601642ae80db24fa17b498483a7020e2a2c883415580b2157480d80db24fa156c0aa819f0bea17b41cd83a707e205d41bb9107035608fc19980510fc1067e06d8155033e01642ae927d0ab6019c8b483651ffe003c1bd8e7b09864c5c89a885a833f15747bd415581b615747bd80db22d206ac02c80db24fa05541d394d520a5055602c8155033e39f40d5855d01b6264485f86e929aa0d941cd8013192d055602c927d224e4c2206dc05924fa4c242ae805900a25b1c56a8709266a421406d40b5865a39fc199405180a2264402c81ab21fe45a450340a180521c8a028c0590aba06ac02890ff228e281a028c0a102aa014400a8f49015a0ae2028c155014201642ae81ab0ab6070c0719147016a014494a40b5835602d47a44051963640bc02680508387156c050815502ea01642ae81ab08c61b7475991cb06f6003c00b8365252a2c6c028c051076905d60d2819f035a0ae475d4155820e06ac02c80a108c2119431e855d228e08148aa83b51ebe12d468290fb2d31028602c8341035605545db8e21014201641a08bb70aba06ac2ad80891ec6161c4f7947b1c664a842e683c114fa45a420793c31f51055602c855d02aa161cb5a4155835639d4050c26b1251018e4b680a080b3055402c8063035602842f683b682ab055403180592659055602c83472b3101ce886847280b3018c0d5820500b21c3c1fa84e11dce12ec3148bfd2b4209ac0e1893c80b311cc03181cf0aba06ac2ad80590b9a0fc4759837304f21c240398129025e02c42618155071a0e3c01c850b2ad22a6c1e7861482ab018c0d58059016b)))) (q (q (ReplayFast.packedGroup 6 0x3144a88833d17e22f441d08ca91b5a34dc8e28d990ede1d2c3a9807b004e45ba012cd7f01ae075c21884db1b5e11046d4844718a215145d380252136159c7af917f0bba11fc6cc90191b5a15c469b859089b70eec4ee8cef150a159a218c0d70862075c217801301c6185462885051f4a35fc9b484471b5e25b4722443181ae075c84d841708e62a342b3442f88a2452c00b909b0835075e06b8dab058a314401184511a32351c65483791b5e544422386031afe51641d683a119fe36b469b81d71b310de62a28ba71b5632a406b89f90ea6412c009903909b50b166d581291ab216846bf80370ca20b12011c545174e36ac65489f90ea61c94011969306f10b1681c8dae81af369406b8daf289204a406b85ad1b4a035c6d79169085e35fa06cc05126dd035e1628d591b4a1514654962101ae314421891690a4a35fc86f8d47229e1d2c06880d90552153c67f44318b42456c6bf40d78a8a2e9c6548023058a58846ac8da501e2035c21696d11b5214b42dd8dab045a2fc498895570e961d4c0b080d10e4a35b47718eab1b1e351c06c83a1055251bc67f42c59b4a15140948c510862035c6bf85bb1b560b1465496932aad17265cc86288b770eec2a0853f16a200749824545826215148a18545228a16b66d78d590ca236aa2a2c12718a235fc2a285a1a76a16264a18ca8858b2fc407882c502c236a43ad8d6c8b0f111c6bf45698a820ad22a2c54502164dba2a2c4871afd136e6d5879b1afe38f45d34487888e36ba1bccee31b1d05fe1bc8487073e1b0c1f786b300061a9435885b10b3e01d426d86070c162f2c982862f02fd136e2d8862a890f1acc00186a50d3216c42cf83b907aa0de4243850b114a56045e68ab1034e0e8c7a189971ace35a45f48d7519ee47d499e4487a1de0de41ea86b300061ac4303860b1796121c8ea87bd02ff4c14984817f1cc635c2243c60d0c161acc00186b107461a246b78d7286f31acc8224373a30e0f62140cadd11490916413885f10ae188426d40a38252091418285dd27320494035810905020b4c1b98d050c52028c6bc85af26bd028e07b80f905a604a40908115024a05b4051822700a63e3c7c6884106f228e436a4373aaf6216c89a9657262e0cb49f78a5a85030914084812105020bf4abd8f4122710a06122810902520b5c182939911c6124c1568125260e4ec40908115261211945cb83731c861b84a37854d1f623eec4f5848727de385a122d6b1048909462498f7d2d2509169b6812904a1047e1f5913527f100162d8859f0d3e1adc355811f2aaa0eac1d284bb096a16ac2db806b048a4c2c002828108e64c24a4d428195fa51bc91342458b62167c34f86b70d56047caaa83ab075a12ec25a85ab0b6e01ac35882810b0e2bf475f8545266e0a5c92982450ad1161e35886b700d616dc2d584b509760e941d683ab023e16c42cf869f0d565554140957915c223b42c385890baa3f240d684cd0ad315a43d6889c8b1321a48ac85688b0f0f5469f91c704490a064288bdf213e1b1c434828116c215a66d78d7f085e369208fc6b72742593c2db806b0d621aac08f859f0d6e16c426084bb0b561a7c24b858b274215a42348473135e41a42dd8d510b0e0a7c49c45879486506443245699aba3744494846f053d047e355869f023d159629182b4823f148c230411380064d7a00dc04b1ef613fc15d83a7006a3574a658113023e006c135892924b60fbc9ca8f268037457446081a704fa32541f7801b2611157e0258f6b02763fe2225c44b1fb9157604c8ff88ab73194a2893c68a9f14942a3c543056909be6ae8d530846356a0b9c26f02da05cc0d942c5858a2fc2282c5050a020ad227acb271ea90a2e1d484f504e2149c2fa846104d60a2cb0893d285170ea427a82710a4e17b42fa846104d60bac8b4914300a2426c7bb86e5051606840d681331f4a004c944826089eb014484d93830a4e3ddc2f685f508c245a41d483a70fc213d4ab782eb122d13d68b483a707521f8429383650a4e01447bb909b10023eb415a85ed0bea118437283f907e2019c009929708e64c1420e832f02123c5c542833288c32ac415a444ba3de159a1f9c895111e227c0dd8ae281e709c43f04097805a46b40324027804e03cc04b4045808a112c73543d38892464a1b4c3c906d10e0e2e6935285cf1bc41738a8e85e71c3c59d42e384be1182170d0a70d4a2b741f942b98a4608b215ac56500a2157a152c52725523fbc2af41c7a4c20f4a0e1c70f09c23b9a0d5cedf0ce6383a0cdd2832b2d04ee18280990276066c2e78051213657940849143024a3a9416b86390a4a4cd20cdc05100ce20fa09dc30502760e0c0cd94d507fa43bc1c181ab261243fa0d5c47913ee369a0cdc09900a2049451283dd22860c1448987eb24de071c15c413b81320144084813b27064d742fa80510256173c9bd8f4914e6474c5db80b30c3e0bcc39a413b813201440849143024a173c75283051dce53543848465239642d4059909b27e20ccc11f94f718d50266028819b0dba17d40d5820d0276041c23291cb01324ffa09dc1ab033604ec38783050386532c49a41c38b9e01440d5820d26f6066c38487110dba0c1478a8543247631c419987eb0356066c09d870f126906ae0cd87090e221b7418285cf056a435c8088881038606ac31382a4856b) (q (ReplayFast.packedGroup 6 0x1a947a68f570d661ac429481310862548417a44318a121834ad54421a5de2f9a1fac48519910cbe8bb909d2cd10c2e59b8cf08323407476981910e821f52158c3ef00010a560ef828484c70c2c048826285270704630426f97de2fdc1498bec847737cc24942378656000c19441c38a5a437a09fc629086103a60748129027d056e20081c2827f056c00980e9046e04fc102909b2bca159c130824d006e003c07c81210212281c11d8b5d26120fe4340423b84d645247a486e11e6e3ad432285cd016657a41588709065d04fe11b815b006e04fc5de80e9049a00cc0078a0704763d2413790b9043a159c1fa930084df08dc01b824d027e056c28280110b665aa211bc15b006e04fc1268033046e00dc503843b0c9e361a11bccb51b9a362c5fd9491265d088e3fa85b2838721a4000415b88ce03a209fc0e90252093401980370026004407c9371210a18a41dd88190b6643a4a27827104d647ac3a882370d52408c2438a072d1e4c2432282d7040a08ec22d842081d300cc07480cb045a4dbc01980e9072a09ac0e1823701f201ac065822f027e2e641ae8ef70efd04fe1ca826b038600cc074822303d2561c07c822d0a86032c13895e926c6140c09f815b06ee3a0c323906482b700cc09f87e301d208b41ca81c30196088c07c95e926c6140c0f4806b006e3bdc01384011d9a3d7cb27826e827f03a4019822d072a09ac0e180cb044603e4af4827d03d201ac2a8827105fa00dc00980f108d2048c14a8117027e056c23d92f91dee3bf47c088948387070c01980e9045a088c2a18205072a093401b800f04063afc8a482b50a1a08ea0e1c03301d2088c1ca8013002239fc14e95e503d211fa074c03311c62b6c517803311c62b6c0078b3925aa0e5413584f11ff2004c07c80e92bd2153c8088ebf0a8a34740e185668a9f08acaf287090ac1151600780330ace1574b34439580660e5421b83950a4600cc0659256872b00cc8bc423b872a442c11d439599462e8c6c48d7b0a360e52243c1c9291a259a158c2b104fa06ca23fc50925ad119e01b919a889354fc83b94b88387070c23944378a463f02218cd050bad10be08491fe884f1b94aa99115058110960d38a9f0c4d0f6e2338b6d1712007c5ee438d871a0f6a1bcc60b2ab50b164cf83328523273c52189b0846706ec0a0420ba65a184c41141d794be10720aad23d1541054e2e785cd2479050637d87a92849042e001815d212617eca2e83a31fda0fac6e18bf5195e357c6ce82150a2a3382079c3ad233503be907932507b1039e70c8ccf04be303206bc3a701e501860308d7081ab01ac44e409787520002030cd510cae35d2022c0610262011401a8409228a450c52a83a70ece17ec3f58271123501868a19145006a1024030806384e2244a030d0fb292e194470e4045a28a450c09281271ba100fe0858566807b0134031402380d622b4200838f07b50026083815508c900060eb8daf084a14b47bd802718a2008c6d38001087236a2000c0451b562e9c0138c512d260004654851503ae36bc212852d1d5635b483e8bf1012e05840044001995201840228dab03ae36bc212852d004e31440118da7156e351c06a80d719fe039c5d3969313f2555c2138bd30e961d4c6d28d8f0eba0344392860b0a9a483c38e8e6b00022fc42858273054e001c01f803d036a02440b0856b04660a34148866b0281035e0138c51008a36ac016820b1dde1d4c39280e725d22e9a030c205008a36ac0138c51195200b428a80e7174e01846b68eef0ea61c9473580d70011039e0eb8daf228a1092030c1d71b5e10940138c510046369c21c84271b52580c6d24045804e10948a18045004604e2022c42503ae36bc0138c510046450c6548ba7109601147d68d8f0086039cb0982c5060a351c6d680d50a3634dc0ee882100c21d2c006808d17e1039e2129143174e075c6d780451f5a363c0218023004e31446548cff1e0e596c04b8dad049a0c148948b80808b008c6d3802718a210948a18ba703ae36bc654852d040a08740288cff0082025c974965b049a1c846d6871906f2429c2b48d8f1dda01142248da50c1646ac8a88d19082e054c07380ee843f087c2af4425804e008ca2642c58c1a149410e823f1ed5075e0118da7004e10fc62840d782c22fc2013c0231b4e035c6bf93a3086a108c6d480271b49035e0118da701ae36a421b82c481af10946d280d7085e4ed40eb44258046369c21282c4885f10bc0928ba6885f035c6d58ca90046369c10b915b1b5e10dc2128da91b4a075e1d08d99075a32a406b8dab0a2a0dfc5f88d3702ba338206bc0231b4e035c6d2842303ad0f9e292937105690de62bd824d15ca1acc83e433d8a821592162d15b1b5d035e8b480231b4e035c6d484351afd035e06b81d7a2d235fa06bc0271b5e008c21d8da6804f0f9c8a040238046075c8b48d7f004a08142c44023858a151401280d7004e089ca2c8022804f009c06b83a11b3232a40128051075a3e948ec8bf11a6e36b400993e907110b166288d7f058a121c012805100ee009a162cc510b0e36bc1bc802282ef08b4028852524ad009e013936902ee36bc06b852d218905de6d48027088a3142013c2c5004a151402880271b5e14940949256804f45a40bb8d7e804b15145d380d703ae10bc6c780430862136c6d7802522d2) (ReplayFast.packedGroup 6 0x3e402b93951f1a1132081c127030e008c001806d0f0603dc07c8f8d02062cb45ae93091aba18a473b41038c523414b278d648047040c03580f701f23e340c3805110d2008c00041038046051c02880f701f22a640e08dd7197e1fb485d818700d62d8c0ad40279f1a056a011c027028e03e47d2805101ee061c0e0806b08023e340d98e851fc20224011817904ca0ed2011c147038201ac07b80f9030e01442008f8d294a06cc7428fe10112009c95c8a99032642ec6eb8103004639448c58abf00063e941028181075644e483f4027828e014407b80f9030e070403581a502f2009c20081931f1a42ec54c8d03294a05d455a402780060694028818700d6081c44e8026840f05e407b80f91f4a061c03582070a4623fc1d28b212dc221a412a420781ee03e412b83b11426022446a41a5828e03e47d2805101ee061c0e0806b030206941db83b508023e341c78738834b01447df41478006069c0d28747029a052c0b680f91f4a01440e08207028e4bfc16a83ed05fd081e0a7814d02da05bc0c38d7304da081c1f5426d82da053c07c8fa502de05340a580f705160ed41368f350ae621ec85e428b834e06943a380f901ee052ca358564828f03e40a7814d02da05bc0288fa5030e4dbc094846900d6448418189b31dee4ac426c87d30f86051c3108dc6828f26344b981470806344a06dd187207d035e03b80d7051601ac7df93470ace154423482c500060bac1f9800305fa0f74163840121720b5442386e301b6170c93343f389c21212175c2c500ee035c0358fbf268e141417585270736007473a84012172492c6ee42eb858a0fcc03b80d71f7e0bac73a448589d211de499899e85d701dc06b8fbf051628a403593470a0a11dc27584e90e6a0bac35c4477880242e491143f380ee035c0358fbf268e14142708e75080247c485c83f2858b01dc06b828b1f7e121423b807701ae0a2c7df8567074e0b12242c07701ae0a2c7df8567090a0b1616a96d5065655d4162448581ae159c1ee846909c20b54242428b996e2a4a06bc07700a2035c63a900481af014414583dd058e11a406b428b851617c423bd26f21f604a4223913087e7492c60a40d7a9620a7a03bc0770be20b1c23480d707ba1fac14fc10928a9035e1fc8077a68e01ac06b92c1162a01dc85c82871d72100203bc0d7162a0eac03b806b07ba11a409480030a46154451682f5104e221c447889f1d72213c592829f07e5035e282847701ae492c12380851829035e03b806b268e42e420084e10252035c9964077a3b206dc03b8fa2836f3e2c58a4077836e04a403b87e0836f4d1c2b3806b0d8213843f58401217206da23bd347099e11dc5548286899f095c2b383dd08d20b54b6a848509c2121c9559166890f031c49e4485858e515223bc2570ace06de16a8469058e15441ee8003110e06dc23b8907090a170c30d806b0d82211c2708fd9125911de23b8704836f000c443856707ba1544163846905aa24bc20381b712964b742708a26890b000c44383dd0cbe1bf423b880b10121c143ed87e72d5e17942e189071266242a1bdc7af06f50a063528280814b02947c241f3801e07ca23fc0510dd510c637e8f008687040c1a1415380ce054a20dc2d3099d0bd613382f487870bf4af04391ad3a08b21bdc59721990c2e169901685cf11a434042bd8786231a105c1050579081e126891e840313fc68641f5806a579a0e7c20f040e111c3a4407380e6049c0e7813104024bac36240258ace2e6c8a1812704020094238820a804b159c2f8802500e607d49ff833883eb159c2d584310be200947c185412136148c0e7812700d60fdc09690e706720e440e3407382622674218806b07ee046c09381cf02620b9c569929f0b56166c2d3952903ea0fc41d585f3165a01cc61c90e70ff60bd480f8cd1066507d6035811b039e04c4173859b0b4e2ed4ad585ab15a64a7c218812707ee04b4012830b0a0e07d42a690e706f637cc1c8d581074a069cacf82f486f752e4b25847f299d0c2e9098ffb052e42d419c42e78262080409382e700d60c2c763800526590c2eabc880685cf01ac41f8131086223fc17392270402049c975830a85cf10c447f935502620804093806b07ee20fc0968ec71ff60b9c238830b8836208a173d35502b617647d880b3149e15f463f9109230e30fa0e7c431026204241ae91211fb601ac3568b810dba4d541fb815b05ce201c7fd81cf1f610b9e7ad84d4856f211415b82e6841f0e44185821506f5081e6248207042a083c6144207986e081c6204431826204b42188f050e263f9c03584851dee0092242c3a9024e0804233c3ab265910c69758467150210c2233c201049a5a642db8afe88634bac0938131189208049de439788322c32100c201072e18a435886a51fe9080601f8431072e080403584932a7e0092218c5290b5645b423383a50861119e1cb914522a60eba1cbc529228a049c1cb83ab0b5612121cbc06b107e049c8a284670a5201ac2008397009a011c8c385d10c160eac218c127228a16321cbc431090e16dc0bf83c7072d121e1d581270a524514242d16d0b1910c6218806b107e049c8a2840108cf11c48d583ab0b1910c62d5862c840310c4294804b0262080423390d488ff0b34a1e44318b6e14a4025813121aa080628384310401119e02581270d32))) (q (ReplayFast.packedGroup 6 0x5aac8c54027818e18d4011c1c101f203dc01180df029605bc02980c7004e16bc06d4053834e3e3c7ca94b31e3d009e07b80f9030e01ac013805301b705bc063814b004603dc07c81c104d609c40b68c2b01e632fa029c0f90812052c0a380c701ce03dc0c381c100d6040c0298797047209fc0a780da80a7052c0638267004607040b680530ba5040e063814b01ce008c0e0810304ce05b4a52943482070994081416f818e03e40b7817308125aaa0b9c0c7029603dc07c806b02e63e345e4826a82df031c0a5802301ee03e40b78a0d06ca13fc7ca81738a9609c20b7c115018e052c07381c10b5e0ed40b780532ce22a620b7c5af034e053c70781728297031c0b785af018e052c135416f8296031c135806b0382008c07c816f02da2b4406382fd01ee061c20496ab004e2ce478b953f042105be0a58267018d052e07380c701ee03e40c381c100d6052c3cb823902da053c138963321721024b3e414b81ce052c063826502de037c07c81c11f4a124c0ba8115167a254a0bac0c702ea2cf495041758046061c0e0801522ba23bc673416f81be4f9a0a5c1c1018e039c13881038afa5a92073c0df018e008c07b80f9038201ac0b7817901ce2b44081814b0afa1e5c4a98b792cbd052e063817904cd040e0e0802301f205bc063817901ee014c817826701e71e5c8ae81051e3d039e56080c681bf053406f80c706360704079818081bf031c8c5814d018e008c07b80f9030e070403580030c52039c568843715b62bfc081823d205e32fc02980de8207031c18d826681cf031c18d8269000618a4063814d004603dc07c8187038208f48178a9f197e014c59c8aff01bf3594b059322818f008c07b80f9038201ac11880df018e000c073814d27e218a47c68103021639d48ae8bc9153e2ce457f90fa821718a49b9962d1ac9040e18b912081cf037c011823101ee03e40e080e703663e3c5a28e7501ee008c11880c7020603e40e080e703663e3c001832b0296047c0bc8b4501be061c0ae810b0c524dcc69d8e011a2237f46038ccb119e129419f411fa18e201a085c10301ee03e401182310382039c0d98f8f018e000c195814b1e8a50ec1654103804608c40e080f701f2039c0d98f8f168a000c06380df22420bfc6a88e752c59039e063816d2242053c0b6816f0006031c011818705fe039cb1683eb1ba5039e0a7816d02de000c06f81872562039a063c0c701be05e43f580030252061c3148102819304240ad40c7800604a406f8023046203dc07c81870382031c31480c91f1e2a642a58577090d032600180c91cea040e9b989291b81032682d8b44818f0324011806b01ee03e411881c1030e031c01381b28193000c31485dd01ee03e401182310382061c06381b31f1e04a406f81031cea43fc8ae947b01924c22081c0f701f2008c11881c1030e031c0d98f8f0006049406f815d1cd20cac9b98dc7196a37345fd83eb0a363334364853728f634e2063c16d0aee031a06fc0df020605e4001811f021604a405185e3075216e4316921a8217037c081802301ee03e411881c102da06cc0358f8d030e056c06f8103004603dc07c8231038205b40d98f8f000605e40c38e270c5205d4a1a80532196554c81790cd01060e4c2f983af03261324085417581be040c01180f70006389c0e2811f02f2061c0ba83851682064c99185a72ca9064e6af943d07d505d69088f7325624c8c6af414b82da05e401181c1286a0d1c897411f830e008c06f810301ee03e411881c102da06cc0358f8d0b36056a06fc023046203dc07c857d01bd040e3d68103023e0494011810900062e049b693732922231208fc103058e1eb407b80f9030e031c54c8f8d1cd2125c23c9320818f000c0b7814d029e0bfc063410383820d543d680232c5a000c6a882ff2d124dcc6b240238206000c011819305aa18a49af96948047040c011819301e703cc13840c78c52047a011c19302060b540e0800302ea06bc01186291e82180417f825726e635e2011c103029605d40d78003018e064c09281290046061c03585e31cd2498c1c89186835f06bc0bac103000618a40a5819305aa01ac663414b8006064c0e0818100d607040c3810302520b540c980c7040e064c138814f029a052c0818115024a0b4c094802301f2061c142912526b62ba48c1866302e9081e1f891e70b5e0ea43168f4105fe381a063c103018e081c2d580a2840f031c01185fa823f4dcc1f58e1a818f064c1038271040e064c08182d5022a049407b80f9030e070403580030c5206bc063800110ea3e3454c90f3029e0cdc12b811e835f040c08a80f701f207047c781af26b60c4a103c1030006028a0c9c06b01ee03e4081854b1f1a3e3c0b6817905fa0b5408a81250252008c0c381c10006089c1c8829300a62f242839393205e3d44041968302ea028c1ee8c8082eb18a41358e75126a0fac9b98e4e8207008c07b80f9020605d47c790f502f205b4724822c82eb040c89081930206406c01180f701f2061c0e0817902da32fc0ba822d157e458450694a3076505d607b80f90382064c0b68cbf02f2040c80d818702ea2afc8b094a3271505d6081817903260d64314802301ee07047258f0b045205d42838c7a834b273c24c89ca8327008c03e417595ae27b41014147a13a041c0a341038206008c116414781ee) (q (ReplayFast.packedGroup 6 0x9cc9098ebb04da44ec059924b1c7e0b5a13cc5a70b3616ac0c3858b1cfa05340a7959708d25ab424992a711e223f447c86f911ed09ce0008c0f03f6061c077806b0a0e153424994b9040209cc2398e7c84e7141c2a68c0f03f6061c0358001092652e410081c101de09b42398ffe84db26ec0d983a5164d015602a89ea83fb0eac0fe41fb838e16ac0c381fa83fb1a5c0be41fb85a60424163806b12ea216c4b48985063226020f0d2b12b91071e2d58629021255ec0e3969481df16bc07785eb0be60ea40948023021216ac28c904d06665a9a0eac817158a03ec071836881df16ac07741c78b5e0cca077c5af0212008c199957b00d62c4a027c1fb009e03ba09fc563038d0026084800881934764056c33d179900f62db817f079a0b82013c17f078e0b82004c00900d6009c38685b714620b5482282d1039647fc7b7815b03fa124c85c81d500ea0dac4654027815a009c9aa800926da0b542b3802305a228c40ad88f3007902b600480ad23360eb41d191bf00d628c40ad82a500d60b5416880a309c600f2056c00900d628c42c5935504aa0b54168815b007a0e7c30f8493049d00f60ea93ff09050026a0880c9001200f41f885cd120100f60e58f050dba0d54004826d04e6032409f8c2324c616e42bd803d29e62c847d888ff0aca28c403880ad050e22b48bb92150fd902b631380ad03c24b3a004c273019228c4142820d00d604240e5883f07ee3c1436e86df001209e42128372850b09cc0648a310b5e28240e58f050dba1b7c004827906e6069c7c28627072a2b4213cd1770fc6415a139c27904e616bc14242878ba2461cac0428596a2375213cc13f04e704249aa425180d6056a064c06b1462032209fd12104ca04fc1cf826d04f20944139918b0b6e4b9c9728a170c5246440718be0827f09b413c825104e6089402585b70b5e093451883af027e0e3c0e592e7115a18a4a238be0827f0814a56813e84f309b42da8f7a84e709b48a185b50b5e4764136833d02ce168c12881cb2d6a27d45f0426d8572400c3888cd884a30944002810926aa282c133c565117d09462d78251075613dc1d2806b079e189c0e587ed00923f240ad4255860a2c52128c3ab09ee0e9412a826709ee01ac09282d50212159c12881d484cf001413381791e79099e26191210212072c19888ff13ca038c4fa91911e1909561d285b723360e548c584c3102e03ec79280e31cf108c60358ef6845304b48ae8aca826b008c09a42119dee00020b3c05102cd078e011919083ab112400041b7804652220c8c4a90321040e98e8bae81ff040c33f80fe820726140b58897020625f20b5c4710ee21b749614103aaf61d8207fc4f727ae11a44c2897d01fe050c44b40ff880a3e443e387c101fe05ac08188a282d710147c887c70f8203fc3e5874500d606dc42d816b122506de4b78969062a42020b6c9c30ec2272209dc5010a1215ec5e640c384d201da058c051241e11fa057c0af04e201da057c5af00ef0b1c0338077060a1fac05880af0e123acca678929053d02be05880af00ee0c143f580c3125235c2061c10929ed02c693e8077825e047403b850505be1eea057c0af0006014484d89130fd61bbc2f7819319a204a489d8c14815f0c140ea40778b9e3a9403b813b015e008c14740af821201dc09d830504e602bc5d08d7719422fa405882a70186519c67b8a1900821d640f140c380ee0c143f580512c8654b2058c05105ad02be02882d7015e02c42fa85cf02da030c15786f10b0a0bc49c240c382da3ab40d38077060a154486986e505ee06dcae180c282db173c05780b10bea0acc15686f104220f0a057c077060a1fac2e78051050e3a6c8d19643034e0684156905d015e0f0ca9640af815e02ac0d39248816302c403b8305045102c62e78077060a17f4384827929aa29fc02890ef217242d47d68f191cc21fba03bc07702da02c2114c7eb045105b62e780510e224e5c0b693b88163173c02880b10fd61eb45cd816d03261222058c05100ee000403380b11f5a590c8778ead0452533c0d083ad207902c603b80510aa206dc17680770262173c02882310a820cf45db8f1916864e5402b837d04f21c3c85a80b11cc2130c1db42318002019c87794cf109224ac81b893f2cad08a6033800129aa09e453f94ce84330ce400041b78a4a06dc10c870904521a6c230422984521c24541908c84531c24292869d08c108667d18051213506de0db85ab0c510856561904c836f0854b5581b7042a361c8a98dc3043204a421a8dbc8433370c6c3844318b108561d682150432456c7e882290b6e000c359952f110d08a68ad8c590a5245b42168db484330eec7c58b50842b370c19e8d93075200048a18bad0a5243741d18f871b3a0db45fa4177a28a05da108c5852975082e105913c840f06cc550897683af0f74a9f8383297106be5ba84471729064e29f85648303086410a821316e505d6070802301f505ce2948a9d0b7105be40f8b9682db148c7bb415582aa075a0a5d13d056e082a0a4d0290291051e166855723b60d3c36983e882070b441ae40f98fc63e1418f40f78a06142428385930bcd03ce76d87c51fd1039eb1692f281bf159c86d96ca81b706ec43740c78aae3ff2029c635004f008c0e0832120ba57f438f918a8047070407c80c700460c8482e80270812) (ReplayFast.packedGroup 6 0x1de42fb41ab98f62f8407184a08337066c291826a833706b40e382b30336149c291827f20ca06ac9a381ac838f066c0d6821d06460b5a0d6c1ad0a4e0934a5441ad82ae149c29185030a0209ac0d681c7040a07a42d991890032579475f83b509764c242398288838f066c1919628835b066c191964e8337148c13841578a460c7413840d78a4e0ad2051cedd03b900f60118f54802f005c05180d7000600f416a8023038207f2013c02305b5005e01380d7206e0864051802707e2005a051c5af004d005e06b8017216a30fc05984b8802f009c00b80a3024a040406b8fe1007a009c02885cd206a517400181c100e204c456582db28fa3a3411b83a5053608ea080c57d28f6492c4dd4017814600f400a80171595035e0e3802681531c3c1d68ff481470784013403980460dfa013c06b0202084401c8131007a00e4080806b0802086c85c8221237e009c1dc839f07520eac1a58221040a028c1b589288147360c5f98d9b1b7632b4a11834080730404035839f075210048df803d040a00e410e852301ae42e412a859f1bba0cf40c9925f035a492c2328bd7015100e60518038827f19ec0ab848e807301ac08091bf00721004013839f07520eac0cd80b321721b0c91c813f0bc5066e0358101237e00e4200802707520eac1ee82c70b164d7c0cd84692435066eb2080752d0a170c4d68865037a0a1203ac959080e258201cc10100d646fc200802707720e7c1d483ab014600e436180030a3205cc356807503f62fdc5f58b6903361e5471e41fb83f634d46e58d9f175e361c597801f0a3a1cc20fdc19b0f2a07ec71e8d7d1a4e35ec03d85750a2107ee5d98bad08822e8a0cdc7190f3e066c8da8b9d1749066e6c68b2f1a5105ce6ba8ba11ace35a48ca8e3c807300f4113810100d610041e4859f237e009c1d483ab00ae05cc7d8921b0252305401c819a82e70e4401e4027804e4db2080c06b020222f40b9801d0976040429481650c56182c2c64173a6da0406080852b003a0eb41d490b118222c84506818721620be2080c03d05aa040425d932d02cb04a41bb412b85fa0a2c35e4101ad56061c32040df8a0e07c410040a385aa00f6051803d039a12ec7f8801d25a60e7c238812903621a641bc858c8147028c314812a8147059401e818701460eac1d480df146204a40d840df866653dc6b38d73088235e2051c165020223fc01e80a302ca00f40808187075a1904518812901bd028e7fa939901461b6c238932d03ca0e8caad416582024db2095c101007a01ac0b296ab0752118a080c03d07f216bc3878fbd02010476495893d206624da03bc8ab117240cc459403d807a01dc8df800080ef0474095803d00d600040ad83ab07520e7c30f80771f6217642be81732436047401e800100d604ac1cf815b00ee1b0c30f8fb10afa17640b983a9075604fea2c8d1280ef04ac035815b023a00f4000839f0c3e01dc23482c705a257d203bc03d000201ac0958077023a056c1cf861f055a0b1c00486e10d5d0476095807700d6162c09f83ab080246fc85c849311f604740fd8c2511961eb47b7836a83f707ec47c883911b258f43b2411d80ee124c01e82c708d2572c09f806b0256100485c83ab04860d441a9811d02520bd208ed1bf0afa047416f4243825604fc8df83a907563e5c7b78a36827f00f4000412b821216bc01e806b0202049409580010b560b1c0fe80ee80ef00f42b385f1000100f601e813f020204c42d583dd00ee0e9405183a30c52128211dc4e324250686430899480ef00f4121813f07ba01ac16393b1047652e4249946f00ee3e84388964b020204c4763811908ca0ebc24b82e71b22366c521960880ef00f4084803d027e01dc612810080ef01dc035823b027e533c01e85ab06661eb203bc23b00d6090ca5c813f007a01dc24983dd00d60ebc763810080ef04fc03594cf007a166c03b95c102e21eb203bc03d027e06842d5916b00ed068603581a1252e2b44080423b87ba090c01e85ab027e01ac16385cd1be640d42498fcf11fa23e45a48838807b090c1ee806b10d254fc11d813f048601aca9f83a3049e04c4b5083a52d1a21a401e85290882524201ec3a3074a15ec2dc803d1445090e09f8567060a04c4080413f84860f74035919b0b5e0e8c434953f1be604fc249428b932e19d4a7b424f846201ac8cd83dd098a23fc54a828b0b16093c14781252732454406f428f952a466c00484c529ee13bcae2428b8ace0c1403981e0850f149c2b44285ac82401c61a4273804607041a1947700e229da0e9c1d31e0909b61f18eae83f7008c4b141e18b5e04062d5807681df53dc21484ad2642131c19a88aa80ef01dc0778109020253dc19995c481df04040fd80ef02120b1c035888511e223f4b1e8e9311ee2a3479094b9245223e473d8a4308d23ffa0a7c3332cad01de0808109066601da080c5af030e03bc08485ab020239f40a6814f08d20bfc0f0410181de040489d82fd1ffe11a40358109038216bc2d581fd000209cc0c3858b058e09b424b83a5096e079c1489407168e09e6b2580dba066134c06d426d81de07040be410180d6042407781c10b5e16ac0fe800103f6061c3f681b3182a09b40808b27060a52e41d684b72d424c1c20c95ee84e716bc0e080ef021216ac0fe810901de07ec2d78c0f04f251742cd85ab0382))))) (q (q (q (ReplayFast.packedGroup 6 0x162c0d082c906921e243f2868f0d2a199c3348497168e218c36483a30159024606f85a700ce16bc0128305002e22fc304800901120184050859b041a52e4ad5849316a23d6a012c5af004a02a423480bb00e6036c04a810901be0f7402685ab29ee1ee404883b9066605ca048c0df00ce005c12094cf296e52e4b258edb0f1e1f6c412886f0122060204ac0df07ba01341d2940701b6005c05d80732cd200942d3945d029e04043878307095e4a7c04a8b5302920a5c086410181be019c00b8100829f009406f83dd009a0e94a0380bb00e6019c00b84e50201036e00b8469029e071406d414f802e02ec039811d804613d205ec02324a102ee23480bd0175036e81b85ab01be0f7402680670b16125c1d284b7280e2d1ca6794b72c96022406d40bd802e071481b80df07ba01342d580670b16078424b83a5096e09cca038b4705fa533c13c94b6815b2f9c6a9802b015902ee01285a701be0f7405d870f017a40f40ce811d28ba0254248840f0779047605d80df07ba02f405483af0702013452585ab002e0d74a7b806706ea03cc043814e817b16ac06f801701760d74a7b80670b16125c257811d00ee02f20c1c1b5037622aa08ec82910ca21cca15886c817b0d74a7b833317d102ee01280df07ba01342d5846900ce162c05d8497074a501c12094cf296e0c4480d964b10ce417c7b2878f0f1226e443787370ec6027c04880bd04de098a05dc0a901be0f741d78205004a16ac05d838b067102ee02685dd262e060a03bd4f7017601dc048811c830736145fa8dc32132364a054c0df07ba01341d1940725d600940338017045a02a4080cadb29710096028802500a2169c00b8fc081bf00041d580df002e16ac0db80df0be6408c08485af0201037e00b80df00e616bc00083ab03c217cc2d583f91fb60406a7b8429066635ca06fc00101be005c2f8822c81bf00042f880171119032600b841b2255022606f94b6809b013402880c8809b0224039804d002e4e54b3440c9809a005c9ca8224809b16ac04480170b9a03240398051020215341f8945d0b5e484c84e845728b2013403895690c52006430c8299053642d4574415182a2407a080c0c9011201cc02882108193032402881c681930cf400b80c9241e59a2064c089002e345c90c90b908b20dc438e82c107e2171485a8297242502262d780c9060a019c00b8089041a4d3c1ab8033285e04040c185af002e02241068067107e4cc402685a50e1216647c98673198638ca0c1c0c9002e019c2d78089041a4d3c019942f06ae4cc43b691770a0e15240c18ac3191206aa0c1c017060a04063148c1881bf0c34a674089802e0224596810107e2037a080d09d0305037e00b8089165a0c142d788510202032406f8eb51d7e4efc30b82150a1615ec4dd81a720a20a8a10ac0170b9a117c384830527622b841ab8529042a3062044c0c90b5e060c2a6909d272a2ba4b5f80b30afa0fc44dd90b501120fc418293b128ba2f0c00b85a72426494c20982f715961f8a108c0170449032618282110b8a032400b820d048608441828067276200041fe8109049e124c403825507ee232c99193bb2879095603390b92971093e106804d0a9a41049074243860a005c35988be819308441828183213a03249d88bc2842b02942c142118be617ac10a830503ef005c45f4183802e0c1411240c988b6117418280170a9a015c9ca85cd20f20fc448080c9288e160c19940c9802e16a4064859d0999032600b822504ca5afa056cd551ac253f46a9400f87ba003c00e8609074602b429580c8815b003c00e83a30a56005c7bd83dd045a311a007c211074614ac1d68a0d1ef6060c0078869015a168c12186e70baa494c2468017047633640fb4243802e0f7443490251d3102b600780ad1139003e2958365001e28347bd83a307ba005c09c8471204a3f249a442118a56005c1d68a0d1ef613d2056c3a30a5609341d680ad24c60f744348e99141a433a056c24d07ba084443488ff0a560e8c0564211849a0eb4295921724c60e8c1ee8211262e42b41ef421188120eb400b8035128a08b4a9f41838752060c054818304320e8c29589bb1ef6005c8124183875a0ea4035821125d6090c03580012162060c42d957b1c162eea121c01700d614ac55982112162061c7fa8f7b065a1b6c17d40f39052219443980f310d907dea9f93172d1903de38e963101ee42fc0fb8814826b125c23481348413383c13541fda612599a0d7c25f071104f67018c4a80b3016409e93df266a08240988ba2827b016410481df27be4cd40988fab2d7101660fe8059026206bc0ef813d196a016409881af03be111c78841fd9f3e312202cc1fd00b2335a0d7c1af171108ee00b844a828b19446e3408ba946022a066c0cd083900362b885350a1e13f4021879f001a10340a2939e8437149c2a34207abd20cca0fcc6490c9a19440fc420181d2397a0fed333185a10fc66e41fb88aa185c10341d183a247ca0f0c023064d071e00b822c830306045b5419b9be2379206cc6211b81030e2ad8c48807f03640cd80c3007e14941dd85050ace426c7e0853d1c8a005c5a88a851c1d030e01f85250ace3f044ee8c75002e030a0cbd4d5032d066e81c85bb0026136a0abc543056a438c291852702ae06b40cd821d1d2a150c2b3870916fa31dc88c8121025e) (ReplayFast.packedGroup 6 0x6ec1a280612c520d3c3c787db012a026c1f883f9137a273c23792788137027404d88b8813b00040128067206e12dca5b90af1d65026e5468aaf139d02560dd8061068a58a41a7878f0fb6272c04a89cf0cca272c0d280958e1e0fe404a84971fe9025681b83f9037601841a29629069e1e3c3c2878b0f820ff42348471138a1fe4202836701fd022623883fc80df1884319846b22c501860b68345004e0144012806700de02242fd80f307ba1c3c03095e901dd0186012806f01e61bcc0b68345004e019c42d81bb069e1e2c3b980950136065404f8ead22ca077c8828061132502560b6802500de03cc3798345004e06ec1a7878f0e6e1c3c02885fb07ba030402d8113004a01bc079870f00a217ec1ee816d068a009c203898080eb4b644b0406f812a00041fc806f02da0d14013806700ea21bc2038135066901d60b68345004e02744b0846f00e902760b68345004e57d40b68345004e027417e83490f1e1cdc26e805b00de044e234802313b64c22048c46f080d01be033816d068a009c04e82fd06921e1c789809107ba0fc41fc806f1f9a21bc4b089b902823ebc02d829480df125c04883f9004a01bc710839b0852027404883f907ba0bf40b68345004e222c490406f804a01448928e5d092e027404883f907ba0bf40b68345004e0ed408993fd13d240e48a28011044e088c948806e8227125ca57409d804a09c40b6834502e6044c0b68067004a060412b884903760d140138ab90f0e3c4c484809d00a208142ee8d75194214545f489410e9a1c6c2ac8a3d0a6609ea0b9c0250302095c0b683450a323284028816d068a14646ba82050bba14545f489410e9a05cc38d8e9d034106060b6834500a208142ee81810a3235d4650851517d205cc50c908f0343177451f418182ba05b41a2800326be32840b6834526be51ec1028be902e614846b54173804a35da0b6d01b12e9056e0129124809f187c1cf804e829300949c38372823f45141d8400f804a003a071c0e303c502b647c88f1245257547e6406d85922592024c06d02920122036c04900a202ec024806d00e2070401183f10576226426080ad221e18a4083813708a22c32056c04900460aec02882050bba02b2024c0490382008c06f811f02124c8c0828ebf0ca9047e01181c100920444033815b107e0a8c84d811e82b7524c9f0962c823f019c41f81c10046037c012881f053a041408f81370bf60fc43ba84728093008c06f815b009205b400082bb18bd05b6012806707ba0ce41db85cd006a4d4a024c15b01be019c41f8023004a012400083390b9a4d4c01a8b0d076245fc84d80ba8093037c088804908d212dc24b815b0046244c70881c127c20424033883f05760fc45868419083a42ac283909b1eb6073c46e883482b7008c08889131c2218a2024c0230382037c1e786271aba01242c19308829f290c4d14149a036009a088c1112b5a009a088c0252995037e06f814907f2019c06d8051107e0ff4093803f0221037e06f83f907fa1c3c08d835d004a4c8c56985fc829300d41b285272481050638090871d3e02744ad4111951a320c1cb410d813251b2080c0250bf9032e33491f2817f138400040a5a172056a013d64f058e0094b14802712aa01448508f98804f50cc07686ff2c9e0414052962900ce0b1c04e80cb020202fc0dd900b021a016c03680711d023a2c3ec878d069a0bf401388b1116a11b4587410da86603b437f80cb020202741638067014a593c08280bf201600f444b40bf8dfe26a44d6846d037a137c3ec8e8b018202fc02d803d2a1d040604a9628819758a401280cb07ba0ffa065d43301da1bfcb2780a52c52014401282c7019626a44d6846d037a137c89287d3100e3c4c0ef8faf00c2269a065d433013a03b437f964f2c52014401282c71226449440381df02020bf4065805b09ba09a4399822f04e904060dd809d1c821e3c39b80c100b6032a079c0511f3103b6b1480df80a2036e012923e814b58a4b2782c7244e07c43228bdf00a2019c06d80a512b226b40308865244e077c97089a70dda3ebc23487690fb6490a06dc02505e64962052c0a501b60b1c065962881b70b1cb2796290002036c1f886ec81b7489c000807101b607c40f78bdf1d7e009409680df03f60fc468740df88d200040888645034e105430780ed083a2b2c114808704d639d492694f721b1036e91381f103de04443228bdf1d7e008c0e0803d00e21d1c0009073082a183c07693f6817700942fd40a98ace0fc423f40a5ac5201ac05280951ded0296163964f2516061cb14957b014226140c381cd00d60f7405284970956127c81e88b314f63d1a052c6210e0206ec1a687890fca1e1c789878b100a061c1ee924f02821a5436686cf0b16029436e86451fea4b0c25784690cb215442ef88b3216605b2052c105239a0b0c0ef87e912a90286035885a812b0f74048c02507fd02260128051259101de38583ef1fe9018601283f107fd0136889815a804b037c1ee804d00c2501c1d28017004a0c1406f83dd00c201342e683d9152e0294a0385af0bfe1c241c0903500ce162c1c5931701e601dc5fa4061804a037c1ee83fd004a005c18280df0b5e019c2cd86090b4e002445f808900c20284ad58091040a019c06f85af004a0c1400b88bf0c36182400480892c9652dc37a804d0bba)) (q (ReplayFast.packedGroup 6 0x5c1288055014a3ec490c85d927da013c3228ebf03ee01cca2c8adb033e00041d5813f018a5b54b3c81cb05dd0156064802b0116005c9078055041a514c05640558192022c012802b241e124c0cf80010756005c039811d00b223f2015c0c90116009447f9355002e00ac04283dd07f60eac06a80dd049e015436f85e31e8a11a40398adb1f9e573206ec023219d0356042801700560eac0f040858192022c012801704a200041ea813b010a0352015c097004a042c12880c90116005c01583d5027602162dc8529099500ae012825101ba0ee4064808b07560e7c0a98dc317ea36746c98d8500f6144c01583610f2a1c643cf91b5165e0e1c5d68d330ad62c84123924b0bc6021480f4153811610a2085c0c9110e032401280d51276022c2c5893d09a224e412881bd095203747da85c31211022e06480250b3e022c2b28193067a4b042a18251014a059a045c017021608940ac80050b3e16c4064802504a2054c06e808b105a20ac0b3c24f24962f5c489408b802e042c1128167004a09440a980dd000a167c2d880c90d421ab44448f572aaa142c04b817b02fe0e7c15e818d033a022c03892a2831b3c1411b81a9294905fe0a9802504a2005c085822502b2032400083d5099603520bdc3cb07a20eba04bc00f012d054e0128251002e042c1128159000a167c2d88003019242742a68a871c46142c0a986f102f61aeca2c88be82f7167c2d88017021608940ac854d24a605ec1d48017000a344a0bdc02501b1059e00b822d0215054e00b82250a9a142c02b909d004a1b7c41681531d7e0a5c792832882b316c40648025002e1acc45282810c1a09442ec817f124e0632085c0250ace0324001810b048a2fda085c0251306155c01285670192000c00b819f038e2f9c2108bf70cae4804631404f8e3a013a064c10b002e1724064410b804a08c400083a90756005c064918b021603a47478d1282170ea423340fb81f64cb2064c025019203661188000819300942db871504a203641d583a90192029406e85d928b2413468940c9804a16d42d1825101b2005c06486e90baa33b408595ab24a64c12085c017021600942da80c924be1b9c2db87151111032601283ab0b6e1c542da85a302160364234801701920784b2792328293005c112814915d1042e08583dd2c5200942b380d908d2005c407410b804a159c00b8001033e2a0471b898281f703a40ba40d98216009406c85670b6e02b601280fb0926067c004801700020eac0db80ac81f7009438e8251009f037402740d98b6a005c07d8225067a1414b5a816700124b0408585b7004a1c5400b81fd0dee03644bc40fb840a042c01280170b6e002438a815901f603740bd86e724be22220bdc5a3004a16dc0048715021605641268017049e3e147bd86f725e105662d19395213a015c2a68e3302a62d5c9e641538bb24a32085c5b5002e168cad585b702161c8c45f4149802e0894229909c821700942b2841b0acd03ee012825081bb17640598148816300946ef406f82f6312202ac50b0ba20e32009c30f00dd004602881270252048cb348543002237cc2e6847f016202cc02a832f0e3a3f9c84d80dd0c8a3afc151920505ca3b843f5810a8023008c40b8051024e45a409496690a8600fc09180fb03fe3f9c0a9801102b2069c1d891ed1f65004601f805122d2049c09496690046048c07d8fe702a6004c00883b124da0eda0a9c1291bae078c73a80e92c5a38ba07dc54300a2205c07d8ac502ea07fc059815303c6065a12bc5bd1da1028e2ee803d013a0982040ccdf0102028c8858c9b1d85028e66f8ca30146349a040c0811b11019667d806480d707743a5879f00d61a142518d3922ea368a035c1dd0e9e1fc48c08b291a550136035804c80cf01ac033414980d6052212ac06b2691029603580a4849f01ac1b9415580d605520ebc06b03ad091603585e8848701ac122424180d6313a113c06b188508560358624842301ac19d41fb80d6592a0f8c06b1989078e0358bc8839f01ac88b41c780d658f20e2c06b297106ae0358ad0834b01ac9a941a180d621520cac06b10c906460358872831301ac436418180d6214a0b9c06b10d505be035885c82db01ac4144141a9ee0a2c35f40a384a6028c7bc41359aa6328c1098ba28227379c2ef8de881e7456c15d40ef876a15fc1f783988183046c4ef901f07923e342088ac7092902760308982812b177c4c14091817623ea007c06b001d022627d8a4880eb0f7401e405980d620e444288f90322232a01ec10912ea00041fc898100ea101c2348335092e00f4030802500b2000c04485cf14522a0c01486e12b050226234870900023b843788673093a3ad41f8816e80b31c1c03a8407007a1a0c26b806b0c8a016443b4075868a009a01ec075020a02441638049007901d626b834500c258a4214833480cf02544394059812a01641ee806700c20d14b1493092be9019e1fc805981761e040dd8061068a58a41a7878b100a02740448061068a58a43c0855100021c240128067297201644dc846f290e12649bb89b70c3631da02cc78100ce00040dd8061068a58a41a787870f16201404e94b9020e426c7898709004a0f847b886e90b9e172c7ba80750776035c7f98faf18ee26540ef8059031204a4161409d8aa200047fb913723bd026e984841e812b) (q (ReplayFast.packedGroup 6 0x11a4b1a402b80c2238c249802b013601840848eb7011600940199323020a201c7b98ad30dba08aa019d14300c2426c75b805b011600946ae8047007e049c1d883b722fe2c32015c06100b6022c06b802b06be124c84d8047015a036c2e681a500664f7a06dc025076e0ec4030909b08d23adc8e582e722fe502206bc1091501030603088ca8137019c045c063002601840128261010a030401e83dd0212022c06b832901361e040c595f108f1035e084808b06650306084808500c2426c1308063004a00f41ee80c1063a41ec04d92890032088a04dc0250e1202141f38c7700c20984009808b058e018c17e8645013503060308261007a0f74060802500c2098401e83dd01ae0ec404280db071e42e428292d70315035e030826100c60414042808b004a035c05a911081b70004009833880eb01d405d40678222244a031c0250fd6018a027c049009d004e38780c50e1e0fe47fa8497151a018406d909b07fa11c420b8a0501f63fdc4ee8001021240dc076806701be004c3108bc501723072033c9b10e02019a009c013135610144d4401381be060c07989bf1166004c4e540f381fe101416c866d138a11f461e40df832a05b40c881890ed605ca03cc02500f1028e54095cc813b07340994093838a0b340fd40498146012203cd2db2bd1013e028811c8017096c0b08a6d00162082023cb9f008e037c2b34047973e159c2f685f507e2472c0238505007e149437b8d5c808f00ac1af8b9f1aca4f7c21d81271ab900d603c874b0ea61d743cf872f1c7646cc04985c707ae1fa2015cd5300372e7c08d801b008e0004015914325d638a404e402b8056013c3b68d5d006a12cc984810708ca1ba40d294ac809f013c975811e809f35748a18c87009e14ec6f240cd840a450c28f4047808e0004066914301e60e846fc8445024e3122079d14325d6177c2fd8982819b45148a18dff1bde177c8a28035228602744c18c1301be083c0eb4047a28a359407980011ef6140c7879143008e033405d8230819b3fd40b586db2ab5011e97591431e1e04ac0938c49019a011c10294cd0e9e1fc431094cb09f103362ef81130a76300a023cf7b0a063adc6cb812d008e0332095d14325d60fd45ed8cbd197646c404e8c13192103ce0938c49000203cc2198cc081e710cc6f1853b17fd00ae8a180ba80372e7c15d8127173e046c8a180f31aba0e9c1cd801b190e013c0cd802a8037450c00d849282372e7c9758d628233177c048c22d15b60242085c07700a903b608480ec81f704c406f40f988e2408a067c55700d301a491786d3019d039609181ce81c307040c3926a81970c2406540dd823608a2057c6db015d03660128f6e80ef12ec03b4015802a07ca06ac025164103260128f98818b009475940c1804a535205ec025159102be373842680370ea400d40ad847e02ea052c21717a5022e1f381870012000c0458221043a34145d98dcd1a1232d428d8e731bd9022e2b3805180a213040458629096e028c17e849700460424163818700c2341449284690522029418d814f12e9029617e82c7001243ec0f340a38bba02740e08051011605c40d5916b023204c413084c1096e028c32284651d6a283c9668f2a814718a40fa405180a2022e057808480a301440c380090115014602880a3021208dc130802303822c9c05e8051030e002484d8dd90c72149c10440a3804607040a6817c811701cc2fd4085817601ce1ee80a280e3008c09c405980aa01641f7800880b3000400b807300aa00942c580a1130a08c44ba81bb14f625fc24f903321924d7a02ac02504aa015202bcc5f1ea2376a02ac00100e2016485b8009000a01541d484e101f6016202ac057030e01c417e802500a901c602c8005004a005c0428001011623fc1d580090c6e13acb3f802500e1022e0048001010a0164045860d0a5218aa045c1870e16001427080170c6e12c47bf86bd02560ea496686110cea47dc09e408580b2021400083ab073e0ea42da85b70e463da4639408580b2005c1ca817480e70d74004405980020024012801700b2015c03980851ede56f44894085917a0162039c0590a52009400b88bd26da167c0424059800a002427484eb002e01642da85a31e0a01cc042d5ab2c9d01ce00b8059000a002427484eb1e0a16dc1268097004a005c4c182411a0a155c90f40598012005c1ae8025001201640c38071a9ee015202cc025000a002427483ab030e04ac02ac21512250016004805500e201640128017047615948a19355000a486a02ac05700e2148c02a8025002e093411d85670326087c8a18205057e593ca18407183ee016631486b106ee002202ac05500b20a842838e6f002e099a02cc0e101ca005c50a800880af005c1ae40558012015c54a9235002e0164273805501f101669cc8057a46a005c27680f9030e01560828301026d013e6008c27184100ae6fa92871ca6194c72640098192009404593550aca00ac00480c9004a022c9aa929307920362004c02b0192022c0128017009e08949ca805500121c5402c80570a5207da02cc017044a009440185e32472052202ac02500aa036202bc0250b72498cad940558192022c04b802526aa00ac9038017009e0894a2c8057213a4e541d5839f00aa049c9a6874700e2030498b4055802e08b4027c02b0192022c01288ff26aa) (ReplayFast.packedGroup 6 0x252007c8bf005e049c019806f002200640198041005e0334975800b00b6006c01080dd11f6003c32892ef000243ec015402180220064020802f25d62e1c066805b205a00cc0058e7504d624ecafd800f044a2b2c00081df010e0e9c0f08887005a01ac5fa8d331b3a057c01a4019802201040168033005e03349758b870016016c00d80d300323adc07a82251ef6140401d802104d624ec0078001074e0e6c0358144804300bc0208eb7044a03349758b871ef6140401e84ff0032034c02d801b205a1d2c0688033004209f4967824b25ae0a9c32882d9051a353a010c02f0082049c9758033025a002c02d801b154219440f292ef074200846d1403d8032091c124827d02a100ee975800b049a097c12e8253008a2f9412391f104fa407a019c02f25d6411c020802f019a372c0938c59299a1d3c3f892eb170e002c2228dc30c420e84019402f808222fc017803b012e002a01dcbf71b9600ec000858b0a76001c01e8d9f0742370a01dc58b074e001c01d8dc2805f004402088bf15b608b447d800f00020e9c0178097000e194403784451abd00be0208adb074e2fec6e38097073600bc005400f801e177c00540419962327c3288cb4807b372c01dc44518b100ce2ca85711b3d00be6f88da2805700b46e580b707360e9c6d18dc71be2058c06340278022159a012c01104a1004e01180e4800f00940098006804b002c0128027176600ac6c5932f042604a46b2402b976645a46e5948f097e00041cd83a71b4637c46e340278252456c008803f15b608b447d800b004e00041718102804f002c01f8adb004e4cbc5d14027801600fc56d8013199a4cbc0058a190e9e1fc43a987250e961e7c28d80271afa15c42908df10b0216540ae8d8508ea1a0c88e4027807e361c6a987571dc635ec91b83c1165a33e47388041014e0aa46a2402580263334005851b16d22fec01f87bf03b21d4c3cd915b1e3a2faa009c00b04be004c3df802521f6456c41b40258026002c12f861b02521082009c03f22d2004c87d4007804e0094000800b0a2e33340ee874d0e361d3c3f8801322d20e8400385df28c227c4b468088800f004c01280010016145c66681dd0ea61cbc3929169175e2fdc4758ed9000e04a456d805e804f0094000801322d2002c1d980270bbe2fdc0108d9e804f04a4048402580163334009916901e20e6c1d380250d0a46046cf86510252355a012c517199a07743a787f10e961e7c5d6968d1b8636745fa85210e5a53142b88581236601ec11a81b51fca050c0b4873f0f661f0c0068a3a802700941ee800b0026009c6c2868515462fac9378ecf1fca1d3c2b7856d0fe251840fc81291aa5009e009800b17d600846be839d004b002c0098ba317d63b3c3a9872f0e4a49bc00080b91db2001c09481352d81004e005801304be2e4a010c1af0a7602fa009c00b16d2250c5c9821302524402005c0131762002c0938013176236fc0138d89228637240128dbf004e00846c4402780262ec4005842301c636da009c0271ac6004c02d8e550016113c8ad8cb312863622013c0131b92009c6df8025004232cc6c4801300b639544a140278252002a010d15b0015004e0058013049a2fe401182448027004c6c48b931965004e8b4800b8016004c6e483e70ebd004e00985511caa32cc00595b70026362462d93b70f3a1d545d880211ddd002e0158dcd002632cc0138e5518b62ec40108dc91dde1d4c397873d0346070c6a68bf9169e002c0b18d770eb63712015c0131966009c62d8bb11b9202946ca843f1b7e10cc6db94590055009e008802707ce2e1c2938013176200bc6e283a72a0a341c810911a805f316c1f384451b99009e0138dbf00262ec46b18cb3042600bc11688e2805f004c5d88c5b007e373488f84330076010c6db914b1b2900ae6598bb11a0e1e9c0d183e7170d009e03f8013804e00ac0098dbe8057009c6c4843d18b5009e8a18dc9004e358c8a286511b99009e8a18dc9026236fc8a280258c9e3732009c0130f3a1d5462d8d89004a00fc2238dcc804b32cc62d8dc9262204c46b140139b12316c01784471b9a00fc6e495b706c10046008802b004a0f9c028810900c2098415980630026173c01e8ee102ae08da009c02b004a0184009920f015208640398010804b0214008c109004e00ac0098061004a011c01980b1018a013c033821b00920004008809327bd01260138047018a11a41ee804880cf0184019802b008e01d4058404f807e01d2024c04900260aaa024c06305fa004c03080a28067011c0318033009200ac03080c91eee00f40d68066808f018c0198049004a1c2419995e900c600cc0238049809e05e407040478e12018c030802b0dba00cc01280b520c22232019c02b00c6018401280491d6e012c08480330e120ccc196803d04163994af2403d804a081a019c0630056018475b85790296040406483dd007a516a013c1090056018c0098061004e0834024857902220ccc194962d0e1219d47708d5d1eba191449a402780560184012802700923adc025810d00f207fc10585072bc9009e0388139006601e40388139006600ac030810f004e004c9848b8e806700ac03085430132205c0ff40278056011c01980271ab9011e08880c08067018400988f5021e026405d815b01ee0fc459680328057022c01596688067)))) (q (q (ReplayFast.packedGroup 6 0x16f4310861d0c463b4200cc017002a260423781b9009e002c253895f0fb21f9c3eb88050032007401081a1059e14c48074021802a25a4027898108de06e40058069003200741678034803b2614027898108de06e40058019002a129c4af87d50fca1f5c40281d105fa12f44b44019930211bc00c89748037013c00580051302134406788c4803359444c04015802e006400d801d058e448418a80151309007600d89810372482c4c2401b802e43a400cc98108de25d41649650802f00144894015930206e4027800b094e257c3ea87e5019625ba009c2c72741003e0e590431f6202cc00a9121279208e47b38c7d103e46dc100909b001e31e2005c0a100761bf41ee8007002e49a44c2897d14f618cc4bf801312ea13dc2158469112e34147dc818f0f8e1a34402800a802f49a41ee8a7b12fe004c9eb89748027001c4c28345030e55ec44b84a31a0a08ca005c5df0cb1001e25d800b000e444c00e85b70c0a09a468f83b48017444c02a800722261c2c36086bf150641ac83393710cde3af4296800b07de54ec74d80ab1861002e003870b0d7e419c45486c10cde41ac9b88ebd0a5a004c10281870d0600147978141194234946b3800b00620662009c00722261c2c0c3837709d600141ad962d02161b0435f81410cde354483681651a15001e00385b7000e005c1ae80050b160bf403b8040800f1c2c8118013000e1c2c01580f9025201dc00e801b040a0b4c66d8019000a1a0c4e680210101006e8898007002601dc09484eb2226007438580f90b1a391c0d8837b01d60de2009c9330e16408c00380130d7211ec03b801d076a266c24580831829004e3859023000e03e40e68165007e186c2348131058e0bf42498013039227343188c9d00921bf432e880d0f2240040244013807e00a409886e912cd001e38580072046004c01f822506c5004e88983ef003a1c2c81180f90d7211ec1da899b0916020c6eb8018800f444c0c38037000e11ec00e83ef00be055c01681ed0e16073481192e7008e004c6394007803a00dc01780270e161a747ab8007009607ac0e681da800f1c2c01b801b0d3a3d5c101802f004e00e40e680f9000e0a0c55280c28073006c38581d32c9d00de00d870b030e00dc34e8f571e9a3d742c98817013900de38581d300361c2c35c866f003a03e499180568037041400d402d8e1614bca73401b80360b04014870b0d7202bc38586b90cde19c40e68133005a00dc185801d0a5d00de23d91130e16289460980ee80373474321801b12663f1c01a96291ac1006e0f4801b1a3a14b4002888b1225009e385863b2045006e68e863f0c55006635c8e4718e500469668822800f1aa44e64005800a001c1268037001639d4898801921f6018c2228949074e006c14383d50022018200dc027001d00663148037000a00fc82380072262002c00c82fd00061ad44a4844324de14b48a2801d00720f742398107007a04bc0c2801a807b45142968469282205dc01e95cc807300040138118806f006412680d9002e00241ae8187049a006404b80072a3e4cb2013c1310099001e003801980321faa003c0070033002402a8050800f00140918117049a39d400380270a0a0064acc4007800a049c0038bd90016008c126910300fa010a00cd1f100d6375a002c00500b2002c03080058032001401b806524de43ec87f864f208e10fc898828700725024330930880cb001401b801921f610ec87f403780121adc1bb4005800a1faa00cc24d00321fac3d680090a52198406a401980ca001401b801900ce18a2035c27d05bd019e89886b50872252201bc24d00ca019c011806b06661ad41bb806f0a5a00dc2058e2d261101be12680051cea019c035802305d20ccc35a806f076a0edca5f83c5005e2afc60b406f81c6455460b406ba82218a2033c065000a532c005813900ce195c8814067a262450c21e926e80cb526c87f80bd2845018e898844724dd01864c2858f009d017e385847680ab0fbc02a402590a2009202dc55103be0892028c00922260162026c0170016000402785df02062fdc05c80a080672384019853911050046008804c809f00444c14049802223ea023c01102a901160088226808700441084041802207c201ec01119c500ee0088230806b004486d40338022067a017c011196d00b6008898a805700449a340218022471a00cd15b024a00ac1f383db003200b45ec87bf004100b61f3801719b6008c0928129005a002c40b933b0f2a1e7450387190eaa00cc0178b8508462a245d48205092658c48c9402f959e329401783d306dd00ce658910b040a124cb189193084636d200cc3e7002e336c092802b001600cc000801917ee2ebc24d8d8680670f9c0948023024a0454090802b002e075407492a7213a4e5491b83c90fda0ed40198481228100ce011802b002e002c094812507b6205c31493710eb61a0c3538f97073a281c0198205131100ce0198cab0846328a019c4f3221615c46be402f9e36287c655402d9b0e328c5d18f1b1af500ae011801700560494b06402b802e1fac73a83e7208e093402d811500561b7437286e9024231b43ad915d07b649bc71e879d0e4e421412391f1076a0edc0d983c504fa52fc249806508b6226a015c1150242006a010d10b17d5006e00b824d1cea1fac8ae8ec50392240c19940198022) (q (ReplayFast.packedGroup 4 0x1f643f384310fa63c4c000800900a605b44418f2d045e009413482c705fa0c8c5a488a0800326040dc804f0016129c4af87df0f2200844ba90e505fa11bc68a8539003a003c00b8019058e00543ec87e70fa63c4c0ae8009000209a411780270022170ca0b805b04ed004613482c7129e254411e801107ce089497381ef250641d47a740119c261b045709011096a0e9c1008010804f013c4c08191004a1a2a010c01d001e005c00c82c7130211bc0dc804f0016129c4af87d50fca1f4c789815d17320084012802712ad00962e187b7164a425c3f4401d801e005c00c82c7002a26040dc804f0016129c4af87d50fca00944ba8b990039009600a804f002e003c00c80250342260423780091522345403682fd281500864c0846f17320084121402781962544010c31521e90076854904312d6032c4b2400f802e00641638015130206e4027800b094e257c3ec87e7003a403ca43855708623edc4ba818102de003c0d0401d9302013c00584a7004e11bc00e80210aaa188c4ae40278aa616fc8f2401d930206e4027800b094e257c00b801d0faa1f940ae8005019600cc46f8315208603f446b40219302013c005801908de0014010803512b90086253861d0ca21ff412b91e4803b260423787d90fce013c00580050aae0f9461d895d0b7e) (ReplayFast.packedGroup 3 0x243c3349470801f001400484d10002221c008804f1302003c17e901312ea0c9418b891d26e64304487400f801e43d44ba400f9302004402780050012134479187df0f22003c4828001110e0d1497982c729c2008c0e08343020a2f7c2398c708013260400a89750022013c00580091f9a0bf41384015801e0004027898100a605b444781bd2086224c87488a10c4219a479882fd22420b1c1688890801f003c008c005122626042528001130a438c44b400f809e00040058981001e25d40df83351f9a02844af87d31e261f6c2e18fb523c61c0c53487b71e5a007c12c82dd0c960172007c017009e002c4c0846f245a))) (q (ReplayFast.packedGroup 2 0x1e7c00684a30b010026000800713090016027800b05620002001c001000e1c0405081bb009e002c68281468003013c0028981002200242688f230fbe1e44007800101ce25d2000c0050012003c462898109a206f4027800108de155c4ae801b00264dca000c005001226042688001110e0bf40018317123a) (q (ReplayFast.packedGroup 1 0xe050804f0016000c0dd83450002001c002800912f6170404f8187112e55ec76d8fc5177201143c7808f011a1cdc3c287b504da3fac1df8ee30e42) (ReplayFast.packedGroup 0 0x800312ea0d7400386291a0a403421780351b95)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34621 : (runProg 6 (evenMask 217) (s34621,get4 s34621 0) p34621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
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
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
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
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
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
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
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
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h26 h36 h70 h76 h82 h88 h90 h100 h102 h106 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4381 u26 26) u36 36) u90 90) u100 100)
  have u81 := (R (R (R (R Z4382 u26 26) u36 36) u90 90) u100 100)
  have u33 := (R (R (R (R Z4383 u26 26) u36 36) u90 90) u100 100)
  have u97 := (R (R (R (R Z4384 u26 26) u36 36) u90 90) u100 100)
  have u42 := (R (R (R (R (R Z5544 u26 26) u36 36) u90 90) u100 100) u106 106)
  have u60 := (R (R (R (R (R Z5549 u26 26) u36 36) u90 90) u100 100) u124 124)
  have good : Claims4 f s34621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u81 81),Z5999,(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R Z2081 u100 100),(R Z6977 u70 70),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R Z2911 u88 88),Z7687,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u65 Z232 65),Z5057,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1171,(R Z6227 u82 82),Z1171,Z1171⟩,⟨Z2328,Z7160,Z2328,Z2328⟩,Z3175⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z5289,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1503,Z6564,Z1503,Z1503⟩,⟨(R u113 Z2526 113),(R (R Z7315 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,(R u63 (R u60 Z3271 60) 63)⟩,⟨⟨(R Z721 u70 70),(R (R (R (R Z5547 u26 26) u36 36) u90 90) u100 100),(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1871,Z6747,Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R (R Z7525 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3598⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1016,(R Z6071 u70 70),Z1016,Z1016⟩,⟨(R u42 Z2137 42),(R Z7028 u70 70),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u60 (R u42 Z2977 42) 60),Z7753,(R u60 (R u42 Z2977 42) 60),(R u60 (R u42 Z2977 42) 60)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5114 u26 26) u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z6360 u24 24) u88 88),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u42 Z2355 42),(R (R (R Z7204 u24 24) u82 82) u88 88),(R u42 Z2355 42),(R u42 Z2355 42)⟩,Z3212⟩,⟨⟨(R u76 Z603 76),(R (R Z5342 u36 36) u100 100),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1540,Z6616,Z1540,Z1540⟩,⟨(R u49 Z2551 49),Z7397,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3351⟩,⟨⟨(R u79 Z744 79),Z5681,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1955 102),(R (R Z6795 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2788,(R (R Z7544 u24 24) u88 88),Z2788,Z2788⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4783,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1063,Z6131,Z1063,Z1063⟩,⟨(R u42 Z2153 42),Z7065,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3061 127),Z7816,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z378 u24 24),Z5187,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1390,(R (R Z6379 u24 24) u88 88),Z1390,Z1390⟩,⟨(R u102 Z2394 102),(R Z7232 u82 82),(R u102 Z2394 102),(R u102 Z2394 102)⟩,Z3228⟩,⟨⟨(R u15 Z621 15),Z5394,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6660,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2623 113),Z7443,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3452⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5775 u36 36) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z2004,Z6859,Z2004,Z2004⟩,⟨(R u63 Z2814 63),(R (R Z7560 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4828 u36 36) u100 100),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1096,(R (R (R Z6179 u24 24) u82 82) u88 88),Z1096,Z1096⟩,⟨Z2237,Z7111,Z2237,Z2237⟩,(R u60 Z3096 60)⟩,⟨⟨(R u65 Z440 65),(R (R Z5224 u26 26) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1471,Z6472,Z1471,Z1471⟩,⟨Z2491,(R Z7279 u82 82),Z2491,Z2491⟩,(R u127 Z3251 127)⟩,⟨⟨Z688,(R (R Z5469 u36 36) u100 100),Z688,Z688⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),Z6706,(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,⟨(R Z2695 u124 124),(R (R Z7509 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3524⟩,⟨⟨Z922,Z5870,Z922,Z922⟩,⟨Z2039,(R (R Z6914 u70 70) u82 82),Z2039,Z2039⟩,⟨(R Z2882 u24 24),Z7651,(R Z2882 u24 24),(R Z2882 u24 24)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z973,Z6012,Z973,Z973⟩,⟨(R u42 Z2090 42),(R Z6985 u70 70),(R u42 Z2090 42),(R u42 Z2090 42)⟩,⟨(R u113 Z2943 113),Z7696,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),Z5083,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1179 u88 88),Z6288,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2340,Z7167,Z2340,Z2340⟩,Z3196⟩,⟨⟨(R u79 Z550 79),(R (R Z5317 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1510,Z6587,Z1510,Z1510⟩,⟨(R u113 Z2534 113),(R (R Z7319 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u15 Z727 15),(R (R Z5573 u26 26) u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z6754 u82 82),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2750,(R (R Z7529 u24 24) u88 88),Z2750,Z2750⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4758 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1020 u82 82),(R Z6084 u70 70),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u42 Z2141 42),(R Z7037 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u124 124),Z7758,(R (R (R Z3014 u90 90) u106 106) u124 124),(R (R (R Z3014 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z335 79),Z5137,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1343,(R (R Z6364 u24 24) u88 88),Z1343,Z1343⟩,⟨Z2364,(R (R (R Z7208 u24 24) u82 82) u88 88),Z2364,Z2364⟩,Z3216⟩,⟨⟨(R u76 Z607 76),Z5362,(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R Z1547 u90 90),Z6630,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u113 Z2572 113),(R (R Z7402 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3365⟩,⟨⟨(R u79 Z749 79),(R (R Z5711 u36 36) u100 100),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1962 102),(R (R Z6800 u24 24) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨Z2792,(R (R Z7548 u24 24) u88 88),Z2792,Z2792⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4789 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1074 u81 81),Z6142,(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2189,(R (R Z7083 u24 24) u88 88),Z2189,Z2189⟩,⟨(R u60 Z3075 60),Z7839,(R u60 Z3075 60),(R u60 Z3075 60)⟩⟩,⟨⟨(R Z401 u70 70),Z5197,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R u60 Z1401 60),(R (R Z6384 u24 24) u88 88),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7236 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z645 79),Z5411,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1628 u24 24),Z6672,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2634 113),(R (R Z7496 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3465⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5780 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2010,Z6878,Z2010,Z2010⟩,⟨(R u127 Z2834 127),(R (R Z7564 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4860 u36 36) u100 100),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1124 u82 82) u88 88),(R Z6196 u82 82),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2242,Z7117,Z2242,Z2242⟩,(R u63 Z3128 63)⟩,⟨⟨(R u65 Z449 65),(R (R Z5232 u26 26) u90 90),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1481,Z6490,Z1481,Z1481⟩,⟨Z2497,(R Z7286 u82 82),Z2497,Z2497⟩,(R u127 Z3257 127)⟩,⟨⟨Z694,(R (R (R (R Z5511 u26 26) u36 36) u90 90) u100 100),Z694,Z694⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R (R Z6717 u24 24) u70 70) u88 88),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨(R (R Z2699 u100 100) u124 124),(R (R Z7513 u24 24) u88 88),(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩,Z3542⟩,⟨⟨Z948,(R Z5955 u70 70),Z948,Z948⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R (R Z6948 u24 24) u70 70) u88 88),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨Z2886,Z7665,Z2886,Z2886⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z980,Z6023,Z980,Z980⟩,⟨Z2122,(R Z6991 u70 70),Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z7723,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z261,(R (R Z5102 u26 26) u90 90),Z261,Z261⟩,⟨(R (R Z1259 u17 17) u26 26),Z6314,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2344,(R Z7176 u82 82),Z2344,Z2344⟩,Z3200⟩,⟨⟨(R u79 Z557 79),(R (R Z5329 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1520,Z6596,Z1520,Z1520⟩,⟨(R u49 Z2543 49),Z7342,(R u49 Z2543 49),(R u49 Z2543 49)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u15 Z732 15),(R (R Z5598 u36 36) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u102 Z1905 102),(R Z6760 u82 82),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2776 u38 38),(R (R Z7534 u24 24) u88 88),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4768,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R Z6100 u70 70),Z1025,Z1025⟩,⟨(R u42 Z2145 42),(R Z7047 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3018,Z7763,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5151 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1375,(R (R Z6370 u24 24) u88 88),Z1375,Z1375⟩,⟨Z2377,(R (R (R Z7212 u24 24) u82 82) u88 88),Z2377,Z2377⟩,Z3220⟩,⟨⟨(R u76 Z611 76),Z5372,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R Z1551 u90 90),Z6639,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨Z2594,(R (R Z7406 u24 24) u88 88),Z2594,Z2594⟩,Z3380⟩,⟨⟨(R u79 Z754 79),(R (R Z5716 u36 36) u100 100),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 (R Z1973 u70 70) 102),(R (R Z6804 u24 24) u88 88),(R u102 (R Z1973 u70 70) 102),(R u102 (R Z1973 u70 70) 102)⟩,⟨(R u102 Z2796 102),(R (R Z7552 u24 24) u88 88),(R u102 Z2796 102),(R u102 Z2796 102)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4798,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1082,Z6151,Z1082,Z1082⟩,⟨Z2217,(R (R Z7088 u24 24) u88 88),Z2217,Z2217⟩,⟨(R u60 Z3086 60),Z7847,(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z5204,(R (R Z405 u70 70) u88 88),(R (R Z405 u70 70) u88 88)⟩,⟨(R u76 Z1426 76),(R (R Z6390 u24 24) u88 88),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7245 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z656 79),(R (R Z5419 u26 26) u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1645,Z6679,Z1645,Z1645⟩,⟨Z2647,(R (R Z7501 u24 24) u88 88),Z2647,Z2647⟩,Z3493⟩,⟨⟨(R u79 Z793 79),Z5823,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2019,(R Z6894 u70 70),Z2019,Z2019⟩,⟨(R u127 Z2846 127),Z7638,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3756⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z4865 u36 36) u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R (R Z1128 u70 70) u82 82) u88 88),(R Z6211 u82 82),(R (R (R Z1128 u70 70) u82 82) u88 88),(R (R (R Z1128 u70 70) u82 82) u88 88)⟩,⟨(R u76 Z2275 76),Z7127,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 Z3152 127)⟩,⟨⟨Z459,(R (R Z5258 u36 36) u100 100),Z459,Z459⟩,⟨Z1491,Z6540,Z1491,Z1491⟩,⟨Z2502,(R Z7291 u82 82),Z2502,Z2502⟩,(R u127 Z3263 127)⟩,⟨⟨Z707,(R (R Z5528 u26 26) u90 90),Z707,Z707⟩,⟨Z1808,(R Z6727 u70 70),Z1808,Z1808⟩,⟨(R u49 Z2706 49),(R (R Z7517 u24 24) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3572⟩,⟨⟨Z952,Z5970,Z952,Z952⟩,⟨(R u102 Z2059 102),(R (R (R Z6952 u24 24) u70 70) u88 88),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨Z2897,Z7674,Z2897,Z2897⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3876,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z990,(R Z6042 u70 70),Z990,Z990⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z7022 u70 70),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z2961,Z7728,Z2961,Z2961⟩⟩,⟨⟨(R Z273 u38 38),(R (R Z5109 u26 26) u90 90),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1277,(R (R Z6350 u24 24) u88 88),Z1277,Z1277⟩,⟨(R u42 Z2349 42),(R Z7187 u82 82),(R u42 Z2349 42),(R u42 Z2349 42)⟩,Z3208⟩,⟨⟨(R u76 Z599 76),(R (R Z5336 u26 26) u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1530,Z6607,Z1530,Z1530⟩,⟨(R u49 Z2547 49),Z7361,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3318⟩,⟨⟨(R u15 Z739 15),Z5662,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1923 u97 97),Z6767,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2781,(R (R Z7539 u24 24) u88 88),Z2781,Z2781⟩,Z3635⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R (R Z4774 u36 36) u100 100),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1052,(R (R Z6115 u24 24) u88 88),Z1052,Z1052⟩,⟨(R u42 Z2149 42),(R Z7052 u82 82),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3036 63),Z7768,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z366,(R (R Z5156 u36 36) u100 100),Z366,Z366⟩,⟨Z1383,(R (R Z6374 u24 24) u88 88),Z1383,Z1383⟩,⟨Z2384,(R Z7228 u82 82),Z2384,Z2384⟩,Z3224⟩,⟨⟨(R u76 Z615 76),(R (R Z5378 u36 36) u100 100),(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6652,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2610 49),(R (R Z7410 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3399⟩,⟨⟨(R u15 Z762 15),(R (R Z5764 u36 36) u100 100),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1977,Z6826,Z1977,Z1977⟩,⟨Z2801,(R (R Z7556 u24 24) u88 88),Z2801,Z2801⟩,Z3689⟩⟩,⟨⟨⟨Z139,(R (R Z4815 u26 26) u90 90),Z139,Z139⟩,⟨Z1086,Z6163,Z1086,Z1086⟩,⟨Z2224,(R (R Z7092 u24 24) u88 88),Z2224,Z2224⟩,(R u60 Z3092 60)⟩,⟨⟨(R u1 Z426 1),(R (R Z5212 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1447,(R (R Z6395 u24 24) u88 88),Z1447,Z1447⟩,⟨Z2475,(R Z7254 u82 82),Z2475,Z2475⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5454 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1655,Z6691,Z1655,Z1655⟩,⟨(R Z2670 u36 36),(R (R Z7505 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3500⟩,⟨⟨(R Z887 u17 17),Z5836,(R Z887 u17 17),(R Z887 u17 17)⟩,⟨Z2028,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z2028,Z2028⟩,⟨(R u127 Z2852 127),Z7645,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3761⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4894,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R Z6219 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2318,Z7134,Z2318,Z2318⟩,(R u127 Z3163 127)⟩,⟨⟨(R u76 Z496 76),(R (R Z5273 u36 36) u100 100),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1497,Z6555,Z1497,Z1497⟩,⟨(R u49 Z2510 49),(R (R Z7310 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,(R u63 Z3267 63)⟩,⟨⟨Z716,(R (R Z5541 u26 26) u90 90),Z716,Z716⟩,⟨(R (R Z1813 u97 97) u100 100),Z6738,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,⟨(R u113 Z2731 113),(R (R Z7521 u24 24) u88 88),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3591⟩,⟨⟨Z963,Z5984,Z963,Z963⟩,⟨(R u102 Z2070 102),(R (R (R Z6957 u24 24) u70 70) u88 88),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R Z2907 u88 88),Z7682,(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z969 u81 81),Z6003,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2083,(R Z6979 u70 70),Z2083,Z2083⟩,⟨(R u49 Z2921 49),Z7691,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z5059 u26 26) u90 90),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1174,(R Z6232 u82 82),Z1174,Z1174⟩,⟨Z2330,Z7162,Z2330,Z2330⟩,Z3177⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z5307,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1504,Z6571,Z1504,Z1504⟩,⟨(R u113 Z2527 113),(R (R Z7316 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,(R u63 Z3272 63)⟩,⟨⟨(R Z722 u70 70),(R (R (R (R Z5548 u26 26) u36 36) u90 90) u100 100),(R Z722 u70 70),(R Z722 u70 70)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6748 u82 82),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R u113 Z2743 113),(R (R Z7526 u24 24) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z6079 u70 70),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u42 Z2138 42),(R Z7030 u70 70),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u60 (R u42 Z2979 42) 60),Z7754,(R u60 (R u42 Z2979 42) 60),(R u60 (R u42 Z2979 42) 60)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5117 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z6361 u24 24) u88 88),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2358,(R (R (R Z7205 u24 24) u82 82) u88 88),Z2358,Z2358⟩,Z3213⟩,⟨⟨(R u76 Z604 76),Z5348,(R u76 Z604 76),(R u76 Z604 76)⟩,⟨Z1541,Z6619,Z1541,Z1541⟩,⟨(R u113 Z2568 113),(R (R Z7399 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3352⟩,⟨⟨(R u79 Z745 79),Z5698,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1956 102),(R (R Z6796 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2789 102),(R (R Z7545 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4785 u26 26) u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1070 u81 81),Z6132,(R Z1070 u81 81),(R Z1070 u81 81)⟩,⟨(R u42 Z2154 42),Z7066,(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3062 127),Z7833,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z386,Z5193,Z386,Z386⟩,⟨Z1392,(R (R Z6380 u24 24) u88 88),Z1392,Z1392⟩,⟨(R Z2397 u106 106),(R Z7233 u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3229⟩,⟨⟨(R u15 Z622 15),Z5405,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6663,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2624 113),(R (R Z7489 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3456⟩,⟨⟨(R u79 Z786 79),(R (R Z5776 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2006,Z6870,Z2006,Z2006⟩,⟨(R u63 Z2815 63),(R (R Z7561 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3733⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4839 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1100 u24 24),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2238,Z7112,Z2238,Z2238⟩,(R u60 Z3097 60)⟩,⟨⟨(R u65 Z441 65),(R (R (R (R Z5225 u26 26) u36 36) u90 90) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1478,Z6474,Z1478,Z1478⟩,⟨Z2492,(R Z7282 u82 82),Z2492,Z2492⟩,(R u127 Z3252 127)⟩,⟨⟨Z689,(R (R Z5472 u36 36) u100 100),Z689,Z689⟩,⟨(R u102 Z1757 102),Z6712,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2696 u100 100),(R (R Z7510 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3528⟩,⟨⟨(R Z938 u17 17),Z5943,(R Z938 u17 17),(R Z938 u17 17)⟩,⟨Z2040,(R (R (R Z6918 u24 24) u70 70) u88 88),Z2040,Z2040⟩,⟨(R Z2883 u24 24),Z7661,(R Z2883 u24 24),(R Z2883 u24 24)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z974,Z6015,Z974,Z974⟩,⟨Z2095,(R Z6987 u70 70),Z2095,Z2095⟩,⟨(R u113 Z2946 113),Z7714,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z244 u70 70),Z5084,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨(R Z1180 u88 88),Z6292,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2341,Z7169,Z2341,Z2341⟩,Z3197⟩,⟨⟨(R u79 Z551 79),Z5323,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1514,Z6588,Z1514,Z1514⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z7332,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u15 Z728 15),(R (R Z5577 u26 26) u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u102 Z1899 102),(R Z6755 u82 82),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2753,(R (R Z7530 u24 24) u88 88),Z2753,Z2753⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4760,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1021 u88 88),(R Z6087 u70 70),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u42 Z2142 42),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R (R (R Z3015 u90 90) u106 106) u124 124),Z7759,(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R (R Z3015 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5138 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1366,(R (R Z6366 u24 24) u88 88),Z1366,Z1366⟩,⟨(R u42 Z2367 42),(R (R (R Z7209 u24 24) u82 82) u88 88),(R u42 Z2367 42),(R u42 Z2367 42)⟩,Z3217⟩,⟨⟨(R u76 Z608 76),(R (R Z5363 u36 36) u100 100),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨(R Z1548 u90 90),Z6631,(R Z1548 u90 90),(R Z1548 u90 90)⟩,⟨(R u113 Z2573 113),(R (R Z7403 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3372⟩,⟨⟨(R u79 Z750 79),(R (R Z5712 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1964 102),(R (R Z6801 u24 24) u88 88),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u102 Z2793 102),(R (R Z7549 u24 24) u88 88),(R u102 Z2793 102),(R u102 Z2793 102)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4791,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1075 u81 81),Z6143,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2191,(R (R Z7084 u24 24) u88 88),Z2191,Z2191⟩,⟨(R u60 Z3080 60),Z7841,(R u60 Z3080 60),(R u60 Z3080 60)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R (R Z5198 u36 36) u100 100),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u60 Z1403 60),(R (R Z6386 u24 24) u88 88),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7237 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z646 79),Z5412,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1629,Z6675,Z1629,Z1629⟩,⟨(R u113 Z2635 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3488⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5782 u36 36) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z2013,Z6880,Z2013,Z2013⟩,⟨(R u127 Z2837 127),(R (R Z7565 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4862 u36 36) u100 100),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R Z6199 u82 82),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R u60 (R u42 Z2245 42) 60),Z7118,(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,(R u63 Z3137 63)⟩,⟨⟨(R u65 Z450 65),(R (R Z5234 u26 26) u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1482,Z6520,Z1482,Z1482⟩,⟨Z2498,(R Z7287 u82 82),Z2498,Z2498⟩,(R u127 Z3259 127)⟩,⟨⟨Z695,(R (R Z5520 u26 26) u90 90),Z695,Z695⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6719 u70 70),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2700,(R (R Z7514 u24 24) u88 88),Z2700,Z2700⟩,Z3543⟩,⟨⟨Z949,Z5959,Z949,Z949⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R (R Z6949 u24 24) u70 70) u88 88),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z2888,Z7666,Z2888,Z2888⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z984,Z6024,Z984,Z984⟩,⟨Z2125,(R Z6995 u70 70),Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z7724,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z5103 u26 26) u90 90),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6322,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2345,(R Z7177 u82 82),Z2345,Z2345⟩,Z3201⟩,⟨⟨(R u76 Z593 76),(R (R (R (R Z5330 u26 26) u36 36) u90 90) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1525 u26 26),Z6600,(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u49 Z2544 49),Z7350,(R u49 Z2544 49),(R u49 Z2544 49)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u15 Z734 15),(R (R Z5609 u36 36) u100 100),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u102 Z1906 102),(R Z6761 u82 82),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2777 u38 38),(R (R Z7535 u24 24) u88 88),(R Z2777 u38 38),(R Z2777 u38 38)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4770 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1046 u17 17),(R Z6103 u82 82),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R u42 Z2146 42),(R Z7048 u82 82),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 (R u60 Z3024 60) 63),Z7765,(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5152 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1376,(R (R Z6371 u24 24) u88 88),Z1376,Z1376⟩,⟨Z2378,(R (R (R Z7213 u24 24) u82 82) u88 88),Z2378,Z2378⟩,Z3221⟩,⟨⟨(R u76 Z612 76),(R (R Z5374 u36 36) u100 100),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨(R Z1552 u90 90),Z6643,(R Z1552 u90 90),(R Z1552 u90 90)⟩,⟨(R u49 Z2595 49),(R (R Z7407 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3392⟩,⟨⟨(R u79 Z757 79),Z5751,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 (R Z1974 u70 70) 102),(R (R Z6805 u24 24) u88 88),(R u102 (R Z1974 u70 70) 102),(R u102 (R Z1974 u70 70) 102)⟩,⟨Z2797,(R (R Z7553 u24 24) u88 88),Z2797,Z2797⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4803 u36 36) u100 100),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1083,Z6155,Z1083,Z1083⟩,⟨Z2218,(R (R Z7089 u24 24) u88 88),Z2218,Z2218⟩,⟨(R u60 Z3087 60),Z7850,(R u60 Z3087 60),(R u60 Z3087 60)⟩⟩,⟨⟨Z406,Z5205,Z406,Z406⟩,⟨(R u76 Z1428 76),(R (R Z6391 u24 24) u88 88),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7247 u82 82),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z657 79),(R (R Z5420 u26 26) u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1651,Z6683,Z1651,Z1651⟩,⟨(R u60 Z2652 60),(R (R Z7502 u24 24) u88 88),(R u60 Z2652 60),(R u60 Z2652 60)⟩,Z3495⟩,⟨⟨(R u79 Z794 79),Z5824,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2024,(R Z6895 u70 70),Z2024,Z2024⟩,⟨(R u127 Z2847 127),Z7639,(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3758⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R Z4867 u36 36) u100 100),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1129,(R Z6212 u82 82),Z1129,Z1129⟩,⟨(R (R (R Z2289 u100 100) u106 106) u124 124),Z7131,(R (R (R Z2289 u100 100) u106 106) u124 124),(R (R (R Z2289 u100 100) u106 106) u124 124)⟩,(R u127 Z3153 127)⟩,⟨⟨(R u42 Z466 42),(R (R Z5269 u36 36) u100 100),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1493,Z6543,Z1493,Z1493⟩,⟨Z2503,(R Z7292 u82 82),Z2503,Z2503⟩,Z3264⟩,⟨⟨Z709,(R (R Z5531 u26 26) u90 90),Z709,Z709⟩,⟨Z1809,(R Z6728 u70 70),Z1809,Z1809⟩,⟨(R u49 Z2707 49),(R (R Z7518 u24 24) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3575⟩,⟨⟨Z960,(R (R Z5974 u24 24) u88 88),Z960,Z960⟩,⟨(R u102 Z2060 102),(R (R (R Z6954 u24 24) u70 70) u88 88),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨Z2899,Z7677,Z2899,Z2899⟩,Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3878,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1004,(R (R (R Z6046 u24 24) u70 70) u88 88),Z1004,Z1004⟩,⟨(R (R Z2133 u97 97) u106 106),(R Z7023 u70 70),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨Z2965,Z7729,Z2965,Z2965⟩⟩,⟨⟨Z300,(R (R Z5110 u26 26) u90 90),Z300,Z300⟩,⟨Z1280,(R (R Z6354 u24 24) u88 88),Z1280,Z1280⟩,⟨Z2351,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2351,Z2351⟩,Z3209⟩,⟨⟨(R u76 Z600 76),(R (R Z5337 u26 26) u90 90),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1534,Z6608,Z1534,Z1534⟩,⟨(R u49 Z2548 49),Z7386,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3320⟩,⟨⟨(R u15 Z741 15),(R (R Z5664 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u102 Z1951 102),Z6776,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2782 102),(R (R Z7541 u24 24) u88 88),(R u102 Z2782 102),(R u102 Z2782 102)⟩,Z3639⟩⟩,⟨⟨⟨Z88,Z4776,Z88,Z88⟩,⟨Z1053,(R (R Z6116 u24 24) u88 88),Z1053,Z1053⟩,⟨(R u42 Z2150 42),(R (R Z7054 u24 24) u88 88),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3037 63),Z7771,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z368,Z5166,Z368,Z368⟩,⟨Z1387,(R (R Z6375 u24 24) u88 88),Z1387,Z1387⟩,⟨(R u102 Z2388 102),(R Z7229 u82 82),(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3225⟩,⟨⟨(R u76 Z616 76),(R (R Z5379 u36 36) u100 100),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6655,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2619,Z7433,Z2619,Z2619⟩,Z3408⟩,⟨⟨(R u15 Z766 15),(R (R Z5765 u36 36) u100 100),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1978,Z6835,Z1978,Z1978⟩,⟨Z2806,(R (R Z7557 u24 24) u88 88),Z2806,Z2806⟩,Z3690⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4816 u26 26) u36 36) u90 90) u100 100),Z141,Z141⟩,⟨Z1093,Z6164,Z1093,Z1093⟩,⟨Z2229,(R (R Z7093 u24 24) u88 88),Z2229,Z2229⟩,(R u60 Z3093 60)⟩,⟨⟨Z429,Z5214,Z429,Z429⟩,⟨Z1452,(R (R Z6396 u24 24) u88 88),Z1452,Z1452⟩,⟨Z2477,(R Z7255 u82 82),Z2477,Z2477⟩,(R u127 Z3248 127)⟩,⟨⟨Z669,(R (R Z5465 u36 36) u100 100),Z669,Z669⟩,⟨(R Z1656 u88 88),Z6695,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2680,(R (R Z7506 u24 24) u88 88),Z2680,Z2680⟩,Z3501⟩,⟨⟨(R (R Z888 u17 17) u26 26),Z5853,(R (R Z888 u17 17) u26 26),(R (R Z888 u17 17) u26 26)⟩,⟨Z2029,(R (R Z6905 u70 70) u82 82),Z2029,Z2029⟩,⟨Z2855,Z7646,Z2855,Z2855⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4897,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),(R Z6220 u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2319,Z7136,Z2319,Z2319⟩,(R u127 Z3164 127)⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z5274 u36 36) u100 100),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1499,Z6556,Z1499,Z1499⟩,⟨(R u49 Z2514 49),(R (R Z7311 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u63 Z3268 63)⟩,⟨⟨(R Z718 u70 70),(R (R (R (R Z5543 u26 26) u36 36) u90 90) u100 100),(R Z718 u70 70),(R Z718 u70 70)⟩,⟨(R (R Z1814 u97 97) u100 100),Z6741,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,⟨(R u113 Z2732 113),(R (R Z7522 u24 24) u88 88),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3593⟩,⟨⟨(R Z964 u81 81),Z5991,(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z2071 102),(R (R (R Z6958 u24 24) u70 70) u88 88),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R Z2908 u88 88),Z7683,(R Z2908 u88 88),(R Z2908 u88 88)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z970,Z6007,Z970,Z970⟩,⟨(R u42 Z2084 42),(R Z6980 u70 70),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u49 Z2932 49),Z7692,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5063 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1176 u88 88),(R (R Z6238 u24 24) u88 88),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2338,Z7163,Z2338,Z2338⟩,Z3194⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5313 u26 26) u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1508,Z6574,Z1508,Z1508⟩,⟨(R u113 Z2530 113),(R (R Z7317 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,(R u63 Z3273 63)⟩,⟨⟨(R Z723 u70 70),(R (R (R (R Z5550 u26 26) u36 36) u90 90) u100 100),(R Z723 u70 70),(R Z723 u70 70)⟩,⟨(R (R Z1893 u33 33) u38 38),(R (R (R Z6750 u24 24) u82 82) u88 88),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R u113 Z2744 113),(R (R Z7527 u24 24) u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z6080 u70 70),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u42 Z2139 42),(R Z7033 u70 70),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R (R Z3012 u106 106) u124 124),Z7755,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),Z5127,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1287 u81 81),(R (R Z6362 u24 24) u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u42 Z2360 42),(R (R (R Z7206 u24 24) u82 82) u88 88),(R u42 Z2360 42),(R u42 Z2360 42)⟩,Z3214⟩,⟨⟨(R u76 Z605 76),Z5352,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1542,Z6623,Z1542,Z1542⟩,⟨(R u113 Z2569 113),(R (R Z7400 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3357⟩,⟨⟨(R u79 Z747 79),Z5704,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u102 Z1958 102),(R (R Z6798 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨Z2790,(R (R Z7546 u24 24) u88 88),Z2790,Z2790⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4787,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1071 u81 81),Z6135,(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R u42 Z2155 42),Z7067,(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3063 127),Z7834,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z397,(R (R Z5194 u26 26) u90 90),Z397,Z397⟩,⟨Z1393,(R (R Z6382 u24 24) u88 88),Z1393,Z1393⟩,⟨Z2401,(R Z7234 u82 82),Z2401,Z2401⟩,(R u63 Z3232 63)⟩,⟨⟨(R u15 Z631 15),Z5408,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1606,Z6667,Z1606,Z1606⟩,⟨(R u113 Z2632 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3458⟩,⟨⟨(R u79 Z787 79),(R (R Z5778 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2007,Z6873,Z2007,Z2007⟩,⟨(R u63 Z2824 63),(R (R Z7562 u24 24) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4849 u36 36) u100 100),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1111,(R Z6186 u82 82),Z1111,Z1111⟩,⟨Z2240,Z7114,Z2240,Z2240⟩,Z3124⟩,⟨⟨(R u65 Z446 65),(R (R Z5230 u26 26) u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1479,Z6482,Z1479,Z1479⟩,⟨Z2493,(R Z7283 u82 82),Z2493,Z2493⟩,(R u127 Z3253 127)⟩,⟨⟨Z690,(R (R Z5509 u26 26) u90 90),Z690,Z690⟩,⟨(R (R (R Z1762 u97 97) u100 100) u106 106),(R Z6713 u70 70),(R (R (R Z1762 u97 97) u100 100) u106 106),(R (R (R Z1762 u97 97) u100 100) u106 106)⟩,⟨(R (R Z2697 u100 100) u124 124),(R (R Z7511 u24 24) u88 88),(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩,Z3536⟩,⟨⟨(R Z940 u17 17),Z5947,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z2050,(R (R (R Z6932 u24 24) u70 70) u88 88),Z2050,Z2050⟩,⟨(R Z2884 u24 24),Z7662,(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3773⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3864,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z978,Z6016,Z978,Z978⟩,⟨Z2099,(R Z6988 u70 70),Z2099,Z2099⟩,⟨(R u113 Z2947 113),Z7718,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z249,Z5087,Z249,Z249⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z6294 u24 24) u88 88),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2342,Z7171,Z2342,Z2342⟩,Z3198⟩,⟨⟨(R u79 Z555 79),(R (R Z5327 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1515,Z6591,Z1515,Z1515⟩,⟨Z2541,Z7333,Z2541,Z2541⟩,(R u127 Z3294 127)⟩,⟨⟨(R u15 Z730 15),(R (R Z5580 u26 26) u90 90),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u102 Z1900 102),(R Z6757 u82 82),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2757,(R (R Z7531 u24 24) u88 88),Z2757,Z2757⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z6091 u70 70),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u42 Z2143 42),(R Z7043 u82 82),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R (R Z3016 u90 90) u106 106),Z7760,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z341 79),Z5147,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1369,(R (R Z6367 u24 24) u88 88),Z1369,Z1369⟩,⟨(R Z2372 u38 38),(R (R (R Z7210 u24 24) u82 82) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,Z3218⟩,⟨⟨(R u76 Z609 76),Z5369,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R Z1549 u90 90),Z6632,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u113 Z2575 113),(R (R Z7404 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3375⟩,⟨⟨(R u79 Z751 79),(R (R Z5713 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1967 102),(R (R Z6802 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2794,(R (R Z7550 u24 24) u88 88),Z2794,Z2794⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4795,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1076,Z6147,Z1076,Z1076⟩,⟨Z2210,(R (R Z7085 u24 24) u88 88),Z2210,Z2210⟩,⟨(R u60 Z3084 60),Z7843,(R u60 Z3084 60),(R u60 Z3084 60)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z5200,(R (R Z403 u70 70) u88 88),(R (R Z403 u70 70) u88 88)⟩,⟨(R u60 Z1412 60),(R (R Z6387 u24 24) u88 88),(R u60 Z1412 60),(R u60 Z1412 60)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7241 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z647 79),Z5414,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1630 u24 24),Z6676,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2636 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3489⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5783 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z2015,(R (R Z6884 u70 70) u82 82),Z2015,Z2015⟩,⟨(R u127 Z2840 127),(R (R Z7566 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4863 u36 36) u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1126 u70 70) u88 88),(R Z6203 u82 82),(R (R Z1126 u70 70) u88 88),(R (R Z1126 u70 70) u88 88)⟩,⟨(R u60 Z2248 60),Z7121,(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u65 Z452 65),(R (R Z5237 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1483,Z6535,Z1483,Z1483⟩,⟨Z2500,(R Z7289 u82 82),Z2500,Z2500⟩,(R u127 Z3260 127)⟩,⟨⟨Z703,(R (R Z5521 u26 26) u90 90),Z703,Z703⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z6721 u70 70),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨(R u49 Z2701 49),(R (R Z7515 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,Z3553⟩,⟨⟨Z950,(R Z5962 u82 82),Z950,Z950⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R (R Z6950 u24 24) u70 70) u88 88),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2891,Z7667,Z2891,Z2891⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z985,(R Z6031 u70 70),Z985,Z985⟩,⟨Z2128,(R Z6996 u70 70),Z2128,Z2128⟩,⟨(R u113 Z2956 113),Z7726,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z5104 u26 26) u90 90),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1273,Z6335,Z1273,Z1273⟩,⟨Z2347,(R Z7178 u82 82),Z2347,Z2347⟩,Z3202⟩,⟨⟨(R u76 Z594 76),(R (R Z5332 u26 26) u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1528,Z6602,Z1528,Z1528⟩,⟨(R u49 Z2545 49),Z7356,(R u49 Z2545 49),(R u49 Z2545 49)⟩,(R Z3316 u124 124)⟩,⟨⟨(R u15 Z735 15),(R (R Z5613 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u102 Z1907 102),(R Z6763 u82 82),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R Z2778 u38 38),(R (R Z7537 u24 24) u88 88),(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4772,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1048 u17 17),Z6107,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R u42 Z2147 42),(R Z7049 u82 82),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R u63 (R u60 Z3025 60) 63),Z7766,(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨Z349,(R (R Z5153 u36 36) u100 100),Z349,Z349⟩,⟨Z1381,(R (R Z6372 u24 24) u88 88),Z1381,Z1381⟩,⟨(R u102 Z2382 102),(R (R (R Z7214 u24 24) u82 82) u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,Z3222⟩,⟨⟨(R u76 Z613 76),(R (R Z5376 u36 36) u100 100),(R u76 Z613 76),(R u76 Z613 76)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6647,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2597 49),(R (R Z7408 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3395⟩,⟨⟨(R u15 Z760 15),(R (R Z5762 u36 36) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 (R Z1975 u70 70) 102),Z6824,(R u102 (R Z1975 u70 70) 102),(R u102 (R Z1975 u70 70) 102)⟩,⟨(R u102 Z2798 102),(R (R Z7554 u24 24) u88 88),(R u102 Z2798 102),(R u102 Z2798 102)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4813 u26 26) u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1084,Z6156,Z1084,Z1084⟩,⟨Z2219,(R (R Z7090 u24 24) u88 88),Z2219,Z2219⟩,(R u60 Z3089 60)⟩,⟨⟨(R u1 Z414 1),Z5207,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u76 Z1437 76),(R (R Z6392 u24 24) u88 88),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7251 u82 82),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z658 79),(R (R (R (R Z5421 u26 26) u36 36) u90 90) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1653 u88 88),Z6686,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u60 Z2658 60),(R (R Z7503 u24 24) u88 88),(R u60 Z2658 60),(R u60 Z2658 60)⟩,Z3496⟩,⟨⟨(R (R Z885 u17 17) u26 26),Z5827,(R (R Z885 u17 17) u26 26),(R (R Z885 u17 17) u26 26)⟩,⟨Z2025,(R Z6896 u70 70),Z2025,Z2025⟩,⟨(R u127 Z2849 127),Z7640,(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3759⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4882,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R Z1150 u24 24),(R Z6215 u82 82),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2295,Z7132,Z2295,Z2295⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z5271 u36 36) u100 100),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨Z1495,Z6547,Z1495,Z1495⟩,⟨Z2504,(R (R Z7308 u24 24) u88 88),Z2504,Z2504⟩,(R u63 (R u60 Z3265 60) 63)⟩,⟨⟨Z710,(R (R (R (R Z5532 u26 26) u36 36) u90 90) u100 100),Z710,Z710⟩,⟨Z1810,(R Z6731 u82 82),Z1810,Z1810⟩,⟨(R u49 Z2719 49),(R (R Z7519 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3579⟩,⟨⟨Z961,(R (R Z5976 u24 24) u88 88),Z961,Z961⟩,⟨Z2064,(R (R (R Z6955 u24 24) u70 70) u88 88),Z2064,Z2064⟩,⟨Z2902,Z7678,Z2902,Z2902⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨Z1005,(R (R (R Z6047 u24 24) u70 70) u88 88),Z1005,Z1005⟩,⟨(R (R Z2134 u97 97) u106 106),(R Z7026 u70 70),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u60 (R u42 Z2968 42) 60),Z7730,(R u60 (R u42 Z2968 42) 60),(R u60 (R u42 Z2968 42) 60)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5111 u26 26) u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z6356 u24 24) u88 88),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2352,(R Z7195 u82 82),Z2352,Z2352⟩,Z3210⟩,⟨⟨(R u76 Z601 76),(R (R Z5339 u26 26) u90 90),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1535,Z6611,Z1535,Z1535⟩,⟨(R u49 Z2549 49),Z7387,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3325⟩,⟨⟨(R u79 Z742 79),(R (R Z5668 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1952 102),(R (R Z6779 u24 24) u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨Z2783,(R (R Z7542 u24 24) u88 88),Z2783,Z2783⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4780,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1057,Z6119,Z1057,Z1057⟩,⟨(R u42 Z2151 42),Z7058,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u127 Z3056 127),Z7782,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z374 u24 24),Z5168,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1388,(R (R Z6376 u24 24) u88 88),Z1388,Z1388⟩,⟨(R u102 Z2389 102),(R Z7230 u82 82),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3226⟩,⟨⟨(R u76 Z617 76),(R (R Z5381 u36 36) u100 100),(R u76 Z617 76),(R u76 Z617 76)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6656,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2621 113),Z7437,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3418⟩,⟨⟨(R u15 Z767 15),(R (R Z5767 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2001,Z6842,Z2001,Z2001⟩,⟨(R u63 Z2808 63),(R (R Z7558 u24 24) u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3691⟩⟩,⟨⟨⟨Z147,(R (R Z4818 u26 26) u90 90),Z147,Z147⟩,⟨Z1094,Z6168,Z1094,Z1094⟩,⟨Z2230,(R (R Z7094 u24 24) u88 88),Z2230,Z2230⟩,(R u60 Z3094 60)⟩,⟨⟨(R u65 Z434 65),(R (R Z5222 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1456,(R (R Z6398 u24 24) u88 88),Z1456,Z1456⟩,⟨Z2478,(R Z7256 u82 82),Z2478,Z2478⟩,(R u127 Z3249 127)⟩,⟨⟨Z671,(R (R Z5467 u36 36) u100 100),Z671,Z671⟩,⟨(R Z1657 u88 88),Z6700,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2686,(R (R Z7507 u24 24) u88 88),Z2686,Z2686⟩,Z3517⟩,⟨⟨(R (R Z889 u17 17) u26 26),Z5856,(R (R Z889 u17 17) u26 26),(R (R Z889 u17 17) u26 26)⟩,⟨Z2030,(R (R Z6907 u70 70) u82 82),Z2030,Z2030⟩,⟨Z2859,Z7648,Z2859,Z2859⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4900,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1167,(R Z6222 u82 82),Z1167,Z1167⟩,⟨Z2326,Z7158,Z2326,Z2326⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z524 15),(R (R Z5276 u36 36) u100 100),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1500,Z6559,Z1500,Z1500⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R (R Z7312 u24 24) u88 88),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,(R u63 (R u60 Z3269 60) 63)⟩,⟨⟨(R Z719 u70 70),(R (R (R (R Z5545 u26 26) u36 36) u90 90) u100 100),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨(R (R Z1815 u97 97) u100 100),Z6742,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,⟨(R u113 Z2733 113),(R (R Z7523 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3595⟩,⟨⟨(R Z965 u81 81),Z5992,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z2072 102),(R Z6971 u70 70),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R Z2909 u88 88),Z7684,(R Z2909 u88 88),(R Z2909 u88 88)⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z972,Z6008,Z972,Z972⟩,⟨(R u42 Z2089 42),(R Z6981 u70 70),(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨(R u113 Z2940 113),Z7693,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5078 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1177 u88 88),(R (R Z6240 u24 24) u88 88),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2339,Z7164,Z2339,Z2339⟩,Z3195⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z5316,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1509,Z6575,Z1509,Z1509⟩,⟨(R u113 Z2531 113),(R (R Z7318 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,(R u63 Z3274 63)⟩,⟨⟨(R u15 Z726 15),(R (R Z5562 u26 26) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z6752 u82 82),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R u113 Z2745 113),(R (R Z7528 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4754 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1019 u82 82) u88 88),(R Z6083 u70 70),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u42 Z2140 42),(R Z7035 u70 70),(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R (R Z3013 u90 90) u124 124),Z7756,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5128 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1341,(R (R Z6363 u24 24) u88 88),Z1341,Z1341⟩,⟨(R u42 Z2361 42),(R (R (R Z7207 u24 24) u82 82) u88 88),(R u42 Z2361 42),(R u42 Z2361 42)⟩,Z3215⟩,⟨⟨(R u76 Z606 76),(R (R Z5353 u36 36) u100 100),(R u76 Z606 76),(R u76 Z606 76)⟩,⟨Z1546,Z6628,Z1546,Z1546⟩,⟨(R u113 Z2570 113),(R (R Z7401 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3359⟩,⟨⟨(R u79 Z748 79),(R (R Z5709 u36 36) u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1961 102),(R (R Z6799 u24 24) u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2791 102),(R (R Z7547 u24 24) u88 88),(R u102 Z2791 102),(R u102 Z2791 102)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4788,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1072 u81 81),Z6139,(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨(R u42 Z2156 42),(R (R Z7068 u24 24) u88 88),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3068 u124 124),Z7836,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z5195,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1394,(R (R Z6383 u24 24) u88 88),Z1394,Z1394⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7235 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z634 15),Z5409,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1627 u24 24),Z6668,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2633 113),(R (R Z7494 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3460⟩,⟨⟨(R u79 Z788 79),(R (R Z5779 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2009,Z6875,Z2009,Z2009⟩,⟨(R u63 Z2826 63),(R (R Z7563 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3737⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4855,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),(R Z6195 u82 82),(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2241,Z7115,Z2241,Z2241⟩,(R u63 Z3127 63)⟩,⟨⟨(R u65 Z447 65),(R (R Z5231 u26 26) u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1480,Z6488,Z1480,Z1480⟩,⟨Z2496,(R Z7284 u82 82),Z2496,Z2496⟩,(R u127 Z3254 127)⟩,⟨⟨Z691,(R (R Z5510 u26 26) u90 90),Z691,Z691⟩,⟨Z1765,(R (R Z6714 u70 70) u82 82),Z1765,Z1765⟩,⟨(R (R Z2698 u100 100) u124 124),(R (R Z7512 u24 24) u88 88),(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩,Z3538⟩,⟨⟨(R Z941 u17 17),(R Z5954 u70 70),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R (R Z6947 u24 24) u70 70) u88 88),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2885 u24 24),Z7664,(R Z2885 u24 24),(R Z2885 u24 24)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,Z6019,Z979,Z979⟩,⟨Z2121,(R Z6989 u70 70),Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z7722,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z258,(R (R Z5088 u26 26) u90 90),Z258,Z258⟩,⟨(R (R Z1257 u17 17) u26 26),(R (R Z6296 u24 24) u88 88),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2343,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2343,Z2343⟩,Z3199⟩,⟨⟨(R u79 Z556 79),(R (R Z5328 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1516,Z6595,Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z7340,(R u49 Z2542 49),(R u49 Z2542 49)⟩,(R u127 Z3298 127)⟩,⟨⟨(R u15 Z731 15),(R (R Z5583 u26 26) u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1901 102),(R Z6759 u82 82),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2768,(R (R Z7532 u24 24) u88 88),Z2768,Z2768⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1023,(R Z6095 u70 70),Z1023,Z1023⟩,⟨(R u42 Z2144 42),(R Z7046 u82 82),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u124 124),Z7762,(R (R (R Z3017 u90 90) u106 106) u124 124),(R (R (R Z3017 u90 90) u106 106) u124 124)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5149 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1371,(R (R Z6368 u24 24) u88 88),Z1371,Z1371⟩,⟨(R u102 Z2376 102),(R (R (R Z7211 u24 24) u82 82) u88 88),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3219⟩,⟨⟨(R u76 Z610 76),Z5370,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1550,Z6638,Z1550,Z1550⟩,⟨(R Z2593 u82 82),(R (R Z7405 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,Z3378⟩,⟨⟨(R u79 Z752 79),(R (R Z5714 u36 36) u100 100),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u102 (R Z1972 u70 70) 102),(R (R Z6803 u24 24) u88 88),(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨(R u102 Z2795 102),(R (R Z7551 u24 24) u88 88),(R u102 Z2795 102),(R u102 Z2795 102)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4796,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1081,Z6148,Z1081,Z1081⟩,⟨Z2212,(R (R Z7087 u24 24) u88 88),Z2212,Z2212⟩,⟨(R u60 Z3085 60),Z7845,(R u60 Z3085 60),(R u60 Z3085 60)⟩⟩,⟨⟨(R Z404 u88 88),Z5203,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1425,(R (R Z6388 u24 24) u88 88),Z1425,Z1425⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7244 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,(R u63 Z3238 63)⟩,⟨⟨(R u79 Z648 79),(R (R Z5418 u26 26) u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1631 u24 24),Z6678,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2645,(R (R Z7500 u24 24) u88 88),Z2645,Z2645⟩,Z3491⟩,⟨⟨(R u79 Z792 79),(R (R Z5785 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2016,(R (R (R Z6887 u24 24) u70 70) u88 88),Z2016,Z2016⟩,⟨(R u127 Z2841 127),Z7633,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3749⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4864 u36 36) u100 100),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R (R Z1127 u70 70) u82 82),(R Z6207 u82 82),(R (R Z1127 u70 70) u82 82),(R (R Z1127 u70 70) u82 82)⟩,⟨(R u60 (R u42 Z2254 42) 60),Z7123,(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,(R u127 Z3151 127)⟩,⟨⟨Z455,(R (R Z5248 u36 36) u100 100),Z455,Z455⟩,⟨Z1490,Z6539,Z1490,Z1490⟩,⟨Z2501,(R Z7290 u82 82),Z2501,Z2501⟩,(R u127 Z3261 127)⟩,⟨⟨Z704,(R (R (R (R Z5522 u26 26) u36 36) u90 90) u100 100),Z704,Z704⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6722 u70 70),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨(R u49 Z2705 49),(R (R Z7516 u24 24) u88 88),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3557⟩,⟨⟨Z951,(R Z5963 u82 82),Z951,Z951⟩,⟨(R u102 Z2058 102),(R (R (R Z6951 u24 24) u70 70) u88 88),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2896,Z7672,Z2896,Z2896⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3875,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z986,(R (R Z6035 u70 70) u82 82),Z986,Z986⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z7000 u70 70),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R u113 Z2958 113),Z7727,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z272 u38 38),(R (R (R (R Z5105 u26 26) u36 36) u90 90) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1274,Z6344,Z1274,Z1274⟩,⟨Z2348,(R Z7185 u82 82),Z2348,Z2348⟩,Z3203⟩,⟨⟨(R u76 Z595 76),(R (R Z5335 u26 26) u90 90),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1529,Z6603,Z1529,Z1529⟩,⟨(R u49 Z2546 49),Z7359,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3317⟩,⟨⟨(R u15 Z737 15),(R (R Z5653 u36 36) u100 100),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1911,(R (R Z6765 u24 24) u88 88),Z1911,Z1911⟩,⟨(R Z2779 u38 38),(R (R Z7538 u24 24) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1051,(R (R Z6114 u24 24) u88 88),Z1051,Z1051⟩,⟨(R u42 Z2148 42),(R Z7050 u82 82),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨(R u63 Z3031 63),Z7767,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z353,(R (R Z5154 u36 36) u100 100),Z353,Z353⟩,⟨Z1382,(R (R Z6373 u24 24) u88 88),Z1382,Z1382⟩,⟨(R u102 Z2383 102),(R Z7227 u82 82),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3223⟩,⟨⟨(R u76 Z614 76),(R (R Z5377 u36 36) u100 100),(R u76 Z614 76),(R u76 Z614 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6648,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2598 49),(R (R Z7409 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3397⟩,⟨⟨(R u15 Z761 15),(R (R Z5763 u36 36) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 (R Z1976 u70 70) 102),Z6825,(R u102 (R Z1976 u70 70) 102),(R u102 (R Z1976 u70 70) 102)⟩,⟨(R u102 Z2799 102),(R (R Z7555 u24 24) u88 88),(R u102 Z2799 102),(R u102 Z2799 102)⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4814 u26 26) u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1085,Z6159,Z1085,Z1085⟩,⟨Z2223,(R (R Z7091 u24 24) u88 88),Z2223,Z2223⟩,(R u60 Z3091 60)⟩,⟨⟨(R u1 Z415 1),(R (R Z5208 u26 26) u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1442 u90 90) u124 124),(R (R Z6394 u24 24) u88 88),(R (R Z1442 u90 90) u124 124),(R (R Z1442 u90 90) u124 124)⟩,⟨Z2454,(R Z7252 u82 82),Z2454,Z2454⟩,(R u63 Z3244 63)⟩,⟨⟨(R u79 Z659 79),(R (R Z5430 u26 26) u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1654 u88 88),Z6688,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u60 Z2665 60),(R (R Z7504 u24 24) u88 88),(R u60 Z2665 60),(R u60 Z2665 60)⟩,Z3498⟩,⟨⟨(R (R Z886 u17 17) u26 26),Z5834,(R (R Z886 u17 17) u26 26),(R (R Z886 u17 17) u26 26)⟩,⟨Z2027,(R Z6897 u70 70),Z2027,Z2027⟩,⟨(R u127 Z2850 127),Z7642,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3760⟩⟩,⟨⟨⟨Z194,Z4890,Z194,Z194⟩,⟨(R Z1151 u24 24),(R Z6216 u82 82),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2300,Z7133,Z2300,Z2300⟩,(R u127 Z3162 127)⟩,⟨⟨(R u76 Z486 76),(R (R Z5272 u36 36) u100 100),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1496,Z6551,Z1496,Z1496⟩,⟨Z2505,(R (R Z7309 u24 24) u88 88),Z2505,Z2505⟩,(R u63 Z3266 63)⟩,⟨⟨Z713,(R (R Z5538 u26 26) u90 90),Z713,Z713⟩,⟨(R (R Z1812 u97 97) u100 100),(R (R Z6734 u24 24) u88 88),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,⟨(R u113 Z2727 113),(R (R Z7520 u24 24) u88 88),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3589⟩,⟨⟨Z962,Z5982,Z962,Z962⟩,⟨Z2066,(R (R (R Z6956 u24 24) u70 70) u88 88),Z2066,Z2066⟩,⟨Z2906,Z7679,Z2906,Z2906⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1006,(R Z6067 u70 70),Z1006,Z1006⟩,⟨(R Z2135 u97 97),(R Z7027 u70 70),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u60 Z2976 60),Z7731,(R u60 Z2976 60),(R u60 Z2976 60)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5112 u26 26) u90 90),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1283 u81 81) u90 90),(R (R Z6358 u24 24) u88 88),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u42 Z2354 42),(R (R (R Z7203 u24 24) u82 82) u88 88),(R u42 Z2354 42),(R u42 Z2354 42)⟩,Z3211⟩,⟨⟨(R u76 Z602 76),Z5341,(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1536,Z6615,Z1536,Z1536⟩,⟨(R u49 Z2550 49),Z7396,(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3326⟩,⟨⟨(R u79 Z743 79),(R (R Z5671 u36 36) u100 100),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1953 102),(R (R Z6794 u24 24) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u102 Z2787 102),(R (R Z7543 u24 24) u88 88),(R u102 Z2787 102),(R u102 Z2787 102)⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4781,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1058,Z6123,Z1058,Z1058⟩,⟨(R u42 Z2152 42),Z7062,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3057 127),Z7787,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z377 u24 24),Z5169,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1389,(R (R Z6378 u24 24) u88 88),Z1389,Z1389⟩,⟨Z2390,(R Z7231 u82 82),Z2390,Z2390⟩,Z3227⟩,⟨⟨Z618,Z5393,Z618,Z618⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6659,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2622 113),Z7441,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3451⟩,⟨⟨(R u15 Z768 15),(R (R Z5774 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2002,Z6847,Z2002,Z2002⟩,⟨(R u63 Z2811 63),(R (R Z7559 u24 24) u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3696⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4825 u26 26) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1095,(R (R (R Z6178 u24 24) u82 82) u88 88),Z1095,Z1095⟩,⟨Z2236,Z7108,Z2236,Z2236⟩,(R u60 Z3095 60)⟩,⟨⟨(R u65 Z437 65),(R (R Z5223 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1470,(R (R Z6399 u24 24) u88 88),Z1470,Z1470⟩,⟨Z2479,(R Z7277 u82 82),Z2479,Z2479⟩,(R u127 Z3250 127)⟩,⟨⟨Z682,(R (R Z5468 u36 36) u100 100),Z682,Z682⟩,⟨Z1712,Z6703,Z1712,Z1712⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z7508 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩,Z3521⟩,⟨⟨Z917,Z5859,Z917,Z917⟩,⟨Z2038,(R (R Z6910 u70 70) u82 82),Z2038,Z2038⟩,⟨Z2871,Z7649,Z2871,Z2871⟩,Z3764⟩⟩,⟨⟨⟨Z218,Z4902,Z218,Z218⟩,⟨Z1168,(R Z6223 u82 82),Z1168,Z1168⟩,⟨Z2327,Z7159,Z2327,Z2327⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z531 15),Z5288,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1502,Z6563,Z1502,Z1502⟩,⟨(R u113 Z2525 113),(R (R Z7313 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,(R u63 (R u60 Z3270 60) 63)⟩,⟨⟨Z720,(R (R (R (R Z5546 u26 26) u36 36) u90 90) u100 100),Z720,Z720⟩,⟨(R Z1817 u97 97),Z6744,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2738 113),(R (R Z7524 u24 24) u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3596⟩,⟨⟨(R Z966 u81 81),Z5995,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z2076,(R Z6976 u70 70),Z2076,Z2076⟩,⟨(R Z2910 u88 88),Z7686,(R Z2910 u88 88),(R Z2910 u88 88)⟩,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34621 ok34621)
