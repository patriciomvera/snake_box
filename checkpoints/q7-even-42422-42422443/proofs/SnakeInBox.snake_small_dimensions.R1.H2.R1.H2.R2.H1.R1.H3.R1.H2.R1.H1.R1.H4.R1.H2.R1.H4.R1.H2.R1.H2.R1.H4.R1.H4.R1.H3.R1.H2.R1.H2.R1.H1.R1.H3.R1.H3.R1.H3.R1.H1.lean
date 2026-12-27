import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s25361 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342701) (lf 57349) (lf 57349)) (node (lf 417827) (lf 6862972516317008347180) (lf 417827) (lf 417827)) (node (lf 14027366541) (lf 114362363281476) (lf 14027366541) (lf 14027366541)) (lf 132507192074449)) (node (node (lf 13624500363) (lf 1080956280485314600) (lf 13624500363) (lf 13624500363)) (node (lf 1062952877763674252) (lf 16912449588) (lf 1062952877763674252) (lf 1062952877763674252)) (lf 16443400341) (lf 135256306679992)) (node (node (lf 10403094675) (lf 963883583041880142) (lf 10403094675) (lf 10403094675)) (node (lf 35737953558569) (lf 120955675049996) (lf 35737953558569) (lf 35737953558569)) (lf 140752589652176) (lf 8657969249)) (node (node (lf 1286173) (lf 8264916049926136627228) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730652) (lf 127555966140476) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 1925227) (lf 3408183))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322021408760414342) (lf 7084387488397454164012) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028331806795) (lf 7748461271151486107698) (lf 61028331806795) (lf 61028331806795)) (lf 16846332147)) (node (node (lf 11610988683) (lf 1335348) (lf 11610988683) (lf 11610988683)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (lf 135804116164807) (lf 16846250171)) (node (node (lf 10537312403) (lf 7084252365015470014480) (lf 10537312403) (lf 10537312403)) (node (lf 11585104750433446281242) (lf 103364025614356) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 1925351) (lf 3219847)) (node (node (lf 103914386186381) (lf 100066027552796) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 129755928952906) (lf 581699) (lf 581699)) (lf 1941613) (lf 3547567))) (node (node (node (lf 2617319431) (lf 819744752043212816) (lf 2617319431) (lf 2617319431)) (node (lf 1044936279962468488) (lf 8855446056262632734764) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 62128917192783) (lf 1675407238955302964)) (node (node (lf 11745239183) (lf 13087719478) (lf 11745239183) (lf 11745239183)) (node (lf 64325255864371) (lf 138552827412566) (lf 64325255864371) (lf 64325255864371)) (lf 138003407855819) (lf 139105067049149)) (node (node (lf 12282159239) (lf 8264916043329066860560) (lf 12282159239) (lf 12282159239)) (node (lf 1548349) (lf 129753513033766) (lf 1548349) (lf 1548349)) (lf 16443580645) (lf 3408145)) (node (node (lf 8117414157133615890572) (lf 6420241649148895789096) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12027736550504384708614) (lf 103365233573926) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 139104396091565) (lf 3490127))) (node (node (node (lf 11342520455) (lf 13087506460) (lf 11342520455) (lf 11342520455)) (node (lf 8633913991695816810658) (lf 864791188308672564) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 1728595) (lf 2023607)) (node (node (lf 88520417976457) (lf 1135014320964337722) (lf 88520417976457) (lf 88520417976457)) (node (lf 30239992635415) (lf 1146892) (lf 30239992635415) (lf 30239992635415)) (lf 14832853149) (lf 1056891)) (node (node (lf 1269787) (lf 9298023783451228373008) (lf 1269787) (lf 1269787)) (node (lf 68723839311901) (lf 1998964) (lf 68723839311901) (lf 68723839311901)) (lf 16577781959) (lf 3522847)) (node (node (lf 6509830173) (lf 981877083783725096) (lf 6509830173) (lf 6509830173)) (node (lf 15772377291) (lf 103366038880306) (lf 15772377291) (lf 15772377291)) (lf 16040943823) (lf 3408225)))) (node (node (node (node (lf 155659) (lf 3457393) (lf 155659) (lf 155659)) (node (lf 1368103) (lf 9297942734051098345516) (lf 1368103) (lf 1368103)) (node (lf 15906611397) (lf 114362765934666) (lf 15906611397) (lf 15906611397)) (lf 141303419314385)) (node (node (lf 15944059559941) (lf 837764099630121004) (lf 15944059559941) (lf 15944059559941)) (node (lf 61026049810471) (lf 1008926169741606964) (lf 61026049810471) (lf 61026049810471)) (lf 16443285653) (lf 8389615731)) (node (node (lf 14161207443) (lf 1080977171206242382) (lf 14161207443) (lf 14161207443)) (node (lf 12953526455) (lf 7748479264659274694668) (lf 12953526455) (lf 12953526455)) (lf 140752589553824) (lf 17249050865)) (node (node (lf 51129237020685) (lf 95667980976156) (lf 51129237020685) (lf 51129237020685)) (node (lf 1441187618913452064) (lf 115461874925636) (lf 1441187618913452064) (lf 1441187618913452064)) (lf 8255266891) (lf 3359035))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 57728185999399) (lf 8265006130714777223212) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322920481182758551566) (lf 7453376421863937851452) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 16577880243)) (node (node (lf 10537279629) (lf 117660831105076) (lf 10537279629) (lf 10537279629)) (node (lf 92487031319405306755432466) (lf 119859653066816) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 135254360244374) (lf 68727329366109)) (node (node (lf 1286293) (lf 9297861653864642740240) (lf 1286293) (lf 1286293)) (node (lf 138001394393267) (lf 114359142055956) (lf 138001394393267) (lf 138001394393267)) (lf 1990891) (lf 3350935)) (node (node (lf 103914654638229) (lf 9297996768450533867548) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 127557308317776) (lf 1630403) (lf 1630403)) (lf 13429734148749317144620) (lf 3260741))) (node (node (node (lf 10134560903) (lf 963877532305375248) (lf 10134560903) (lf 10134560903)) (node (lf 90068884478223274941366282) (lf 927837185984856110) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1513262256791076880) (lf 16980549861)) (node (node (lf 11745222791) (lf 1008906383028650038) (lf 11745222791) (lf 11745222791)) (node (lf 33538930286613) (lf 131956428636256) (lf 33538930286613) (lf 33538930286613)) (lf 990912328639266970) (lf 141304224653501)) (node (node (lf 12416376981) (lf 837748699420852240) (lf 12416376981) (lf 12416376981)) (node (lf 68723839311931) (lf 115460130095146) (lf 68723839311931) (lf 68723839311931)) (lf 16443547845) (lf 3391763)) (node (node (lf 188431) (lf 7084324435803647606824) (lf 188431) (lf 188431)) (node (lf 1035945575865442498) (lf 6936804525309719674918) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 15906676909) (lf 3227987))) (node (node (node (lf 756683911430455428) (lf 1008913529384468508) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1417261) (lf 12482723892) (lf 1417261) (lf 1417261)) (lf 14698602707) (lf 16577781943)) (node (node (lf 936828446616682632) (lf 1135012670153392192) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107957927) (lf 108861046964236) (lf 101717107957927) (lf 101717107957927)) (lf 16980386013) (lf 1720445434587955310)) (node (node (lf 3959644179) (lf 123154966773776) (lf 3959644179) (lf 3959644179)) (node (lf 68723570745373) (lf 111062620389426) (lf 68723570745373) (lf 68723570745373)) (lf 1908841) (lf 3326247)) (node (node (lf 1319069) (lf 100066832859176) (lf 1319069) (lf 1319069)) (node (lf 14027415749) (lf 107764488110136) (lf 14027415749) (lf 14027415749)) (lf 16040714415) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3539315) (lf 1204357) (lf 1204357)) (node (lf 96218610196615) (lf 11543150636) (lf 96218610196615) (lf 96218610196615)) (node (lf 1062970472298791108) (lf 134154378182736) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 1153054011731804368)) (node (node (lf 9887652997286160605194) (lf 1135001675037114412) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 131403384971431) (lf 9298023804341949300790) (lf 131403384971431) (lf 131403384971431)) (lf 134154513055892) (lf 8255135803)) (node (node (lf 7748434236364146507923) (lf 1080981571400237142) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526441) (lf 108861583835156) (lf 12953526441) (lf 12953526441)) (lf 942187) (lf 2105569)) (node (node (lf 85837127537679366701088780) (lf 864776894657495068) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1441222253865271328) (lf 111063962566726) (lf 1441222253865271328) (lf 1441222253865271328)) (lf 15906726091) (lf 3522875))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 10920940896786378440712) (lf 123156845821996) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 114912858267791) (lf 7748569363040101335100) (lf 114912858267791) (lf 114912858267791)) (lf 9224480056519836713138)) (node (node (lf 11611119757) (lf 138546787024931) (lf 11611119757) (lf 11611119757)) (node (lf 133603213598867) (lf 9298140903429819285568) (lf 133603213598867) (lf 133603213598867)) (lf 51133398278219) (lf 114852675792889672658288700)) (node (node (lf 3691175955) (lf 7600815242275805528080) (lf 3691175955) (lf 3691175955)) (node (lf 102816351084699) (lf 7305757411287486660628) (lf 102816351084699) (lf 102816351084699)) (lf 8929278100447367282850) (lf 3293449)) (node (node (lf 121506572181645) (lf 9298023790048298139676) (lf 121506572181645) (lf 121506572181645)) (node (lf 178125514752004) (lf 129756465823826) (lf 178125514752004) (lf 178125514752004)) (lf 139104396091627) (lf 3211591))) (node (node (node (lf 13355835527) (lf 756694358065217564) (lf 13355835527) (lf 13355835527)) (node (lf 129204361732267) (lf 102266258800686) (lf 129204361732267) (lf 129204361732267)) (lf 14027448465) (lf 2023543)) (node (node (lf 1187857) (lf 1135014320695902262) (lf 1187857) (lf 1187857)) (node (lf 11363464596172608782356) (lf 1114120) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1810525) (lf 139104664395965)) (node (node (lf 12416360585) (lf 981863889644191760) (lf 12416360585) (lf 12416360585)) (node (lf 33539064438813) (lf 1605700) (lf 33539064438813) (lf 33539064438813)) (lf 7047274535) (lf 3326229)) (node (node (lf 1319055) (lf 8264916056523206393896) (lf 1319055) (lf 1319055)) (node (lf 8486466157489704943750) (lf 111062083518506) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 7584211023) (lf 3211609))) (node (node (node (lf 9597722763) (lf 92369915904040) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723149) (lf 1008911876090232884) (lf 59927477723149) (lf 59927477723149)) (lf 14698569875) (lf 16577798329)) (node (node (lf 1204243) (lf 15033983072) (lf 1204243) (lf 1204243)) (node (lf 828762948696850582) (lf 120955675049996) (lf 828762948696850582) (lf 828762948696850582)) (lf 139103322218653) (lf 2056439)) (node (node (lf 12550643867) (lf 756690502795198492) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021037) (lf 134152364916786) (lf 139100906021037) (lf 139100906021037)) (lf 16175145191) (lf 3309867)) (node (node (lf 1319057) (lf 119858042454056) (lf 1319057) (lf 1319057)) (node (lf 14832722117) (lf 107764756545596) (lf 14832722117) (lf 14832722117)) (lf 111225898279995991999184976) (lf 3309923)))) (node (node (node (node (lf 1335431) (lf 3309941) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 1080958476085526572) (lf 127005875364007) (lf 127005875364007)) (node (lf 1062970471896088716) (lf 129757942218856) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 7852679219)) (node (node (lf 95117487743115) (lf 100066497314868) (lf 95117487743115) (lf 95117487743115)) (node (lf 130853629149350) (lf 138550679928886) (lf 130853629149350) (lf 130853629149350)) (lf 5839151175) (lf 16980598971)) (node (node (lf 1243022086335799314) (lf 1080987066810892384) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 33539064422427) (lf 134150351650836) (lf 33539064422427) (lf 33539064422427)) (lf 1925349) (lf 17248821441)) (node (node (lf 85837127663781805736230924) (lf 1008892084880834588) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 140750441906336) (lf 129755660517446) (lf 140750441906336) (lf 140750441906336)) (lf 16846250187) (lf 3440961))) (node (node (node (lf 13221601413) (lf 756694357259911184) (lf 13221601413) (lf 13221601413)) (node (lf 128105521160329) (lf 8855364991469339918380) (lf 128105521160329) (lf 128105521160329)) (lf 1071971074416656526) (lf 1675407238955417700)) (node (node (lf 5301739535) (lf 837769597188259894) (lf 5301739535) (lf 5301739535)) (node (lf 1089973376418857106) (lf 123159127523406) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 121510733439179) (lf 139105067245805)) (node (node (lf 1499287) (lf 774698304234946576) (lf 1499287) (lf 1499287)) (node (lf 1126003273486450858) (lf 111061815083046) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 7852630117) (lf 3244301)) (node (node (lf 8117288054694580748428) (lf 131951865233436) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1876165) (lf 134155988795496) (lf 1876165) (lf 1876165)) (lf 15906726061) (lf 3195211))) (node (node (node (lf 7305658333200028598407) (lf 819744752848519196) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 119858445107246) (lf 102816082649227) (lf 102816082649227)) (lf 15101206673) (lf 7986667575)) (node (node (lf 10035389081661512728584) (lf 1008908582051905594) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772796967) (lf 103363220307976) (lf 31339772796967) (lf 31339772796967)) (lf 68725987057693) (lf 9445872513900345000124)) (node (node (lf 101165808402580) (lf 100065222246416) (lf 101165808402580) (lf 101165808402580)) (node (lf 35738221977629) (lf 1720402) (lf 35738221977629) (lf 35738221977629)) (lf 15638257863) (lf 3522845)) (node (node (lf 87971266216078) (lf 95668786282536) (lf 87971266216078) (lf 87971266216078)) (node (lf 12175328519691862294538) (lf 129753781469226) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16175194347) (lf 3490139))) (node (node (node (lf 11476787339) (lf 11275624488) (lf 11476787339) (lf 11476787339)) (node (lf 130304812884109) (lf 14362001460) (lf 130304812884109) (lf 130304812884109)) (lf 16443482323) (lf 17248886969)) (node (node (lf 5570256915) (lf 16107724912) (lf 5570256915) (lf 5570256915)) (node (lf 1107986125593821334) (lf 101164465455116) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 16980353181) (lf 2105473)) (node (node (lf 12550627467) (lf 774704901304713244) (lf 12550627467) (lf 12550627467)) (node (lf 139101174472861) (lf 129754720993336) (lf 139101174472861) (lf 139101174472861)) (lf 132506789388457) (lf 3522863)) (node (node (lf 15100813457) (lf 8265069178910537269288) (lf 15100813457) (lf 15100813457)) (node (lf 14832722061) (lf 120958896275516) (lf 14832722061) (lf 14832722061)) (lf 13577380161132323209296) (lf 3309929))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 1368227) (lf 7084333445201925619756) (lf 1368227) (lf 1368227)) (node (lf 15906611409) (lf 115461874925636) (lf 15906611409) (lf 15906611409)) (lf 141303419347177)) (node (node (lf 7453250302387237781643) (lf 1134999476013858856) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 129754989961356) (lf 1008919572671742004) (lf 129754989961356) (lf 129754989961356)) (lf 16443482309) (lf 140753999036600)) (node (node (lf 12013707411) (lf 981897981551394894) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 129751768203276) (lf 35737953542185) (lf 35737953542185)) (lf 123709823778976) (lf 8657969217)) (node (node (lf 33537051025421) (lf 9297933718055750565916) (lf 33537051025421) (lf 33537051025421)) (node (lf 1135011022429847708) (lf 129754989428796) (lf 1135011022429847708) (lf 1135011022429847708)) (lf 7315742795) (lf 3424567))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 8486322024707295297670) (lf 102266124582956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535523139599) (lf 9002839868166017318962) (lf 44535523139599) (lf 44535523139599)) (lf 16443662547)) (node (node (lf 95117487743109) (lf 548916) (lf 95117487743109) (lf 95117487743109)) (node (lf 32439284441139) (lf 131953878499386) (lf 32439284441139) (lf 32439284441139)) (lf 135804116066455) (lf 16846119099)) (node (node (lf 1220755) (lf 85771570872336) (lf 1220755) (lf 1220755)) (node (lf 11585104750433446215706) (lf 107762072190996) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 1990887) (lf 3285391)) (node (node (lf 121506572230797) (lf 9297978754052024352796) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 134153975529546) (lf 614467) (lf 614467)) (lf 68727060930661) (lf 3178821))) (node (node (node (lf 4764803079) (lf 837759150552727568) (lf 4764803079) (lf 4764803079)) (node (lf 127555698237576) (lf 9298167914032467279916) (lf 127555698237576) (lf 127555698237576)) (lf 53331750412305) (lf 16980549875)) (node (node (lf 13892722831) (lf 963877534855512118) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834773) (lf 123159932829786) (lf 33538661834773) (lf 33538661834773)) (lf 120410684874907) (lf 141304224719085)) (node (node (lf 14429642887) (lf 8855211853688846254096) (lf 14429642887) (lf 14429642887)) (node (lf 35738222026805) (lf 1392682) (lf 35738222026805) (lf 35738222026805)) (lf 15638241477) (lf 3457297)) (node (node (lf 270363) (lf 774711498374479912) (lf 270363) (lf 270363)) (node (lf 127008023109831) (lf 108862791794726) (lf 127008023109831) (lf 127008023109831)) (lf 16175177901) (lf 3211601))) (node (node (node (lf 9731907717) (lf 927848736091652124) (lf 9731907717) (lf 9731907717)) (node (lf 8633859947400709554314) (lf 12214255668) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 12470404365078690807826) (lf 16577880279)) (node (node (lf 114908697043081) (lf 13087801408) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633258007) (lf 97865930522636) (lf 65424633258007) (lf 65424633258007)) (lf 16980353243) (lf 1056879)) (node (node (lf 1946378251) (lf 113259361976336) (lf 1946378251) (lf 1946378251)) (node (lf 33538661785629) (lf 101167015591986) (lf 33538661785629) (lf 33538661785629)) (lf 16577781927) (lf 3162407)) (node (node (lf 4362346513) (lf 1008898681950601256) (lf 4362346513) (lf 4362346513)) (node (lf 14698504331) (lf 114361155321906) (lf 14698504331) (lf 14698504331)) (lf 16040943791) (lf 3473761)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 819749693805723692) (lf 30239724216359) (lf 30239724216359)) (node (lf 14832672909) (lf 120959835799626) (lf 14832672909) (lf 14832672909)) (lf 1153054011731837160)) (node (node (lf 24740957921293) (lf 864785697394393132) (lf 24740957921293) (lf 24740957921293)) (node (lf 1360147563759878158) (lf 1080987063388209204) (lf 1360147563759878158) (lf 1360147563759878158)) (lf 134155184259268) (lf 8389615707)) (node (node (lf 12013756563) (lf 1135020368882270286) (lf 12013756563) (lf 12013756563)) (node (lf 12416639145) (lf 1212436) (lf 12416639145) (lf 12416639145)) (lf 876645) (lf 17249050849)) (node (node (lf 51131384569877) (lf 8264925057125391384604) (lf 51131384569877) (lf 51131384569877)) (node (lf 1441222253865304120) (lf 127556503011396) (lf 1441222253865304120) (lf 1441222253865304120)) (lf 7181262891) (lf 3391803))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241161) (lf 9298023798844391161900) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920481182758518798) (lf 7748524327043827548220) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16846315731)) (node (node (lf 11611021453) (lf 123156241842228) (lf 11611021453) (lf 11611021453)) (node (lf 102816619585683) (lf 123158187999296) (lf 102816619585683) (lf 102816619585683)) (lf 1108003719927611542) (lf 68727329366077)) (node (node (lf 1220741) (lf 6346436645261274316816) (lf 1220741) (lf 1220741)) (node (lf 103916399583387) (lf 115458653700116) (lf 103916399583387) (lf 103916399583387)) (lf 1925283) (lf 3178761)) (node (node (lf 121506840682645) (lf 105563585773596) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 129756331606096) (lf 1663171) (lf 1663171)) (lf 13429788193594314407980) (lf 3293509))) (node (node (node (lf 11208302727) (lf 1008895936393117712) (lf 11208302727) (lf 11208302727)) (node (lf 90068884532266470469812234) (lf 981880382318608430) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 1513271052884099088) (lf 2072821)) (node (node (lf 13892706439) (lf 1008913531129298998) (lf 13892706439) (lf 13892706439)) (node (lf 64325524332597) (lf 138553498501216) (lf 64325524332597) (lf 64325524332597)) (lf 1126020867820241050) (lf 141304224522429)) (node (node (lf 12416376969) (lf 864770297587728400) (lf 12416376969) (lf 12416376969)) (node (lf 33539064504365) (lf 1458226) (lf 33539064504365) (lf 33539064504365)) (lf 1099008067021611204) (lf 3178773)) (node (node (lf 1288047087359016974) (lf 94569274638376) (lf 1288047087359016974) (lf 1288047087359016974)) (node (lf 963883583311200390) (lf 101166478721066) (lf 963883583311200390) (lf 963883583311200390)) (lf 16980484269) (lf 3277139))) (node (node (node (lf 2885787659) (lf 1134996726765027356) (lf 2885787659) (lf 2885787659)) (node (lf 33538124898317) (lf 1135009369000722484) (lf 33538124898317) (lf 33538124898317)) (lf 16309215443) (lf 16577650871)) (node (node (lf 936836693155233932) (lf 13826023502) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 101717107859607) (lf 111060070252556) (lf 101717107859607) (lf 101717107859607)) (lf 15101304989) (lf 2105595)) (node (node (lf 6107389979) (lf 131951059927056) (lf 6107389979) (lf 6107389979)) (node (lf 106115557187757) (lf 114361155321906) (lf 106115557187757) (lf 106115557187757)) (lf 62129454243881) (lf 3424553)) (node (node (lf 10805813393) (lf 105564391079976) (lf 10805813393) (lf 10805813393)) (node (lf 14832771275) (lf 114361557975096) (lf 14832771275) (lf 14832771275)) (lf 8855513644349823500462) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3178869) (lf 1335429) (lf 1335429)) (node (lf 127005338443943) (lf 927836086473228332) (lf 127005338443943) (lf 127005338443943)) (node (lf 990906280788394124) (lf 129756465823826) (lf 990906280788394124) (lf 990906280788394124)) (lf 1153054011597586640)) (node (node (lf 9887652997285959254020) (lf 11678277678) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 131403384971407) (lf 113261912113206) (lf 131403384971407) (lf 131403384971407)) (lf 1098999269451923604) (lf 16980599027)) (node (node (lf 1220629) (lf 1135024766928781398) (lf 1220629) (lf 1220629)) (node (lf 1581241) (lf 111060607123476) (lf 1581241) (lf 1581241)) (lf 876579) (lf 2105537)) (node (node (lf 85837127663781805736280084) (lf 10469408796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 141300197728441) (lf 114362497499206) (lf 141300197728441) (lf 141300197728441)) (lf 15906726059) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 101716168335497) (lf 131952938975276) (lf 101716168335497) (lf 101716168335497)) (node (lf 113813078204559) (lf 8707809062073997606972) (lf 113813078204559) (lf 113813078204559)) (lf 2007157)) (node (node (lf 6346382602072256233604) (lf 138549404860468) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 837769598262853778) (lf 9298239982621621616704) (lf 837769598262853778) (lf 837769598262853778)) (lf 67626072694859) (lf 114852675792889672121417788)) (node (node (lf 5838921751) (lf 8264898028930557345808) (lf 5838921751) (lf 5838921751)) (node (lf 138001260109979) (lf 1359910) (lf 138001260109979) (lf 138001260109979)) (lf 7315726437) (lf 3326217)) (node (node (lf 121508719730837) (lf 113260167282716) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459221259480481796) (lf 134154512400466) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16175177963) (lf 3260743))) (node (node (node (lf 11208417415) (lf 774708756574732316) (lf 11208417415) (lf 11208417415)) (node (lf 102815948431499) (lf 105564793733166) (lf 102815948431499) (lf 102815948431499)) (lf 132506252353743) (lf 7986896983)) (node (node (lf 44531361882121) (lf 864793393975787578) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716799950966136882) (lf 103363220307976) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 68725987057755) (lf 139104127525053)) (node (node (lf 12416458889) (lf 1008885487811067920) (lf 12416458889) (lf 12416458889)) (node (lf 68723570860077) (lf 1622086) (lf 68723570860077) (lf 68723570860077)) (lf 6912794663) (lf 3375389)) (node (node (lf 1269911) (lf 8855211866882985787432) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 114360618450986) (lf 1663051) (lf 1663051)) (lf 7584210991) (lf 3277145))) (node (node (node (lf 10403029131) (lf 819747502097350696) (lf 10403029131) (lf 10403029131)) (node (lf 103915460059277) (lf 1080969471201902644) (lf 103915460059277) (lf 103915460059277)) (lf 16309182611) (lf 17248985321)) (node (node (lf 1812111379) (lf 16107044899) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685277862) (lf 129751768203276) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 2072797) (lf 2056431)) (node (node (lf 14698127515) (lf 7084306414808068325404) (lf 14698127515) (lf 14698127515)) (node (lf 139100906021021) (lf 103366441533496) (lf 139100906021021) (lf 139100906021021)) (lf 132506789404841) (lf 3326251)) (node (node (lf 1581217) (lf 123156577386536) (lf 1581217) (lf 1581217)) (node (lf 15906463941) (lf 108864268189756) (lf 15906463941) (lf 15906463941)) (lf 13577380161132323242088) (lf 3342691)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 6715398561535624495238) (lf 1135001672419278892) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1062970472298741900) (lf 6936804531906789441586) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 7718199347)) (node (node (lf 9731940491) (lf 102265520603188) (lf 9731940491) (lf 9731940491)) (node (lf 130853629149326) (lf 105565599039546) (lf 130853629149326) (lf 130853629149326)) (lf 7986667603) (lf 16846315739)) (node (node (lf 1243022085866012676) (lf 1080987068958376032) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 67624059232299) (lf 91269397528596) (lf 67624059232299) (lf 67624059232299)) (lf 1990885) (lf 3162371)) (node (node (lf 86322065875085) (lf 1080949679992504348) (lf 86322065875085) (lf 86322065875085)) (node (lf 140750441873568) (lf 134153707094086) (lf 140750441873568) (lf 140750441873568)) (lf 16846250155) (lf 3473729))) (node (node (node (lf 13221666949) (lf 774708755769425936) (lf 13221666949) (lf 13221666949)) (node (lf 101166412513416) (lf 8265105209906579554348) (lf 101166412513416) (lf 101166412513416)) (lf 1071971074416623758) (lf 1675407238955417652)) (node (node (lf 5301985295) (lf 878304194132918326) (lf 5301985295) (lf 5301985295)) (node (lf 8929061901273685835922) (lf 131955220676686) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 138003542139091) (lf 139105067245757)) (node (node (lf 1761431) (lf 7084324422609508073488) (lf 1761431) (lf 1761431)) (node (lf 1126003273486450842) (lf 114360350015526) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 7315693637) (lf 3260685)) (node (node (lf 8117414157133615939732) (lf 138548935098396) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1613957) (lf 134156257230956) (lf 1613957) (lf 1613957)) (lf 139104396091621) (lf 3244363))) (node (node (node (lf 1122313) (lf 878301993364799516) (lf 1122313) (lf 1122313)) (node (lf 129205167055019) (lf 123156980039726) (lf 129205167055019) (lf 129205167055019)) (lf 16174948497) (lf 2023667)) (node (node (lf 10035389081661512712200) (lf 1008913531397734458) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 31339772698647) (lf 120955406614536) (lf 31339772698647) (lf 31339772698647)) (lf 15101305051) (lf 9445872513899808129212)) (node (node (lf 101165137297544) (lf 102264245534736) (lf 101165137297544) (lf 101165137297544)) (node (lf 68723839311925) (lf 1802332) (lf 68723839311925) (lf 68723839311925)) (lf 15638257831) (lf 3359007)) (node (node (lf 1318945) (lf 837761893560385576) (lf 1318945) (lf 1318945)) (node (lf 14698537163) (lf 6936777505910978658346) (lf 14698537163) (lf 14698537163)) (lf 16175194343) (lf 3539291))) (node (node (node (lf 13624270987) (lf 981877088682983464) (lf 13624270987) (lf 13624270987)) (node (lf 103365704237196) (lf 14630469684) (lf 103365704237196) (lf 103365704237196)) (lf 14832787605) (lf 140753999134952)) (node (node (lf 5570453523) (lf 16912449571) (lf 5570453523) (lf 5570453523)) (node (lf 1515577) (lf 103363488743436) (lf 1515577) (lf 1515577)) (lf 1843297) (lf 8658067569)) (node (node (lf 14698111115) (lf 7084324429206577840156) (lf 14698111115) (lf 14698111115)) (node (lf 139100905906333) (lf 134152767569976) (lf 139100905906333) (lf 139100905906333)) (lf 15638241449) (lf 3162419)) (node (node (lf 15101075617) (lf 8855364989270316662824) (lf 15101075617) (lf 15101075617)) (node (lf 15906463885) (lf 127555966140476) (lf 15906463885) (lf 15906463885)) (lf 13577380161132188991568) (lf 3178861))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 95669054717996) (lf 1400995) (lf 1400995)) (node (lf 14832771213) (lf 120959433146436) (lf 14832771213) (lf 14832771213)) (lf 132507057856721)) (node (node (lf 1155085) (lf 94568939159596) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 1080977167783411764) (lf 1433647) (lf 1433647)) (lf 14832672917) (lf 140753864818872)) (node (node (lf 14161191059) (lf 1008919577168183374) (lf 14161191059) (lf 14161191059)) (node (lf 1405154423445291048) (lf 6789203536828359393292) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 140752589652128) (lf 8657838145)) (node (node (lf 51129237069837) (lf 783712100559470620) (lf 51129237069837) (lf 51129237069837)) (node (lf 1135012671898615964) (lf 134153036005436) (lf 1135012671898615964) (lf 1135012671898615964)) (lf 7315742763) (lf 3506487))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 1384489) (lf 9297996777246626889772) (lf 1384489) (lf 1384489)) (node (lf 43435743043599) (lf 7305793462074738245692) (lf 43435743043599) (lf 43435743043599)) (lf 16443662515)) (node (node (lf 9731940485) (lf 1597492) (lf 9731940485) (lf 9731940485)) (node (lf 63225878437907) (lf 138550948364346) (lf 63225878437907) (lf 63225878437907)) (lf 135254360342726) (lf 9298289549712696230074)) (node (node (lf 10537312403) (lf 8264843985735028801552) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648939) (lf 108861583835156) (lf 103916399648939) (lf 103916399648939)) (lf 1892547) (lf 3293443)) (node (node (lf 121508719730843) (lf 7084387479601361141788) (lf 121508719730843) (lf 121508719730843)) (node (lf 680003) (lf 115462680232016) (lf 680003) (lf 680003)) (lf 68727060930605) (lf 3195205))) (node (node (node (lf 4765048839) (lf 13087408144) (lf 4765048839) (lf 4765048839)) (node (lf 1400875) (lf 864786790262145070) (lf 1400875) (lf 1400875)) (lf 62127843434513) (lf 2007283)) (node (node (lf 11745222795) (lf 981884785264377910) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299827) (lf 131956025983066) (lf 64325524299827) (lf 64325524299827)) (lf 138003407790235) (lf 141304224719037)) (node (node (lf 14429905047) (lf 783705503489703952) (lf 14429905047) (lf 14429905047)) (node (lf 35738222026797) (lf 103365502009386) (lf 35738222026797) (lf 35738222026797)) (lf 16443613413) (lf 3490065)) (node (node (lf 270351) (lf 6715389554328785485864) (lf 270351) (lf 270351)) (node (lf 118211393151111) (lf 115459861659686) (lf 118211393151111) (lf 118211393151111)) (lf 16980484325) (lf 3244369))) (node (node (node (lf 11342520453) (lf 963877533110681628) (lf 11342520453) (lf 11342520453)) (node (lf 8633913990596238000266) (lf 1135007169977434164) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 12470512451469747699730) (lf 16577880247)) (node (node (lf 114909770817673) (lf 981890282822516800) (lf 114909770817673) (lf 114909770817673)) (node (lf 11437512781245968695318) (lf 103363488743436) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 14832853149) (lf 1007735)) (node (node (lf 3959660571) (lf 117657408552976) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810925) (lf 103366038880306) (lf 68723570810925) (lf 68723570810925)) (lf 15503777959) (lf 3211559)) (node (node (lf 6509830161) (lf 1080956277062271016) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 134152364916786) (lf 129207314800843) (lf 129207314800843)) (lf 16040911055) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 837764092583641132) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906414733) (lf 120960238452816) (lf 15906414733) (lf 15906414733)) (lf 1085498367919587536)) (node (node (lf 9887580933094851559428) (lf 11544059948) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1360147563759845390) (lf 1135030259721961524) (lf 1360147563759845390) (lf 1360147563759845390)) (lf 120960373522580) (lf 8389615675)) (node (node (lf 14161240211) (lf 981902379597906006) (lf 14161240211) (lf 14161240211)) (node (lf 12416639145) (lf 97866467393556) (lf 12416639145) (lf 12416639145)) (lf 942181) (lf 17249050817)) (node (node (lf 51131384569869) (lf 819740897712701468) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664571351072) (lf 129755526299716) (lf 11806492703664571351072) (lf 11806492703664571351072)) (lf 16040960235) (lf 3440955))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 57728185999369) (lf 113261241024556) (lf 57728185999369) (lf 57728185999369)) (node (lf 114912858300615) (lf 9002902924058358759484) (lf 114912858300615) (lf 114912858300615)) (lf 16846315699)) (node (node (lf 10537246853) (lf 123158389325876) (lf 10537246853) (lf 10537246853)) (node (lf 133603213631667) (lf 131954281152576) (lf 133603213631667) (lf 133603213631667)) (lf 2818134) (lf 68726792364093)) (node (node (lf 10537312389) (lf 756683905725431824) (lf 10537312389) (lf 10537312389)) (node (lf 138001394393259) (lf 120956211920916) (lf 138001394393259) (lf 138001394393259)) (lf 1990851) (lf 3211529)) (node (node (lf 103914654638221) (lf 8043645193033766928412) (lf 103914654638221) (lf 103914654638221)) (node (lf 1728707) (lf 134154378182736) (lf 1728707) (lf 1728707)) (lf 13429788191944845590572) (lf 3342661))) (node (node (node (lf 13355786375) (lf 1008913528579162128) (lf 13355786375) (lf 13355786375)) (node (lf 102816082665643) (lf 1135002771930906670) (lf 102816082665643) (lf 102816082665643)) (lf 15101206735) (lf 2007269)) (node (node (lf 13892968591) (lf 1080963977066709046) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864341) (lf 138554572243056) (lf 64325255864341) (lf 64325255864341)) (lf 1126020867820175514) (lf 139104664527069)) (node (node (lf 10805747849) (lf 9664102416) (lf 10805747849) (lf 10805747849)) (node (lf 33539064504349) (lf 1507384) (lf 33539064504349) (lf 33539064504349)) (lf 1892455) (lf 3277077)) (node (node (lf 1319067) (lf 7600833269868454576168) (lf 1319067) (lf 1319067)) (node (lf 1035941177349128326) (lf 103365502009386) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 9298240007368016167084) (lf 3342675))) (node (node (node (lf 5033271307) (lf 1135014318951071772) (lf 5033271307) (lf 5033271307)) (node (lf 59927477723179) (lf 12885426228) (lf 59927477723179) (lf 59927477723179)) (lf 14430134419) (lf 16577896681)) (node (node (lf 936836693155233928) (lf 14362894422) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 135802102669479) (lf 114358605185036) (lf 135802102669479) (lf 135802102669479)) (lf 16980386013) (lf 2105591)) (node (node (lf 10537361555) (lf 138548129792016) (lf 10537361555) (lf 10537361555)) (node (lf 106115557187741) (lf 115460666966066) (lf 106115557187741) (lf 106115557187741)) (lf 1621357445551800420) (lf 3162411)) (node (node (lf 12953329821) (lf 9298023796645367906344) (lf 12953329821) (lf 12953329821)) (node (lf 15906513099) (lf 129754720993336) (lf 15906513099) (lf 15906513099)) (lf 1974385) (lf 3228003)))) (node (node (node (node (lf 1138823) (lf 3228021) (lf 1138823) (lf 1138823)) (node (lf 100616656707719) (lf 981879282806980652) (lf 100616656707719) (lf 100616656707719)) (node (lf 1062963874826322060) (lf 127558113624156) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 1990771)) (node (node (lf 9887652997286160605188) (lf 13087653934) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 131403384938639) (lf 123157516910646) (lf 131403384938639) (lf 131403384938639)) (lf 134155184144532) (lf 16980599019)) (node (node (lf 29139004465157) (lf 1008926176385433690) (lf 29139004465157) (lf 29139004465157)) (node (lf 1515689) (lf 114359142055956) (lf 1515689) (lf 1515689)) (lf 106994141370981130044981282) (lf 17248952545)) (node (node (lf 85837127663781805736280076) (lf 927827290380206108) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 106115490054304) (lf 115462009143366) (lf 106115490054304) (lf 106115490054304)) (lf 16040943819) (lf 3375425))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 128105521160359) (lf 138550008840236) (lf 128105521160359) (lf 128105521160359)) (lf 1071971074416656582) (lf 68727329415221)) (node (node (lf 1171471) (lf 138546787147828) (lf 1171471) (lf 1171471)) (node (lf 1089973376620322978) (lf 117661569302606) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 12765696388745191374874) (lf 114852565098911132447113276)) (node (node (lf 1237139) (lf 8855193839290336739344) (lf 1237139) (lf 1237139)) (node (lf 138001260044443) (lf 103365233573926) (lf 138001260044443) (lf 138001260044443)) (lf 7852597349) (lf 3178765)) (node (node (lf 121508719730829) (lf 119857237147676) (lf 121508719730829) (lf 121508719730829)) (node (lf 1459221259480481796) (lf 134155183489116) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 16980484331) (lf 3293511))) (node (node (node (lf 13355901063) (lf 89620667072540) (lf 13355901063) (lf 13355901063)) (node (lf 129205167038635) (lf 113261375242286) (lf 129205167038635) (lf 129205167038635)) (lf 132505178595473) (lf 7986896951)) (node (node (lf 10035389073414974177288) (lf 12483584058) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93091568025198314593337364) (lf 107761266884616) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 53332555816989) (lf 9445872513900345131228)) (node (node (lf 828750302433935496) (lf 1080943082922737680) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 68723570860061) (lf 1654858) (lf 68723570860061) (lf 68723570860061)) (lf 16040927463) (lf 3391773)) (node (node (lf 1269903) (lf 9297933724652820332584) (lf 1269903) (lf 1269903)) (node (lf 12175256455500754599946) (lf 115460130095146) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 7449927727) (lf 3359067))) (node (node (node (lf 11476770955) (lf 837761900606865448) (lf 11476770955) (lf 11476770955)) (node (lf 130304812884139) (lf 1135012667535654964) (lf 130304812884139) (lf 130304812884139)) (lf 8929206034056095482002) (lf 17248985273)) (node (node (lf 3422724115) (lf 16107462768) (lf 3422724115) (lf 3422724115)) (node (lf 1107986675685277846) (lf 134149814779916) (lf 1107986675685277846) (lf 1107986675685277846)) (lf 1810589) (lf 2023663)) (node (node (lf 12550627475) (lf 92369446043676) (lf 12550627475) (lf 12550627475)) (node (lf 106115557073053) (lf 107764488110136) (lf 106115557073053) (lf 106115557073053)) (lf 15638257833) (lf 3359023)) (node (node (lf 1843361) (lf 131952670539816) (lf 1843361) (lf 1843361)) (node (lf 13624713357) (lf 111063291478076) (lf 13624713357) (lf 13624713357)) (lf 13577312605488510992464) (lf 3178857)))) (node (node (node (node (lf 1335443) (lf 3449251) (lf 1335443) (lf 1335443)) (node (lf 8486322024707362447522) (lf 7084369473998944649260) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1695823) (lf 7231952437086679138354) (lf 1695823) (lf 1695823)) (lf 111830139851395719213236274)) (node (node (lf 95118293049483) (lf 105564055535668) (lf 95118293049483) (lf 95118293049483)) (node (lf 130853629116558) (lf 9298023806540972556346) (lf 130853629116558) (lf 130853629116558)) (lf 5839151127) (lf 16846315707)) (node (node (lf 10182836931262867980292) (lf 1135030264486920288) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 32439015923739) (lf 93468420816916) (lf 32439015923739) (lf 32439015923739)) (lf 1876163) (lf 3187075)) (node (node (lf 103914386186389) (lf 1134992876326256668) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 115462277578826) (lf 1597507) (lf 1597507)) (lf 15772246187) (lf 3506497))) (node (node (node (lf 1105927) (lf 89619861766160) (lf 1105927) (lf 1105927)) (node (lf 127555698237606) (lf 8265123224305089069100) (lf 127555698237606) (lf 127555698237606)) (lf 1071970524325265550) (lf 1675403390463279156)) (node (node (lf 9731956875) (lf 864791194952532022) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286643) (lf 138552290541646) (lf 33538930286643) (lf 33538930286643)) (lf 121510733439131) (lf 139105067180253)) (node (node (lf 12282159251) (lf 94567664025616) (lf 12282159251) (lf 12282159251)) (node (lf 1126003273486385306) (lf 115459861659686) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 7852564549) (lf 3293453)) (node (node (lf 8117414157133615939724) (lf 8855446047466539712540) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 47834057990151) (lf 6936741474914936373286) (lf 47834057990151) (lf 47834057990151)) (lf 16175177957) (lf 3293515))) (node (node (node (lf 1188972292462395396) (lf 837759151358033948) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 129205167022219) (lf 138550143057966) (lf 129205167022219) (lf 129205167022219)) (lf 132506252353681) (lf 2023655)) (node (node (lf 79724190736521) (lf 1080966176089964602) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508519) (lf 81373255860236) (lf 65424767508519) (lf 65424767508519)) (lf 1810651) (lf 9335178535360133824700)) (node (node (lf 101165808402568) (lf 105562780467216) (lf 101165808402568) (lf 101165808402568)) (node (lf 35738221912093) (lf 1900648) (lf 35738221912093) (lf 35738221912093)) (lf 16040911047) (lf 3408159)) (node (node (lf 2214830097) (lf 864783491727261736) (lf 2214830097) (lf 2214830097)) (node (lf 15772278987) (lf 6936804527508742930474) (lf 15772278987) (lf 15772278987)) (lf 16175194319) (lf 3318163))) (node (node (node (lf 11476885643) (lf 1008898686447255592) (lf 11476885643) (lf 11476885643)) (node (lf 129754989961386) (lf 15033172020) (lf 129754989961386) (lf 129754989961386)) (lf 16443400389) (lf 1153056760913526968)) (node (node (lf 82814444134824463330082835) (lf 16912449603) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953558581) (lf 107761535320076) (lf 35737953558581) (lf 35737953558581)) (lf 6510321745) (lf 8658067553)) (node (node (lf 14698373275) (lf 94568469331996) (lf 14698373275) (lf 14698373275)) (node (lf 864795044787617948) (lf 108864268189756) (lf 864795044787617948) (lf 864795044787617948)) (lf 16175145129) (lf 3424565)) (node (node (lf 319523) (lf 8855446054063609479208) (lf 319523) (lf 319523)) (node (lf 14832771269) (lf 134153036005436) (lf 14832771269) (lf 14832771269)) (lf 132507192107241) (lf 3244397))))) (node (node (node (node (node (lf 548869) (lf 3408241) (lf 548869) (lf 548869)) (node (lf 1466531) (lf 8264925065921484406828) (lf 1466531) (lf 1466531)) (node (lf 15906513037) (lf 129755660517446) (lf 15906513037) (lf 15906513037)) (lf 141303419347153)) (node (node (lf 15944059559947) (lf 819749701120606252) (lf 15944059559947) (lf 15944059559947)) (node (lf 25841409253391) (lf 1135020364117164084) (lf 25841409253391) (lf 25841409253391)) (lf 16443482261) (lf 2056315)) (node (node (lf 12013723795) (lf 1008919579315667022) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 7305757406889440149516) (lf 12953526455) (lf 12953526455)) (lf 1153045214430625952) (lf 2105597)) (node (node (lf 33537050976269) (lf 7084333436405832597532) (lf 33537050976269) (lf 33537050976269)) (node (lf 1581121) (lf 108864805060676) (lf 1581121) (lf 1581121)) (lf 7449960523) (lf 3178809))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 105564659515436) (lf 31338833174537) (lf 31338833174537)) (node (lf 12322785372643846045710) (lf 7748515319844572790844) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 16577880275)) (node (node (lf 95118293082253) (lf 113262784528436) (lf 95118293082253) (lf 95118293082253)) (node (lf 92487031301390908245950482) (lf 113262583201856) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 135254360342678) (lf 2072701)) (node (node (lf 10537312389) (lf 8855139796094808195088) (lf 10537312389) (lf 10537312389)) (node (lf 103916399648923) (lf 111060607123476) (lf 103916399648923) (lf 103916399648923)) (lf 1892515) (lf 3318163)) (node (node (lf 88521223348365) (lf 102265050841116) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 120960238452816) (lf 1614019) (lf 1614019)) (lf 13429788193594314408036) (lf 3227973))) (node (node (node (lf 9597689991) (lf 927831143100301328) (lf 9597689991) (lf 9597689991)) (node (lf 32438747504683) (lf 11677368366) (lf 32438747504683) (lf 32438747504683)) (lf 62128917192721) (lf 16980549875)) (node (node (lf 13892706443) (lf 981891933365026870) (lf 13892706443) (lf 13892706443)) (node (lf 64324987412501) (lf 138553095848026) (lf 64324987412501) (lf 64324987412501)) (lf 1126020867820241098) (lf 141304224653533)) (node (node (lf 10134659209) (lf 95667175669776) (lf 10134659209) (lf 10134659209)) (node (lf 35738222026781) (lf 108863060230186) (lf 35738222026781) (lf 35738222026781)) (lf 15906676933) (lf 3522833)) (node (node (lf 221199) (lf 6862963506918730334248) (lf 221199) (lf 221199)) (node (lf 127007486173319) (lf 120957419880486) (lf 127007486173319) (lf 127007486173319)) (lf 139104127590573) (lf 3162451))) (node (node (node (lf 11342585993) (lf 981891931620196380) (lf 11342585993) (lf 11342585993)) (node (lf 8633913991695749628042) (lf 864793387331960884) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 12470512453668770955282) (lf 16577781975)) (node (node (lf 720655664502898824) (lf 1080969474624847936) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 11437512781245968597014) (lf 107761535320076) (lf 11437512781245968597014) (lf 11437512781245968597014)) (lf 1843421) (lf 1007727)) (node (node (lf 6107144219) (lf 119856431841296) (lf 6107144219) (lf 6107144219)) (node (lf 68723570810909) (lf 108863597101106) (lf 68723570810909) (lf 68723570810909)) (lf 9076870068535266164902) (lf 3227943)) (node (node (lf 6510092321) (lf 1134999473396023336) (lf 6510092321) (lf 6510092321)) (node (lf 8634058124478159274122) (lf 103366441533496) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040911023) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 100617059377319) (lf 864785690750517292) (lf 100617059377319) (lf 100617059377319)) (node (lf 15906611341) (lf 129756331606096) (lf 15906611341) (lf 15906611341)) (lf 1153054011731837136)) (node (node (lf 9887652990688889487364) (lf 13087637548) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 96218744414351) (lf 1135039055815114804) (lf 96218744414351) (lf 96218744414351)) (lf 134155184259220) (lf 8255332411)) (node (node (lf 14161436819) (lf 1008923977362178134) (lf 14161436819) (lf 14161436819)) (node (lf 1515703) (lf 103364025614356) (lf 1515703) (lf 1515703)) (lf 876647) (lf 2105585)) (node (node (lf 85835946946058649289785356) (lf 837755296490618908) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1441222253865304096) (lf 134153572876356) (lf 1441222253865304096) (lf 1441222253865304096)) (lf 16846266603) (lf 3506491))) (node (node (node (lf 4630683653) (lf 3359103) (lf 4630683653) (lf 4630683653)) (node (lf 1333096278779019272) (lf 117659287601196) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 131405666967751) (lf 7748542341442337062972) (lf 131405666967751) (lf 131405666967751)) (lf 16309182643)) (node (node (lf 11610988677) (lf 131952334995508) (lf 11610988677) (lf 11610988677)) (node (lf 133602945163411) (lf 138551351017536) (lf 133602945163411) (lf 133602945163411)) (lf 2818144) (lf 114852675792889672658419804)) (node (node (lf 1237015) (lf 92368640737296) (lf 1237015) (lf 1237015)) (node (lf 138001394393243) (lf 134150351650836) (lf 138001394393243) (lf 138001394393243)) (lf 1990819) (lf 3227913)) (node (node (lf 103914386137229) (lf 8265006121918684200988) (lf 103914386137229) (lf 103914386137229)) (node (lf 178127595151426) (lf 120960372670546) (lf 178127595151426) (lf 178127595151426)) (lf 13429788193594314358828) (lf 3162439))) (node (node (node (lf 11208351879) (lf 1080953530431176720) (lf 11208351879) (lf 11208351879)) (node (lf 96218878664843) (lf 100067235512366) (lf 96218878664843) (lf 96218878664843)) (lf 16174948559) (lf 16980549861)) (node (node (lf 7600842263877932630150) (lf 1135007172595253302) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 64325524299797) (lf 76974940848136) (lf 64325524299797) (lf 64325524299797)) (lf 1126020317460381850) (lf 139104664527037)) (node (node (lf 12416458901) (lf 927820693310439440) (lf 12416458901) (lf 12416458901)) (node (lf 68723570860085) (lf 1540156) (lf 68723570860085) (lf 68723570860085)) (lf 7047274567) (lf 3293461)) (node (node (lf 1319063) (lf 8043555127638289121320) (lf 1319063) (lf 1319063)) (node (lf 1035945575395639430) (lf 108863060230186) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 1957999) (lf 3178841))) (node (node (node (lf 5033517067) (lf 774711505823563816) (lf 5033517067) (lf 5033517067)) (node (lf 59926403964941) (lf 981890277923356724) (lf 59926403964941) (lf 59926403964941)) (lf 16309248211) (lf 16577896633)) (node (node (lf 936836693155217544) (lf 14631329882) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 100617327796375) (lf 115458116829196) (lf 100617327796375) (lf 100617327796375)) (lf 15101304989) (lf 2105583)) (node (node (lf 10537361547) (lf 6346436651858344083484) (lf 10537361547) (lf 10537361547)) (node (lf 103916399599773) (lf 120958225186866) (lf 103916399599773) (lf 103916399599773)) (lf 1621353597059760168) (lf 3244331)) (node (node (lf 15100813469) (lf 113260972589096) (lf 15100813469) (lf 15100813469)) (node (lf 14027415693) (lf 134152767569976) (lf 14027415693) (lf 14027415693)) (lf 62129722695761) (lf 3260771)))) (node (node (node (node (lf 1204359) (lf 3277173) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 1008900880973856812) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472298791052) (lf 129757136912476) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 7852679251)) (node (node (lf 86321394720907) (lf 1008913530592428078) (lf 86321394720907) (lf 86321394720907)) (node (lf 96218677297294) (lf 131953610063926) (lf 96218677297294) (lf 96218677297294)) (lf 1761367) (lf 16980599003)) (node (node (lf 1243008891726479364) (lf 1135026965952036954) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1531963) (lf 115458653700116) (lf 1531963) (lf 1531963)) (lf 1892581) (lf 17248952513)) (node (node (lf 85837127663780156267462668) (lf 981870486713958428) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 140750441906360) (lf 120959567364166) (lf 140750441906360) (lf 140750441906360)) (lf 16040943787) (lf 3408193))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 128104447402121) (lf 8265069181109560524844) (lf 128104447402121) (lf 128104447402121)) (lf 936862535504150670) (lf 68727329300533)) (node (node (lf 3154255887) (lf 138551552344116) (lf 3154255887) (lf 3154255887)) (node (lf 1089971177395601554) (lf 119860592590926) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 12765696388745191309338) (lf 114852675792886373586534460)) (node (node (lf 1237127) (lf 6420241635954756255760) (lf 1237127) (lf 1237127)) (node (lf 846779546229620890) (lf 108862791794726) (lf 846779546229620890) (lf 846779546229620890)) (lf 7047258181) (lf 3195149)) (node (node (lf 6936696433977169445004) (lf 123155772080156) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1459221259480481796) (lf 129757942218856) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 139104127639725) (lf 3162443))) (node (node (node (lf 13356032135) (lf 107212853116956) (lf 13356032135) (lf 13356032135)) (node (lf 129204227498123) (lf 117659421818926) (lf 129204227498123) (lf 129204227498123)) (lf 16175079633) (lf 7986798647)) (node (node (lf 10035389081661512728588) (lf 963877535123947578) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1499191) (lf 114358336749576) (lf 1499191) (lf 1499191)) (lf 68725718605853) (lf 9445872513900345131196)) (node (node (lf 87970997764232) (lf 1134986279256490000) (lf 87970997764232) (lf 87970997764232)) (node (lf 35738221977645) (lf 1704016) (lf 35738221977645) (lf 35738221977645)) (lf 16577798375) (lf 3490077)) (node (node (lf 1237135) (lf 783718697629237288) (lf 1237135) (lf 1237135)) (node (lf 12175328513094792527882) (lf 120957688315946) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 7449731119) (lf 3391835))) (node (node (node (lf 13624254603) (lf 864783498371137576) (lf 13624254603) (lf 13624254603)) (node (lf 130303739125901) (lf 13825065012) (lf 130303739125901) (lf 130303739125901)) (lf 14832787653) (lf 16443580601)) (node (node (lf 5570207763) (lf 16107044931) (lf 5570207763) (lf 5570207763)) (node (lf 1107986675685179542) (lf 93467883945996) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 16980353181) (lf 140754267586798)) (node (node (lf 14698111123) (lf 9297915703657241051164) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472877) (lf 114361557975096) (lf 139101174472877) (lf 139101174472877)) (lf 16175145189) (lf 3506479)) (node (node (lf 12953329809) (lf 138549740404776) (lf 12953329809) (lf 12953329809)) (node (lf 15906611403) (lf 114361826410556) (lf 15906611403) (lf 15906611403)) (lf 13577380161132323242064) (lf 3211625)))) (node (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 100067101294636) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535523139655) (lf 7305739413381651562546) (lf 44535523139655) (lf 44535523139655)) (lf 16577896691)) (node (node (lf 10537246859) (lf 426019) (lf 10537246859) (lf 10537246859)) (node (lf 1071952929991475342) (lf 119859250413626) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 5839052823) (lf 16846250203)) (node (node (lf 1243022086335799300) (lf 702640710196887568) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 11584825526706189451290) (lf 101165002326036) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 1876131) (lf 3195139)) (node (node (lf 121506572230805) (lf 7084369465202851627036) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 120959835799626) (lf 565315) (lf 565315)) (lf 9224444023324234301610) (lf 3522881))) (node (node (node (lf 1543577607) (lf 107212047810576) (lf 1543577607) (lf 1543577607)) (node (lf 127554691580040) (lf 9298140892434703007788) (lf 127554691580040) (lf 127554691580040)) (lf 1712209) (lf 13724936101522781798452)) (node (node (lf 9731956871) (lf 12215148598) (lf 9731956871) (lf 9731956871)) (node (lf 31339638579221) (lf 131955757547606) (lf 31339638579221) (lf 31339638579221)) (lf 121510733373595) (lf 139105067180221)) (node (node (lf 14429642899) (lf 7600833256674315042832) (lf 14429642899) (lf 14429642899)) (node (lf 1126002723126591642) (lf 120957419880486) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15906709733) (lf 3326221)) (node (node (lf 8117414155484147122316) (lf 9298167905236374257692) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12027736546106338197510) (lf 97867675353126) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16980517101) (lf 3359055))) (node (node (node (lf 9731907719) (lf 864780749122306076) (lf 9731907719) (lf 9731907719)) (node (lf 6862972516324592599178) (lf 8265123225404600696878) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1080987069898670224) (lf 2023639)) (node (node (lf 114908697059465) (lf 1135009371618508858) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508503) (lf 91268860657676) (lf 65424767508503) (lf 65424767508503)) (lf 16980353243) (lf 9445872510601273245884)) (node (node (lf 101165808386184) (lf 8265006115321614434320) (lf 101165808386184) (lf 101165808386184)) (node (lf 68723839311917) (lf 1933420) (lf 68723839311917) (lf 68723839311917)) (lf 16040911015) (lf 3490079)) (node (node (lf 4362346525) (lf 11274715176) (lf 4362346525) (lf 4362346525)) (node (lf 13893197963) (lf 101167015591986) (lf 13893197963) (lf 13893197963)) (lf 16175194287) (lf 3375457))) (node (node (node (lf 13624369291) (lf 1008913530189774888) (lf 13624369291) (lf 13624369291)) (node (lf 129753983303820) (lf 16107044916) (lf 129753983303820) (lf 129753983303820)) (lf 14161584277) (lf 140753999134904)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (node (lf 31339772813353) (lf 114358605185036) (lf 31339772813353) (lf 31339772813353)) (lf 12987084341976316379168) (lf 8658067521)) (node (node (lf 8043618171440365453450) (lf 8043555121041219354652) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1135012671898730668) (lf 114361826410556) (lf 1135012671898730668) (lf 1135012671898730668)) (lf 1080992019110461608) (lf 3359031)) (node (node (lf 352291) (lf 783720896652492844) (lf 352291) (lf 352291)) (node (lf 15906513093) (lf 108864805060676) (lf 15906513093) (lf 15906513093)) (lf 132507192107217) (lf 3260781))))))
set_option maxRecDepth 524288 in
private def p25361 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13fc3f088270eaa05940c988250d1a1ac43ef88310f120b1c19043d587460f521ecc3a307b1119e1d284669a17080c6854d13840a344a668c56519a1338e0f28ce299631c14658476d8b161db266ac62f19a931ee1cf8c7a98ef081c63b4c9f8742327a12fc20504bd098e102826284c3081413043e787560f9a623c207188d08861018220843b080c10e42238406088a132c20504c90a3e03c828e8567081c15942b7840e0ada23ac3ad08e9086e101821a879f0ea41e742bb840e0aea15ac20705690ae610382b884cf081413343d187520f421e6c3a907990f261d483c887970ea41e54c4b8bba312a69cc3a91a7134d61878d3496070814581437983da0de20e0c20703810bae10182ea9aa7177c3084d51843608842af829a9a9f2d843548b5a8ebb1d740e54d4d805e0ed26a5c7670769352607b8d1c8ed720743b54783903a1e0a409c813054d351e2ef860a9a8b07c40764d4382e206da6a0c63d076a34fe3d58818873307b41cc4d3d83e60e6269dc74f10310a5637b829503b134e602b856507a134de06480c500410ed61cf83b49a6b1984699c13905e934c65968bf9030e2c02697c0c118cd34b60ef83471a5705940c94d2982f602f40ec4d2783c21fa40c987598f421d62692c1f102a932fe34c8338832332fc0c84d238bb617642984d2182720bc268fc6ed0de21b5268ec39f005e046c3b383b49a370eb41d38490813b05bc04e81b69a3319546858d178cce12a268ac709194e34242984d13875616742984d11839a074c0aa47738f261dca687cd051a1b07a40e981ba9a17012c1104d098ac6157c37b4d07849a0ce2153c201054d34160f481549a0709c45704d018d320cea653c709194d1cc63fc87dd0e6133fe0f8815c99fb04e417b4cfb875215641e648058406156c10e4775900a1dd267cc0b7051933de34c833c99eb05c40de4b038b3a02041324af795ee2bec1368b0299e714dc2b74cf18532179c2f1853099df12642564ced83fe01ac12543b784de0eda675c6f10dd61a0a674c6fb0d61339e09d84a6876700b41d94c4d839a074c0ab476d83fe01bc12543b78a7616141cf81ff00d600b4125876d076d1eae3ee87aa8edf07340e9815c8e9f1f743a747678f5a1d463c987508e87148429186a48cab15946264131888e079438085d3016e0c5c3ef87e31062202c3ad8775105e1d0c404828b051a035c06c85f70bf209142a8804100d600942c2853304961dc43b787dd10361c943f687670016145410681310caa072c37481610d0e0cf2145c5d3016e0a2a403c825104e201a1bcc3790e1a0e62672c35f071d0e3637f838c99c71c0422384fe99c307dc1cc4cdf873e0ece29d83b299bb186407a811b054e336e077874a99b3330c38386f699af1c6466b477b8ce219e437b40ef903e1dea074c0ef03a203a266bc1fb0a11057e5c68539171d056e0ad81cf02bd3356087847499a71cb43d24cd185d2313265dc701196632ec667c795199b20c43ba4ccb89fe0644664c7e1198f209c3aa4cc583e61efe09d815c88571c042e8842b0bf220143df4cc38d2a1a4c298421f8406087a626c203189933063898309073532fe0e380d6997b174c2fc4cbb8ba6082c1464c3f819a30fa65cc69b08de132a65bc1e7196232d627f879d0fcb1f9c3f24cb3860232c60f38390995f00dc07f8020995b04e40f9830702b932ae348816b064132a63508ca78bb21bda652c6a30ded328e32586d8838318bc08782b6837f06fc0e681c09927145464985ac99430b1c07a811c993f154c02283c08e5b20843964c9d81c601a264dc5df0c1d1a16021805c8d031a14376868099331c2436a4c97804a034c0474c958e3a1e8a649c7fb103e1faa648c6a90c7d323e2c185a8991b07cc0ac474d83d20562391c7a90e461d3408b419b8166066c0d381d899170cac0ec4c89876616b4643c7a70ffb206c3fe4c85835a03840594c818d5618fa3b6cc810ed9320e335814505e931fe0398c7e8f6f1edc640c81f0f4531fe0388c7d829a051c0ec4c7b8a7a00bc1db4c798c0617f437b4c778c5a1a8c15c4c7581ee0472639c66b028a129a638c8030e9931be3db881f0e6931b633686730ded31ae2278c698bba183a633c5df0539319634b84ca8b5f01d405942eb8ab608d41758053044116ae2d7850b0b55318e0a7861382920762306c60d0dde184a07fc10101fe0762409c77b103e204a61fc5e908711b7e2f4843c8dbb1b7437586de8ed3081c61f47298e521da23dac7dd0f69201641888048f5f207c3db471d8e3a1eba3fbc81f0ed91ec63d887b88f9704ec0ec40078e461f2a000c0070002153c1df47218e421fda3d8c7210f611ef63db881f0ff51d9641087648e4f1c9c3de4763903e1d8a3c3c763103e1e1a630c81b0edd317e06d8c5d8fc6316e405874298b304fc0a1802098af050409e802098ab04dc09a802098a705cc2654c51816e0362627c60f0a7e1842626c0570441312e2278c4987b610e2623c103056d31165708b5f04de2d0a147c203051e097a61fc1030c4a0ada61ec1d103aa06f25bdcb7b187e30f25bfcb7716fe0af45b54c3f987e2e125bdcb7b05960af45b84c43969a0b2c5b04c418dd605c419d4c3f85822d9261ecb7316f72dec1628b629877013c02981d887630e7c1d84c3984e209b457b4c3784da2d0a61ac1e70719) (q (ReplayFast.packedGroup 6 0x363271bc1331c6d35fe7238b7a8647091c1a2869102d635fc1918e698f161e5a733c0751cc9384670883b49ccb164c1314de786e6379a731c1e71afd368e3488da29cc3078c1458703199a1e541c84e5f9ba6317662e80d69cbb0fbc26642178192085c14e4e5b824604ac0104e59806202ca72bc469094d3936726817705653956020820c9c7317a471c4e4d8382393415a4e538b3609922fdc5e90bf5394634586b28f1f1e3c0c94e4f857231dc31784ca9c9b18b42654e4b82da04940dc4e4985460c82723c103056539160a284a89c8704ec2544cdd99ba1ac2720c129037538fe69b829c9c7b0eb41d584c886eb13d41ba8ddd8162377271dc2a317c138e6066829c991313d40e98137026a363c6dd8c889c6f19641724e358fbe13fa719c3e302f613325e5cbcb02ba056c0958c54979701840328c5517960082716c3db1c5938c60bb81d89c5f1c642834e2d8dd61bbc715c4cd03aa10e270fc6ed0dde387a714c7590329389e26e8d8a8f1f1d5c3c74e25806e16ba711c03701651d5626c8754849f093c14d4e2183aa133270ec20f05320a5c37a8e1c9c3f083c14e8e1d83ae0bda70dc74f0ee138662b28057079d385e23483ce82d305a41904e15849a35860668d609c271cfc3d64e118ade1c843d24e0f806632cc0104e0d83aa03b2705c59d087138262b083ce9b271a5c6c94e078b82183a702c79302ce1a2c0e5849d0969380e66381949c0304e40ac4d7783ce35da6ffc0bd01d537f60f481bc9bf71f5c3f04df99b0632c26fbc38f032a37d63ab879c9be702e406b4df18de636b26f7c21705560082670c71719c137360b28dcc9bdb05b40b780209bd705d40ec4dcd86aa37326f4c05f0041379e0b88cf69bcb1cfc4004de3848e2f326f0c6630ded377e34e833b0c5318a437b4ddd825206fa6edc59b04cd3766350833c994302dc2e98ca09baf0d8437f838e81df0d540774dd5816e035a6e9c4d90dfa13fa6e8c70d1a7932f63f1880918b61f7c66680b70ba632f467c822b01b117561b085d49b9f1bcc19e4dcd8d1a0c8a6e5c59304c1372637f8dc49b8f1c5c3084dc5871e1acc6e1c8030f2d3706093812100411cde049856f0e421cda2fdc0b5038e17ea3afc73f0ebd36fe0b98d929b7b05cc6c74dbb815a04b40dc4d7b852e0a742f182648ff7075c0aa465798ae0bda2eac1df09b236da267c6a3099d028e0f084470116338c6bd87e3038e316c06b40998146026401042a78b861832077c68d02ca136437e81e10fbe1f843c48cc710060c8c1908193032a1acc358883100d6161430c80f50b521fec3fb80ef0ec2092415386570baa1fb26dcc1f101cd36de2238d769aeb17446ba4db580220ada6d9c0b71b630e3c6c180d69b5f1a740ba82b1067d36ae2e98daa9b5b093414d4dab9b0e36a66b685f68eb31d644164da782d61a441914da58c8e1b526d1c16b096d36860e881d702ad367e0f880ea9b3b012c10f4d9b87b613226ccc55b043d13b627685069b2f05cc2664d9582ce135c34584b69b270f6c2664d918d9e12526bdc1e11af5363e0f48129037136361ef80829b170f6c6c4c17d0d461332371c6f5095117ee1918245053517d62fd86e30be9361e0ef8d858e060e3a6c1c7450f393606060829a9aff1c141c74d7d8b8a193c36a4d7b99c633240ca4d798182358a6bbc705196a0e3a6bac0b9085135ce40485f89ae334fc3204d6f8156106a6b6c79f101d35ae0fc84590a0d35a665980689acf13fc6b2c7e51019358e2ef829a9ac317a414d4d5f83ea14126aec1f51ab1356e2eb828c9ab3139c2824d5781b235563a385f89aa31a2c25a4d4181721c9268cc129092934560eb815c99bb200c3f04ccb99c6317406c4bed84562d725f4c0a903711dce3b9875e9797048c0ac4af997da2f2c5f483b715f132ce023804903b1002e005875a994f07cc1cd4c5f888e317c6714ca383961fba650c0d70bee1d1e3a3880e993b177421d4c918a7a3502644c09f0041321605c80d898a32d4429e8b60906f177c14c48358f221fa2419c10f0c5e0ae2418c6b10a721aca417c2031a29066e01b819a904f0e7c644482584063542100c20119b920860f08cca903f080c68c481d8a723242215c4410855206e34a8ca6902f1c14659481180623212405c02f19411f9e0188c9c8fbb1c1c651424b83fe092a124c1ff04911f660f18c5087830e841e0420d83fa08321ebc3a307ad0aa610082a88f4300bc1d843af873e0eba232c3a508c90efe1d083be88c70e9423147498f421d223cfc7a10f3d1e463d087908ef31e843bc47478f421d1a0e5c7e703951d5e3f387568f831f9c3e047938fce1f623a2c7e70e891cfe3c9873e8e671e4c399400b8fba002a39ec7dd0e79202640588088efb20743be40fd904e03f2401c82710491f5e41387d68f17209c3c547ed90621fb2392c8310e491f5641887d48f1320c43c4477f90621dfa3f9c803102d1f4e40187d28f8b206c3e247bb90361eea39cc81b0e711f4641087d08f8720843e14761903e1d8238dc81f0e351f1e40f87c68dd320dc37447f190661ba23f7c8350dd11fb641786e88c3b204430e45158fde14523f5c7ed0a291d863f585148ebf1fcc28a475b8fe214520e5c75f03951d263b081ca8e4b1d6c0e540fd8e9203f2005c72500151c7e38f800a8e371c6c005475583c2) (ReplayFast.packedGroup 6 0x3e763cc87831cdd3e560f88f949f370cac03e8d7a9f330cac1324f9783ae039a1cdc1f707353e5622880ec9f27006c0594f9189e61b52107ccab08e902561078cda8123025400180909f1f013467d4a39888628e2512c0c1052d17c63f188090be12886510835b06862892510ca21069e28aa7c6c1cd03aa039a7c5c107056d3e2602683cc885f10bc7b049ed93da0da44b9411d823a00240494f87802a098a7c2c29104c1384629b8e108ee70e8c3b9424f9d22093a0b5c35b02d537be1038dee904f14ec4134f5b83c63d6a798c5391e6131d629c8c749913073c6444dab8e0636aa6d9c1e31b651d561a7875484030b1c1004f638aaa3d8a7c1c10b1eb132de0f28cb69e9313547a44f818a6e3532409c2c710253dfe01683b49ce303247384dbb89ea36ea6bec4f31af937560f18dd49b6f07946db424984de09227bec717073508560a082149cab08ac72a4cdb8272336a73cc3551cf1375e0ef8dd69ba707846e94d9389c6364a6dfc4e51b7d0ece1cf83b2986b1c1461a4e6784ee399a74ec0c31d393dee0e681d501d53de67bc8f7b11be0d1c4354f7b86920d8442e4f7991a623a41aa885e9eef081c1028f7586fe0e140b8833e849301ac2c282489ee714f41da4f719af6097a722c66b1c893dbe2aa85570ded3db6270846918a53dae561896708862ada0f7c1ef0a0539ae0f48e6a9ed31bd437986311a453d9e0e981cf03713d962ca83e69ec7163429f85309ec315741e64f5f80a2076210ac21505ed3d761168b5c884f02e422184269eb70e246678cf89eb318a415c4f578186076216ac2a305a93d562f08530996f02dc2238c5d19c51c663828cb683f707ec38c85049e5332042c1841d1e5216a27a9c07504c93d4637786f30da93d3e383867a9c6307c46948e311bd13be63898ef89e9b17447824f4982ce3d227a5c1e103253d260f081949e8f1b3c1c24f458f8e11927a1c4991d4d3bce31184749d9f18947724ebd89623bcc767481381ea18644098ebc9e830dcc36c4f3f8c960e1279ec40f09153cee03a826298bf079462f4ec183fe14cc7604f39835e0e1279bc2b7067d3cd60c680929e6717bc27e8ac89e631aa431c4f2f883e3c72709ce1301253c9679287a49e5b1ea43e98cee9e57164c1324f298bda117a793c5930b993c96390856c9e471894790c10305713c7e17487689e3b01142a983be9e3714a423a4f19810216741f34f178c4a0ae278ac01501653c4e192837e9e230c941be463f823634ec31f4f0f83c23c0e78184fe9e1b16fc30547d18fa21e92785c45b0c213c2639c872e9e0f1c0c2e881e3088a35cc1c84f058e02111c6718f039aca17e2780c703071535ce6b9879a8ff3079c382868b09a60d6c74d8dc30d611eae3d587f899ab0eb466a4eff809a0f2a73ac6fd0d6d13c638584f11ce9371637f868b1b893bf62c18efb8a763b4a77cc1f306260e6a77bc203047928fe51f89b29deb1c3c3414cdb86160bda154c0f50c320b1c08d8cdb055135ae3888d6a9de71444233473b98e21cea778c697098d3bbe29182209ddb10746404eeb80da023a640c06d0b060f5a63ac2cf1902061c40c874f18e93ba62c2826f19d93b9e17482209cab154472a4ee585d20ada771c25302f20cda770c1570472056276fc70509fd37de0ef8df69dbb1b441c04edb8b0a16b276cc349141d1ffe3f987fe9daf168413e4ed58b0a16a2769c3b5190e16a2768c01b0565320630b8c809d9f01b425883d88f631ec41eb47718ee21cf47554cbb817632ea766c0f702353b2e29482669d930a0c13d859304cd1ed63da875a8ee7162c3b9876c8c7b1ea430c87f30c793b0e76183b49d8f01ac0474ec58b3a02041334ec38f5a1ccc02e4ec18b0a1d8275fc58b07ad3af629a82c71d453aee23287b3800e1eca75cc56500ae088a6facdf503253ade02683ce9d6b01bc2c583d88f571eac1da4eb388aa03b2758c11b1a7618f2757c45b01d53ab61a38a6a9d5701ac049498f9322263c1a4899c9d5301d412f43c18a9e010c1e04cf38a9e33ca753c61b01f61192752c18107013a8e30c863c9d43012c10d4e9f8ba617da74ec45519393a6e1ad838c9d331a343f64e979d2e29b41a48a689d2f0d3c1ad8a9a9d2b0d24099865905460bf4172838d0efe1e526d8c7031577078c6d849639576258c55c844512d1258e223844112c52aee4b58abb08862b22749c99315020d545344e91840a080c14c46298c5a18a2283c68d0d65093e0108d37049d117638a81f908ba141a747c1f908ba1c542844e8d8276055a745c6ed0dea182a66ec4d30d161bf40f08dd306ce3372744c1f30729334e020802900ba334c1d84e8782fa1a8c2654e858e0e192c33f4e838e2219fa740c0bd017e008273fc4eb0e2239d273ec16f02da37a60318de889db07d438584ec9cf7360c1c84e7982ca1a341904e2f83f638ba73bc6fd09a613fa73ac1ef0a0939ce3888d589ce31bbc61d829c9be707942218df29cdf196409982e69cdb1c4c1cd4caf80ea08146574a3f888226e24bfc97f147e13544c1497f89a613644bf4cab821a04240ec47db837a33d40b78264896f05c40ec416b8d161c140b584b70fb61f543cf8791104630d465582c10d6139ae09481569c9713d46dd8e4b0041382e13185e11c15391e2f480cd087534fe29e83b51a7e18e26c6c16f018e))) (q (q (ReplayFast.packedGroup 6 0x2d741148b32a18b16441f34fe587923f94861c5610ded42ce74b90b2a18331340dc50bf83aa363a85ec5d10ba6295285dce19053a17a47f2416f824e048469b81d902de370285cce91004234dc025829c853f080c14f50b780260064034507183c641c2779c4951de6123285ac1e3071d42ce5578343154942c673d80d682ab04e40aa50af9db210d2800c527200142b68558a11144e0d6c51a50aba15629b41af8a80a1570d5c1b28aaea1531c4428250a78a46405a852c5170a421732851c069008e013421d4ed9879e014421c4a0d9442283476c8a1aa1430134034509f86f6172c36e509d8b1e173284dc3771ba1426637986eb0c15425e27986dc9f5b05147228c731f4e3eb284ac6f30dd6183a2bcc5770ae2330a2b9c5730af2330a6d4c1f50a131c44284411f8e0636a41c541198e1e1842002c11f000a0462849c5590afd42462c7877a9e1f1c04787508f83120634590508587524212559c7010dfa2aca846cacb15560d844db508b804e0ed263ac02b18e90c8e0f38322a0d716848354ff98cc63fe27dec1f51f793e162cb8f84a11300a47b94fd98cc63f6217bc66b05ed3e9e2b28fa6a0df17f4837508795922b1426a89b8a10b157429845a78b4e321e64383ae84e309c45c150838aaa150c2bf4c3981c60a0a572c76b0f3109c661c827115c942060268f60a0ff052c0ec507d80962e0283dc6f30dea12ac0e984ca9ae314f40178d70a0f3077c6b6455f8abe08726b3c7011ace17da6b6cd6d20b917c638085f109fd3f867f08a32a0ef289c38c8a30968b27ac38c89f284e309bc1388b44a0eb3e5c67f507383e23e5c0ab50719b0a35b66b6905a9d7f01bc75f4d719ae20ed2005c04500153496102827c97db31546924bb98a7a2ee25dbc53b0a6e2eda5c0c55f043d2cd65688bed16652b4e5698b8104562cd2837c55520c714fc2bf4f03868e418a5d4c7011e052b5e56b8ba904562cea836cc5502b941ae29d815ea0d330dc5a75067a0ca26ac5138351153530de61b8b5e97b309ac61c8bd89ae71c0c6b98d86a0cb41941ae8347144541964be8345134d418e0b28df6a0c31bd42ae81431fc9417e0b384d51e952a9e5558aa7155941763818390a0b71c0c2fb4d659aca17d2553c441154d41666b68d84a0af043c24850558d1a059435947598d16059c26b84b4831f05840c746b38eb21aca41acdd3106a37327f3cfd91fcd414e0e981d701063152828c59704ce40ac03c81d8a09f110c553504d8b8640a2825c20504f525864b0836712951e2e15187f10f1639e2106c045041941262218a54a08f0d341a789b0935b134c4d65045867a3c822e3c5c70a611abe40186aea087090c11e8061044524a6494835b06c2247a494c92906b2255a649c5831925410626e8475092140fe082848aa07b0d3c4d3503b88b6105281cc34d153540de1298082a05701f481543d18aba0f4281ac625056d40ce0618436a0131bcc37a8473201140c623684a6a05f2a0453e84d314f540b64cb899909a62672815c59704cd3f962ae83c89f2f073c7cb4ab1936213545584fdb9fca3f6a4d4c34306b20d6c4d44fff839e3ffa806c625201940a6102827ea04f02ac074464f8c9e3d42812c6f30dea14b431884730041408e4c283611499408637986ef2021407e039807103b1407601c80b29f370a441498f9a991740147e88c8aa037003400780cea033042c19382b2a02f01441e650158b2e098a809c2a31c6d404668482229c1b0734706500f875a0e9c245500d9fc612427fec1cf1ff9402e09782f8a013191c318500782ce072a65cc17d197140162cb82609af700540648d7a9973137465c488f8de61bbc36b840f0db12236447888d0a61400e2aa857ea00300641e64ff5840608ea2f5c5230a5217aa417c4f90b7e3d42179c6f30dea348c4178205040e3fd20a0c2f505e6050410f4f918de61bbc7c84fff83ae03b27fec1d701d53e462df8f909feb3fd417c4ffb86b2289a7fcc46b094d3fde23b8ce69feb074c19f4ff388de0f6c2634ff18b1a17327f7c4f5037d3fb6101820705e53fae2cb8f3a8f1f39e41aa81650f1d3d562f28f549fd31bbc37a8645062a19fa7f3cfe50a6125ee1b3897a894b1cd40494143894e12940a183cc9fcb0eb41d484a49fc7081c1d6862f0a613f86518844114593f7e09c830f19fd3f76102820314493f6e62c84a89fb311ac6734fd782e606e27eac0cf03b13f4e0f0892089c7138c2664e578276395a7e8c07904c53f3e34581670d621d663ac81929f9b0c941304fcb8036005c0674fc9828a0be27e3c3250569349e69384fe927f111c49f4fc5861219f249fc441127d3f0e5d68b15058e2daa73ac8031ce93f0602684369f7f074c17c472d8e5a1c7a65ac705196a30d27dec4e90a093eee2038d449f373e6c0ec4fb9866207627dbc10b03b10bde0a282f69f6b07d42844fb386260e6a714c10b1f492a2e0ef838d86c20e323ebc7d70f2d2a1627a8d8e83870fa41fe84cc8333059c7148e50832f065c0e181988eab1bf43aa4955879a032414b4935950a25542218a8a926324d44988933888224ca7d8c05304413ebe5cd8b11058e2d9a7cfc0731f3d3eb641982f89f57138c36a4fa982fa0cfa7d3c057043d3e6e0ea8f9b052d3e9619382b89f471374234848a9e2b003478a4fa1880203b27cfc1a10165) (ReplayFast.packedGroup 6 0x14b400f82b9064a0c5c1d68b67183e12645d94c1f87522e6a5b3cb67183b0ea45a94b67874e0eac1d6849917122e745778b490a7a0edc7bf8b0597621e8c3d78ebf083e100c5d2463796ce13cc45284f5235e121c69a88c3074e0ea41d689131df2238c17e8c23183a2c1460f8c210c6e3cb47bf51afa35e346c36889130c6634d4461886503c246c42d08ef911c60bf41c64b6787520eb45b6849916cd46c61d383ab09ea139c26e841510ca243c486843f19b946be273890ea35b127c3924df7811637da8d5c76304191ede3db8c809d5b05c419b49a99d5a26a28d4c31311c5469e77c8380a34b31dc26351a3825212328d0c4f50915467e18782b6826304c42238cbca33b1244368848c9f6f19847db519b890e10628ccc6f10dd619fa75ac4b11d6908362a9820ca32f113c8c94c5d83ca317427f5195893612d28c9c3a9075631028c5c0ab04f546268c4918b10d90e66279841886db0db41cc42ed85da08828c8c70d194d463e0588282a317462c48e518d9df2238a8c5c4d5122d03be6e9875501dd46268c484d709b224528c4c86909a6219a8c3c4571b51461620884130b8602ca739c1f51ce5460e0fa84e8a15307d4854450786aa141a8c0c64b201d45fe2f483a90756033421e517d87520eac2ee843ca2f70eb487e4c418bba10d236fc0cd0dbd0e666208398872f0c241cb4cc18612198417a81cf198145e628b85230ae244c2700c30f1c0145de32a8e38a2eb13940dc4ead86c2263a4d4c98f13523ab27ebc1e91fad45ce4d58aaf106a2a6a8b8c4f5037139a67348a8a9633170c6a342c5a2e22c641628b0ca2e30b0c1678b708d8f1b1c35e86f6a2df11441fb8438a2db0e04141516b9d8a10628b4c36f1a8540de0bc9036a2cf078426a8d269dff114477f51658ac2197c75b4e758b360cb4133438d89b20e341b08e750f2d3f562c6858f0ded3ee680f8fd49b0317242dc853094830fdc24642ef85de3ee251cc6611d0927f62c685931b01250e4a18a3914810e4e72983930ded27ee4fd844313f9458e7e4810f18e54586281850103a21bbc14d50318cbe40c25dbc6f50dde1a0a5c6cbb7171a14cc5c5515f8c861924298515d888e1d528adc3dd08714566131825f0b360cea8abc4f30929455633082f8a2a71c3c88f514b8b26452a8a8c2751cc914162948504a083410424a514f850601d413e514d8dda1bd4308514b9e56098403c829c87a317741e8514981820a728a3c65f094d45160b38dfaa28716fc30750db83c2135427f48078b2609dc7a945f3900e17ca6a5c1391f612f666a5800495ef0d045ec8af69a07340c5af4fc98cd63f223b8c7711dd1436612a86a1067d14161288cf089d313a43858504a00f10b48754f078aee171a3aec221100a013c14d40fd81fa1d72214c0b903be4174783879d200e10a2823c66121b110a63cd88090f3a1f043a2870303c6436c2e880b90a6610a406b85830116021c2d687bd21ed360e6c180d49b0f0d1c6c3500582ca0d540ca419989ae066269ec7131a7937ee0f084d521ea37ec25a49a584be031c802498f931e26a482389a49e6b01b479a51018546306a18fc1651cd20c7a757c1eb01523aba758c6290575071630b80f71d6105de0bb84710991036e019910081ab03540e280daa2831bfc0b384d71bed44fe22786108dcb1b9419050fb8e2e0e5a1bbc37721f544f61638b60a2771c5c1cd51398abe20143084d65888e359467151378cc21a0a862c5750af614c25dcc413218a106a277c53717710a7e102829e83df13bc0f751359c8a3e9c17b4fb78afa1c3c1868682827b04f47db866105e944ce6f681b6a263348c305512f8056061c049512d8e1e183a847d08f15ba062c57d400b83fa002a895c40d0c1d44a620f849915690f0624c83c0a24f192c7a751258c2e119a891c177022132361888c8ca24319343228530a23f348c30843c98ab20f22889c17b22250e560f4815683ef07dc1ca41f983f2140a88ecdc3071d38ae1ed8e2a87cb442c29883e50999446e310862318a544660be86a30675445e2ac8eb6a22b188c67347c3875615143e1511382ee0082888c6ef0bba400c11c867ea21f10fc6d44e21886a10dc3798e20899f05f4267510d8b421052885c69b0d3e14c2884c5dd0871441e061843aa20b030c6cf46638aae198c29847c38b2214c23dcc7c30f71435e38790d68f9f1f1c3e7510380e201dc21c5101820a008287fc7150a0143f632f8ce6a13f13e484f50fb8e1a0e5a87cc05f19fd43de2c183d8a1eb1c0427f4a83888e11145414cb583ce32d2802d0051d8a10e2879c6430c923d52878c6610ded43ae02b90eaa1df07d428150ed8aee15c429842239876088a875c5650799394e1968e52a1cb177c63390e5053143a631482b4a1cf0054062822118cd189e31586270ded12ae33186f70c5612aa872c0c504c9438e2ad82208f8b1f143d3461f8c42187c37b50e183ba0da404581949fe71a6c7f950df8d320cfa86ec1e319c9356e092812d1a6d326e3878c9a817702ec6ad45c78cba196c29845b78b6e171a86dc5d1088a17da73dc1e31cf5355e0f180b90e0617442228d56a1b30c3c67e50d78cbe19ea637ceeb18de320273dce7b01b1435618a823ca1a7198404a50d18e260e6a867c7070da943363218f4ea197197c25450c986c237da863cb4d0453)) (q (ReplayFast.packedGroup 6 0x247448a8869038a021477c914111c50e761878a38871707a40db819583a605620c1ccef093203ec30d87cf08c903e625787d10761023607c81950306023415084d1074e0eac69a84f309ea137446088ff10c223bc09986fd03c207141c584150b423be46e288e28717059c0f0843f089e116c86d88eb07aa21120cac18309ce03e426884f309ea137448e8869122a0e9c1d58195082a40ec227884d120e3be40ee80b90846238a0cac1c50b423be447181df1b89060e27380f9011a23e40c1838b076e0a842688d3509e613d426e88cb123a21a448a86590df6059c34587ef0fe21d5c3c98803096a071467481950c66077c8d48680838b0d041b08636832b1bec4188195032633a401582c703890e2e07c808d05420ea43808d3509e613d426e88c111fe218447786591ba6078434587df07160e743f643a987520eac21f8441088e23ac819884487ab35043ef43bd8e0617e20c1c4e7030623c21dbc5d10ba6241c8bf8896830715a407c84d1030621140f28ce3088e1f7c78285d31e9a0edc44a917f09ea218a1dbc4d11e1e174c1ce889522fe1374481439d8b9e1b9c26883a90756059c6fd849d0e4a02d421e84f3121612cc8c6438b8e0211042e8838a83071474292857f03e20c540c140f9a2f603e21c5c7ef0fca436a07cc0f91ce6243a07cc08d01f213cc77c88e303ce244c1a082a1074e0eb445486b3121a0e2c31982c1058e124474d81b30f3a21943ab905e8717243448987f91a6a0bf446140f989ea219404684d101f2238c1db82a111520e2c69a88c287171bfc1b083ab075a0a8c17e88d71516133c3ce8797121a1d5c401868b0f020b1c35840f9870e18da046d17b01f2023427a8864811b03e404684f509e621b2046c0f90716139c04684f5073902362f888bb005a13ac03684d109ea21a426e83b110ce34f43d187ad0d16238c3d7873f03ce02346bb8dc9088632021cecd3d11c60d6c42b418380ce03f67cb815c81f3139c8bd84d107560eb421080f9121e24340f084cf09be235c489868d1cf21bf41aa878f0f12044c4118d1b0c661ac207cc42107161e1407c83ad01fa126457740fd87522ba207cc0f901fa0eac1d6818309322e720c1c3a907562e4207ec187075203f424c8183090e2c420c1c499074e0ea45c3806d075200b41d887a30f521ebc3f983d90a1614445cd8c9106ce18e207ec3a9075a2e540c3818303c2127c1d383ad171201b41ce802d07621e8c3d783d907aa144c1de842501fa1c6a07cc3a9075a13ac03685f1005a0ec43d187a90f5e1f1c3f983d921ee0f5428585110b0e162407c8c2b1866107c2018c3081f3078426884990936119c07b80f903262cc43a984870fda30b437e86388be30e9c1d483ad0be11e1626e89148be3309c24c8c24884345ec1c583a90756059c21085f1121e241c69e88e303be1e148cb891b0e0620a41c7843f10b602d421b482983be45fc44b8167074e0eac3818dab071e168442d80b7082a1144426478586c213cc48e45f1884245ec1c584d10c6e17c4480878506c20eda3c2c3a907561e144249033087e35da3c2cdb71aee244421f91928be30e2c21086370be223ac8bf88948be307842688785114a0d6441488a70be2030c41f45f18e0e192c1d483ab086e45f421e843f0dea173c3798f4f0dae15a42d085f111f1229626883a90756229405a8d77087e10dc47548bb87520eb458384991611229638281e102ce0e3c42dc3a9075a1e743ca81cb235a1274615478583c2134405b842309e623fa3bfcdf52169108e7028422884345ec1c584d109e61dfc31b842111d912ce1b0870503c2059c69384ff02261f8468d88030c661e82210c70503c2059c1d483ad105213ac3c2885b185612742598725084238d242dd1ad083e38d23c2c4eb07520eb43c28425096630aa414c36106b222da3c2c1c90e0a07840b384211aed1dfe1d4890f123a18dc0ef836109d6108c702842516f9108e3ce8dd6884313ac1d483ad083e10842118c2b0396126c3f746379a7a238a275c3a907560eb46148499185d0e2e8bd838a876f13cc489438b876e18dc18781b30626238c08982fb068213441c5886503be13ac6638797071113ae1d583ad1a5a1e0446b84cf12190e2e471834109a20eac1d6838b1c6e216c0ef83890f3a1d5c69687811176133c463438b91c60d0426887850efe1d5c3ca8c35105213ac3c0886d0dfe0e2a414c34109a21b2c7de84df10d224543c0c1df02ce064a31bc3b705f6346c36886371a6a1e0418984eb8682238c359890d122e231c71b877f0f2a30d4545891509d6219a3c0c8a5076e346c31986d10c6e34d417d83410626238c582882912261e0471b482989a21fe43d08829105a1e0c3cf8e371516243c2758864960b134446887f90f42232c41684eb0f3e2a2c42d478189a21e043bf88030f2a30d43d084e712391e8634586ff0d611ace1d583ad099e13841c046378a5a007c8cf43b7914a0d04296801f074e0eac1d684f50c6e0adc15c84cf076e21944868a390cc2244c3598d1b1c0218cc0f881f503e6212448788e3070a175466e8911087e170c20a46b3921a244c345886502ce13441d383ab0226121c33f8e830df2243c0f091670d6610fc88643b78a5a007c15c8325062e2d9c2438c1d074e0eac1d6849917122c5c5ce8aef16920edc58287a096cf) (ReplayFast.packedGroup 6 0x81c10182e2851334f41038203051222f4171c30d1a410a2669e828905462272144c20717c1066669e888b109634f444588e90dca217c1b3889c825f34f40cc812f11d2234c5a7834f113904be14486d9053e04bc0cc8d3d040622443c78bc10416411c4434289825e066469e82891122222441d878f0dfe078c42790b4851334f48258b4f01623de2097c199053e081c1018205110621bc43a884d0dfe1b6441c8bc1179a2f8405b81e30f0a0a2418e879d0f2a072c74c812f05c6194417c88728be70a7c47388e50ba617ca3c7c78f111521460b984e11b1d213e3ce8795053e081c101820517822f345f0820b05120a1c18e88871d32072c328900a909b220c1a4887490971c8c7bc484983d23902343c0b110b917ce37d85f2833306644418847119e081c102833702e221ac14f820b1a7a23a41018bc106b222ca0ccc207040a0cdc0b88d3d03321a1c42f835b10a91a1e14f8d3d040e081419b817103321a1c4238849041614741b0888b11ca135c425827b040621342078bc6909b080c5a0484b9a7a0d8444582051dad212645e836110b11a1e43b836110a1066669e829f0d0e1b84105819910dd1a1e1038205066e05c419c8687108e147445e8887118a21640ef84d7109106661038205066e05c428e887710f6214437f81df033121268a088451b91211e1038203040a0ce419b86f11f7d12d62d084b48be717cc72848458b4202141404467840a119a396c0850e590a7e4498203040a289414f483f907e2114444836310b921161a5834d10a520fe442889b06a22152418c303068621d2414c13b21951fb638085d11aaa37ca3c0c0b120510a7e449829f0f021fb4414845e905713546bb48298406081441b47ed9126080c10288370fd9208e86f837c8fe31bfc86e47ed91260a7c7ee87f116ae1fb4427844312111fc64498fdd0f0224645ab87ed8f02224c14f87f10fda212a3f8c78111260a7c223844512091fbe5b58b77057e2c523f6c441108d1f3e26c8d768db71b6c20d80a906f91e5e0f384411acd1e3e1a488888f1b222c474835311a51e2e44e88b30692226a3c2c34921690a7e06685e9053d1e064498e91040a080c14b81d10dde35623a9c5d10882416a0ccc20504fa09ec2d0808503311cb62d090288e4b10fc20b47238162412a373c4d70f411b96103820506de3ab2370c20317811b66102918a85cb1b94172451d82fa147235bc01f03e21adc02f8de9013237fa35bc01f01d2351405f80988d6b1adc37086b48d67156c11b8d0a8d63166c79d46af81863aca31bcacb136e135c56145f78a6e2d72219c02f086517c637a86ef0cf5173e32e85668b1300bc07b84338e460ed2009c01f062a030c06580c70e1e177400984330a5e189c30f8dc103ae39ac285c49109d700d40344433803e10cc00985dd0e1e0c5406181d7089e18442b884eb07ba142c876443380260c5406181d70866142e85b8e6a8867007c0eb90cb0862177400983150186032c06381d103aa370474690a3006245c2009c5dd0e1e0c5406180c703ae0744285865f21fa432c31384330862162400990b71d1a11ec23f91848b13007c38785dd0dee1844876858f0c1d142e227850a8b0f007c34e86a121d9142e2ee870f228617743878611003e142c2ee870f062607543bd86770ae215dc27583dd0b0e1a748768d13040e0cdc1c285c30c1d002e2a9800a8b0f0f742ee86a50c56183c1fb83f3091514b68478d308a17007c285852d0d3e1a6c87685dd0e1e44fa296c3db0bba1c3c37b865d09d514960f081df03ba257a285c3db0a26142a28ec207040a1a8c19f451388d243f2285c52709d71774065844f079e10d2267c01f03ae031c065815d01b6056225ac447194112ce3878b18893b1c3c6a3449b8e1e3eca233c5c304f9119622c8da8884710140db4421887a117a1eac55301ee002a1dbc6f30db10eb60148ec28757386c08d43a98e5a01721d3c4470bed0e6e0f481b685ab13dc24941c586aa34aa046c6af0fc1007e8bd808d074e0eb41d481c5215221a4245848d084618cc08988ad123a0d9c1db891b003e462448a82d50eae20ac3d0918c85ab059c38787810326238c0ee83130736213200fc1c5011a42a41db891b084624741d48869115a0d9c1d683a7091a044c24586330a5a007c1d584cf098e236c15c8d3511960a8c73c878d0efa0b5417d82ff19d615f443f43b7838a02348548423123a22b41d4886907aa14b400f83ab075a0edc37d8421099e131c46d82b90d0e34d446586590f1510860e2808d2152108c48e86fb076e0ea443488ad06ce0eb41d3848b0c660f548c4891502ce1a2c674882b10461e4c8ca87ec838b0ea443084210682071469e88e306b2108c45b4421811a0e9c1d684210846122c2468633022623fc212c4d503c21bf47e74423811a4602210c42308421c148c64423811a403a210c64b011a0e9c1d6848d11de108426c88fe8843044c31983ab075a133c71e84c71e4605843438d351e961d4c3ab878910561ac445b88e11c9223421eac3a9011a0e9c1d583ad10ca122c2468633022622a41ea890f03c2192c48984d90dfa0d9c7e7890d099e235c791878f1a6a0a8c46143d5811a42a21d4c08d074e0eb48d1408d89ce0ea4046808509a23be4471870509ea13cc26e886111fe23bc0b390c88753023427a84f309ba)))) (q (q (ReplayFast.packedGroup 6 0x1aa4649449f893e072a472c1510cfd238600a8068919b13cc3258d1e91931c2470348bf8b6616f429848bd8b6a17142e3488780fa22060a9907e90e7031c065885c8e6f266426b8a888df71e6c40486fb0ba6111c2ea8e9f0e6e17e2396c72d114121060458e5e8f1f05cc477472d8e5a081c69a878f10f20a7c10588be8e5b1cb4101857d11c120e632f867e8e5b1cb414f82071a6a21043c7887304162d3418a883890e71e3c10388728e5b081c69a878f0e5a0c545a688bf10e70b645a5472d9df21e3c1038d35053e1cb421f8da911ca082c46488cc8e5b0a7c05b812f0682220410588bd119a078c43985d30e5a39846b68db104de221a440c29f016e04bc1a088771102078c43985d30e5a39846b68db104de21ba439c30305fa21ca477c0b1150923b60f48d8f0252065206bc1e501ad23ae38085f891d302dc46248e7966a08fc43c48c9888e2322472c8811072111c43e47378b4616942e981e5016e1e743ca8745199a036406b828b051a0094115806b0aa21cda396c29f016e174c097834120e21cb46d848e3998e4382470c23f0406435485b44e5907e055a172c4e502e60b9246fc53f0b99237602a8f5e91b7022c55d48d983d602a427a88d7911a06e246ac0810b3a098a172c1eb17d107260e381c905c9234e5c282c716c923460658020919f0d746bb48cb89c205cc42448c7809a13aa462c44703ca332a3dac44512650efe3da83be918715dc2c3889d02fd2306197838091771bd4377867c9173156c101883a804f009c02e48b78aba430a00fc01f22a522ce00f915e915f007c6c045b7803e16da456c01f22f122ae00f8e3e9153007c7834505803e141206dc01f01b5229e00f90c4914b007c89043e5803e0f9244ec01f2215198e00f86629137007c8984899803e444a44bc01f2265225600f911e9127007c85c4891803e356a446c01f1bd915ce00f85728af3007c2bc45c7803e171a0b7c01f02dd195e00f86569117007c8794889803e43b2442c01f20d921fe00f8bec90eb007c829486d803e3d52179c01f05e521ae00f8e3090d3007c7b44867803e3d8a432c01f1bd1218e00f8e7c849f007c1274861803e3a0242fc01f1b81217600f8e5a90b7007c7254859803e32ba42bc01f1911215600f8dee90a7007c7074099803e0262427c01f1795213600f8d229097007c6784847803e3362422c01f1985210e00f8c56907f007c62a483d803e3162010c01f004114c600f85308d6b0d845458dc30d690b963cc87950f061e2417244bb8c5612ec23a483b803e31b42cd91208b571aa42d548139026080c418cb35218e054458548138a3a0a7c3c7820b040e2d745a5881316c120b689e8b4a8a3b080c863864b05f304bc1018677166a0bec319829f061e3be40a8878f04160be444c88cf117a39fc46487f9118a1474270837f01623f5a3c7c20316650be645e812f06820e0418b82f88f1b31941c0478b8a3a11d23c2c6f30c2106660cc843f01521dd67bd8a848ee7081c101915485c7146c17143bd8ba60ef2391c38713511b9e061916e8dcb0d848a046e18d2e3eaa36ccf9b050d1a1e7bb812e872f1c4c1cb44e38d2e138a328c13721f117ce0f1905c8b83196c866452f8e0a2aca278c4dd1fe512d600f8285053e34da233c35520a90e9e0f08d26863b14bc81242e38a464032143c597191507fe0ff877282d7134c0b5422796662d341138ad08333116c5ab412f969e0a1c0cc812f053e091c1028b42825f081c102812f197e2352143c6d9050d0b860618438850f0b8414382e3068a0d0c233888485c70b8c14382e108ce222c1a5889c850f081c102812f197e0b8414388890b7e41a2143c2870302081c102812f197e1704343828085c30a1c097837905c10b8e0978379050d0b86143812f09e212d4170834311410b8618e84b5040e08140978cbf053e210c46e889b11b2078c2e98357088e2224170905d05fa0b8a18ec4b5040e08140978cbf053e0c7442188dd113623640f185d306ae20c4223888905c2417218ec4b5053e08141a28343115620f444288af063a0e9a25ac287040e08140978cbf11a622741a5872311150e9e0f3904b04fa021425a434f9cc6333c146431d8e0222ba143c287025e172c6928287840e08140978cbf107e2d3a0b0c5d30e020a2c3ba83a6825f2d3c0b0812f04d234f4103820506be0da43c68ead10bd05860978d3d040e08144748161068a0d7446f8ead10d50586097829f040a058444186e10416233c4238de311bd058618a812f053e34f44748207040a0c7412388df066e211c0b88161119e21ac0ef88b305fa0a1c3ce8388863b081c1018205177a2f6c5ee82d91a42233a171c2e311710b863cd88090f3a1d1414f820520b621146ea428986860a22143c29f040e080c10282fd18362f245ee82e1050e072a17cc8cf05f22164416879f1bad0be642c88b90dce1474462428985fa4402097c12f033314bc28f852b0a4e2232097c12f1a7a081c1018205209609f418a823b1dee2d3c144819900ce15f43918f7907f6101c19c83371b521bcc0ea843912c62faa144cd3d108e212a0cccb4f03320a241ad82fd119d0a2669e8199169e22cc3c586e506b60d8442a4199825e34f44458199062a34f4474904b0512234c28e88e505f2081413e85a11dee15a42be85f285f3135c058885e85c7) (q (ReplayFast.packedGroup 6 0x41244a34609a09e25722ebd08d13e625a454a8ab914b62aac10585d706023d6a22cc96d157a110c56542d980da062401580930e760012100c2d904010efe19a826684bf0efc08d83fd2152117c300860907d20ffc200800b002e006400a854304be116424481510252053433f91990b8e131c2cf885302fe09541958a110b57340c5a7445984be046c1fe90a908be1804005804b008e319c30483ff0802006424784591df219b433b864b0a2a2b0c1c082830a5a25e222cc019002a09a462282630a422a2a12fc3fd023642a41f483ff0802002c0258049008e3e3c23e90cb08be17b4633825f16be2d845ad853908b1097e00b801504d23114131825f0a52362423a44598d5216ac3ff8640877f046c1f483ff07fa1004005804b0092011c00b80191f1e150c86583bf08fa11fc8238ef92152070422f85710c12180422c867f02a61dec44e820e8a2b161c37b44599a3e19c432d8ac316f611d41eacd8907010efe005811b07d20ffc1fe8401009600642a190471df242a422f86090c020efc2478bd902a204a433f919916f6347c2e3859f12220e121dfc5711df20064244866d114a19dc3258ca915860e04296898f169d046e02f800a82130cac659400796c22d545af8b3316b62d640fe800680173e3c01a84eb03e20c7429185270aaa155c4b8800b023611fc72183bf01be042433c814b183d0efe08d847f001625c418e85270a4213ac01a81f1077e0f5406e8bda87ab03ac20b80bd10c211c41f343bf801600d4877811b08fe25c418e852709d607c420680eb10c2043c5b08b5716162d6c5a582c711fd046e5ac800b16b60c742ab803508c2339c00584eb0a4e306c4b8855b0aaa148c0f8811b07fe116406f845b053a411c6108c25091e054442e8c1d233238cc39b89e7149a2a345328a75151e32ec543411b88c2002c275831d0a4e25c41df809b02350efe23081f101d602f408dc85d091d04564198d8919a9001e29c8583074612c430b87eb0a2a1eec00388f8801700d4275831d0a4e306c4b885570ab615340688f8f081213cc23b848508160ff41f88ff716222c4c1d1811504d2002c5cd8b4715d22e645ca8b370c2e14e40158c750b0603dc0fe876116fa1d2c1c1811b064a3eba005c3bf001644a45d5400b81ee0e8c2c19129175a2bb459d806d0056185c29c800a877f0e8c5d28bb317622cf420f85390b0607f402283bf14ee18d455e411587aa04543af8ba515de309c5d8475f893229e21eac3a317362ba45cc8b95166e185c29c802b1dd6160c0fe875e822b0e8c08a8bad15da2eac5d28b3b0c2e14e4036802b0b060f5208ac41f13662ad408a849915de31bc5d84b13973a2e8c59c8b91120b126407b86171d762412588cb1516262c5c8948b10984f00ac20f8c6e984b1c1c74286e102a2083c2474c2390c2008423a809b11320f8c0414c2186261c4c33f47178e2e3dba60fc86b041d04268cc8108983b054442e814702463a1415b8b7b03b205e41c04c1b82522362084c48f02b2042423a81d3107e0f8c2664971863a156c2aa852709d600d40f8848908fa120c46c8571208e19dc325815903a6075c09a883f18da026c4b88bed0e8640dc12983f304fd2fb61f184c892e3026c6b5852721a222ac1c2852d12e22d3c5f5cb4d05922c2a4b8c971132226344cd8995130a32ec4cc4b4795d22e641378b4697d329fc53b844114f92f860758f7b022221824dac4d909a626d25edc0eb0816026c2478cab00412f2e0bc8bc982ea008218ec4eb0a8615fc5e4906f0bbe27e482385d90de61bd424d845b0e1e07c401a8bcb1f2219fc0a8814b17b61a1c46c888917c2102c04d8bd906392f861c286f31ef603ac7e8833d17bb419c5a74bdb8bb2177c22d80ab050609fc075902920a202f4444832506392f2e0f884890cee192c45281590d0e02ac7fe4bc989d6150c2bf845b0e1e07c45e48bca97b307042478151024619fc32d82b6979744ac0754bc98936116c387803503aa02f406e8a850c1e10242df85b30b860e14097886110ba22fc4528bc788e6123a5c4c543177a00d45c483e908a210f40658068977b177480144a38946382222ac45518d11fee0e887fa961f04e40ec44b7818e02f422f41eb83d612da572c1f101820762469c8d3161d08c61188ae519612e2688390a2970f167410285c6970b198c7ed4b7784b205e46e7829a96cf18145a4c53f2125202e19288328ecf04ec0ac442d885a34e2177c80b0ece3dca09ec0e501be04e41878d3503b221ac09e82ef10c62d0603e817e966301f40ec4b198cc23f12584c31502b52c1e22d85c31add19ae33581451f5a458c010886102f20762582cf5d15a12b0e0f48f6702b1083e313820e9567171c33f43cd91ba0f32545c597107528e610186b90d8616d46848530942b185c1ea49f9809608dc6cc49a986c232d24cbc44713f1257e291851b0afd24ce2438158923b059c8b3491b8b66183a481c5451205246600d8264922f1ea43e984ac922b1ebc3e38ebc8e6f1cdc26c84d3132d1ece24c89050f663a9a489c28304fe244612a8380921f156c2bf490d9e360f9a485c5211b3924260178bd8920f3c8c0dc49058932327a481c5930d9e09d42e64901942a285c2698a1a91ff13f453e48f9a1ee002489248f18c6e25d426c89f6903b186440e455383fa18641d085530a72) (ReplayFast.packedGroup 6 0x128e35f86c90ded015602a84a28db7022c4d5465787fa1832039c07301650bb62b182ec8c2b12942e645d78e0e1b5a2d4c0171125154e0ea81d10375126637886eb0cf911262248499135511261af835d1375014e03a80531c450ec64f6835d06be25da0d3c4fd08921f141d8405380ea066c0d3805310b112c60f487ca894b171c423449986d22aba237c1530296407a231ce6508bb01e444343d98afa1c3c6758fb720210e8e77a86810a8a171a1d0c88d03b10c760818020803f116c2de85b31112007a16bc1d5039a116c07580730bba3834306800b08223d947c784c320f611742ef8feb1d5e17b416b831d17a62f5c5ea83a3179d0c7618e8c050742305a18ec31d0742303c6038c13074713f424c8a3a8743161416c431d98022ffc27e8a3b0932300a16cc53b190e16a216bc17d20d2116c30683830de61bbc36a86db0cee434212fc0471f81083605580a91e7d08060b881b881ef211436a400b8016019c07b411d859a2d8207bc00b0afa03dc5ab83fd2152117a08dc83f0e99042629482b48017097c005811b0006006408482fb156a155c74285712149046e08d825f16ae097c6d485430006002c00a831d008e244453c804902120bec4c78113006a2c5c6228083962a24f2040c0a1082e020413f40038006019c08d40038106000c21f80f7212a36a408482fb063a263c0898569006a016c396811d00162ad482380170092155438b88ab02b223240f485d6823b2a1c00140f7887e36a44b18b2b0235000e001840116ad01b637686f50c1d011609a81108007020c08482fb063a150c01a827f050640a400183f11e322e1c0408657008a0c947264045810609fc0018f1907e240a418e898f022600d4022847d16223a1c2aa8ec5053a22ac0eb9122808b000c041827f1e3200d4040902907e2263c089848f08e2008403088fe8007020c141827f04d2042418e898f1f1e0e8c20b825f044a000c23e880b008a0b3415f8b70808b01145788af315be2ba457a8aeb0aa62b8a022c045173e0624036881916d22e8c40e8ba080db00ac3a7873d0239011616c802b16de18541008bb480070e8c089848f00060afc07b8baf15de2e5459e8b9d16da062401583a1008a07f403683250c4a024c15c873501e21c6a07bc0f707b22bac5788adf15d22b8c24c84b1064a189423182b50f9a0b5c394820c87b303dc01583d9173e2ce45c88b6903120c943128117056a1d2c16b91aa87b300ac07b83a500da12945cb8b3f16de01140fe83250c4a1c7c15a876505ae0832001c003175e2bbc16c8b9c800703dc2378aeb15e22bcc57484b10932160c2318a8b0f921d2c3dd8ecd00060f62237c61508de2e5c16c8b908c2b2ce416c8b3e88df00ac237804503fa00ac07b83a50c2a186c766874b0ec61c6c106806d05ae3f1c5b4446f81ee3b3424c8f450e950e8e241847707fa2bb40158bad16262eac59d8b93174a0e8c50a408382120bec4c7803507fe103420483f30b8616e42e5846f165a2df4033806111da2e6423e81130e5a2e6c4618159039a07445bf8111166e008413a808296ff18944534b3784d22dfc59b48c38e5a075c09c8135107e21d481b82b304ea230c5fb4b9984d22cb45cc4b9b991a3a2413a88749733263c1ff840d08120fcc0848b37059a2eb25bec40907fe43ba59bcc0d18120b6457f4b2d88de170c1ff8b2b80ce2a4a237c5c307fe002c6d4846f164f0ffc5ab446f80be258a084cb4d0472002c02f846f169a08e412f8da90212170c592c96316ad04262378b4d0472002c12f831d008e24447c7804921962c9408480b102a636a42b4805b1df219dc1878671164e175c5ab410982a6011c20b86770ce22c9c13f828302120dbc7624b279ea23092592cb4d047211bc005840909e6102c27a8108963709fc19582828213054c77c827f050604241c0446f969a08e4005831d008e244400a825f0a8629e458d8da908de10242058c450fff24f458a8b5688df2d3411c8b1b02a6097c6d48543063a002c0238911002a29e44c78113006a11bc20687ff19663e7c83447ff927a2c5433c82390ad2016c77c8677061e2f647e187fe88df2d3411c85431f1e263c089825f0016005400c80170092432c33b846f091d2c5658a8a2c96372d3411c811a88df19c433c8b1b0afe246c298846f0c560f9c63c84169637148c2b88f6f08ea130434b909d082d2c5e3a680b2962b110c5184a1580da160c29c8a14962308142ce88a4956b150c2bf870f12362a5218ec04b0ab608dc18e44a5831224542524a8b8f5e1f1c87b800908c5263e4c780671ce6263c5458b570afa117a54ac8a515652a4e6d48962951f01fc03d8c7c9517263c543d10f0afa258a4c7c25f1b52046c47f898f1f1e002c02490cb11fe011c0258911164a2a1c27e8b2d08ee0fc45959129164d2a1e0258b1b13e6296c10590471529263e4b1800b0096006412f8543090a122423f8151208e263a48dc5d9123529e67328263202a1484896857e931f1c3c4c7867f0b66171a4c7c70f17b225c6434860e9223319c841829c91ff097c5ab48f98c520ada461c3410e462a9c5bf8a6c8ebf005c00c80150ae2230a262c4c50ebd1ffe5058a0f13fe270c1188a168ebf16641f3473b919a211a2ebc5d70c121cec3af82310fd724bc22189ee8ebf25642218a9284630c0410582308e77))) (q (q (ReplayFast.packedGroup 6 0x8647f1406f96a62d545998b5700de2d0a589c0030e5a2c4a5e6c07900fa31f220fc41f08292eee26e841a8e2b1c547da48e1801e238259cc7231671210e17a8fed10850e6e097885f07352ce674b8aae85e32ce410182f08ebf1c3c300875f0ded2c1e13f8267130709fc19282828c5317f4301855b0c511a1e31384a688b7094c19f425784ae09fa00fc8b30cfd000e00180ab003d115643c858a850f2e844f98cb513d5000e34382871306116c00f80030e1e115222dc01f130609fc22d8b072076441426e8f18976b25d44fb836113d52eae00d81791e6d2a8656589b7155639a44db8dcd154121f617c887c907b20f425344c988d21322589c84d162522b638488ad0c16176445985f0962f01f41334a2b891a32ac77949f9803e02ac826468788b61a1a4c1c5c3003d0a1e22d82868d5f264c53683611501023637e808d09fd1a1e813801e850f0a9c00fc287003e1a1c2be89ca8d0f1abc3438067048525ee1ad89d481cb039406f81d8911b223437b48e58af21dea422c70f11591cf618790e28d5f007c143831513951a1e143801f139512fe4c1897b145504f62e391268177352c0f88c3b15ca087a00fc01f044a02ec25f85711a9604f467f44bf803e04f43dc444b8bbe157a09ec22501760c3c22d84be8177007c113828703e2007c3578e8f1df234bc82382fb0176289a00fc22500be007c384844b0d0e080c2d389f90ab6438c6bc8845027a183a343c44b1df2411c7478d2f0ad2016c11282871755124e2e38f4e8897007c3848f0b0bb2176c58b85f08333171c57786b90ded007e112801f0b4e018c02f870f176a15c44fc90e31a9635e457290f10b36224a080c3290569007e697805b044a0a1c74790471df2007c2ec85db020215a45d541018de63be4343873c803f116c38781f10c1e112c207809b081a03740318199025e007c41f88650c3e189c0ec81010925112e387860f176a15c42bb81f11ffa3dec07580bd12360664097801f089622a430f88e483333be40cc4bb58e1e3c2a575c17315d507ae1c281eb06fd2c5e28e88b2897f1c3c10191391af2177c64d89fd1aa6313c25f8b16976732a444440bb9462281450f8a2d1962082c05d4aeb8dee05c45754bb1946a0d844be498386b60d644c14baf82ea219205dcccf0175208e4118384975b18944264bab944e272c5028a310462287a5d1cd0904391d8e0188763004126d65e68bf717822fcc0378bf4893718dc5fc4287850e26d424d8ce1215526d624d8b4e8c6f18dc4da89bb09aa2b1a5cecb9d10c92e864fb89f309b225d24c8c35113212e7e4fb835f13d50ce619e817511f20ce25cec17b02f21a925cdcffd17c115b629b87ab0ad92c163878899a29a1a0a43fc2b71ee91ee65828b4c895712ac68b85308f6314dc79283ae8b4f177c83e44bf8b8e145224dc49b050e09a40ccc1990709112e2d985c7117e219437b862d0c560442143c5bf08b60a1c30640ff81fe32ac248441f87ce12fc20d42d780fe22641f3428788b615c4143844b0bba420480b8d44850f2d7c74e845b193615dc2b88269050e17b420f807707ea235422586f30bb23d941fc8b4320d22d4405482d716b6161426585a71fc62d84351867722760df22c5c87f1109107e22d8c9b04d20a1c2f680d108963fac5a98b551686107c5ab444b88b644b220fc41f08961ee475f406f8b1601ba2d3c53b0d52169a037c06f083e1ec47974b99907e008407f8158972f121420b4b958b360982314c5310eca18a40a04b918b361bda143c45b04d23ff462285ab0e1e326c30781f1050d2e1e4ef89e993d60bf44f44b718e1e19ec86b86f11fc92bde0ec83350ded09c657b8270912701f4132826302ea177c4494a3ba1ce09824d8c35706c60d944d8426b969e2b841358b42908b16c42dd884514752dbe38485bb11292db60178b0a96d342a42018da8967f164421c4b3d8286075c21c4b398eca0bd259bc1f31ef92cb63b28d32874f04a41c242eb83ae0bac14e416582ca0e9a595c5770e1e15c433888470a2a0dfa58cc07d1f312c5e13290e50ab6439a58ac17106fd2c4e2cf85308447088c11d4b1180fa099243fc03702b50296052809b10fd14f629e906b1775088e2ad822295eb187c313849085230a4411d4af38dea1bbc33f4af18ab2345a461c6f710c732a44614763907e37aa070c0dd01c200c443180970ec52bbe2e3867a87b308f402583d8935b13644d643d987b208f2576cfd50b992b8e2cd8ae28d471a8c7d44aeb9faa1a92574c7090c15285650a90f08a5714ac28f85cc95c70cb41304adf87be10e23c2c6eb0f092ad63898b18951723741e74a879876086a53cd01f02fd1f2636087c894771d9437b4a158de20ca417a49ed85320a6c02788c8931f013c11045a9802a16a2466c8cd224d25de46e83ca922300c46b448ff8e0e43c214fccd7080607ea142c5df050a0a7c38785c70ded2326684822091871a7429845a9801a16a2446cde10cce14c2443c52904c92166196837e903b36bc19f86a10a611f3638386e0897312e478c47c98d961bda3e2c1b50b5d1eee2008ffe8ecb19a433285308ec720fc0ec474d913213323a5c285053e179c2f1873d914a17c22ccc5990ded1ca633786750ded1c7e8a582988c2b0a1414f85930522185238dc32b06f91c5e142829f0d9216d42e286270a61) (ReplayFast.packedGroup 6 0x346c21c42f38cb602ec02984551b722e220c6c53f0b263c9c2e387070cfe30cc7b788b280ef196c2b480bb00a61dbc1798ef90856358403b8db9188a27444e9892b1392270422381e50ba60ef4782880d101e13443a2879f1baa36141a0818d1bfa25ba03bc42b01763e5477c865b05e610ac0ad80bb00a61cb445c8e2300ee346c881843d080a15642bf85412332433c79c90690f7110ae77c82f30cb615a405d805308aa36e462287b513a2274c49589cd13921fb438081e50ba202e46ab8f4d004a17e4215880d101e1f043cf8bf51b0a1a147848f3488ab014c40b81f10136115245cc1e9013e162a40bc0530cb62e223f6c9d312561fb44e642f382b604a40ad80bb05e6096c77c865b1172014c5d985170a32150468d9199171230ac21d843d07d6433c40b4c2b879e42ec7c34bb385e6196c0298b89176623544878e389767014c32d82f301762e2468d857f0ab210f25c4c7b51627117c5ab483b840a20ea45cc65b02b602ec029876f0276331432f8af1096233fc712857f0a8219fc383881798561ee64e889c913a624ac4b785d513a9196e0ad80530c823be45c38b4c8c83000c396870f1a6a198433f8f230c4a2eca314c6f10cb62c4a179c2050176056c6dc8cff006e01d441f425b840a00dc03a883f033502ee0e88d1480a71ee411382030ab6352c0ae81d100a614fc837857f0e1e02ec6b1875d171218a205dc5931a49014e0ad82270ab6352c0ae81e90ede3be412d895f1a3615fc2a0919900a61d7469a88ff070a4112029c15b044e156c12d857f0a8246642a18d1b1df21dbc05d8d4b02ba07a40e8805305e6190440b88ff0709205e113855b1df2082465f881685e7056c113825b0ede156c05d8d4b02ba0744029857f0a8216ac5948a1084b7056c113855b1a9605740f481d104063be43b7870f0aee096c6b1821d1a6a198433f8f230c4a14542c3833d05e60e1212dc76f044e156c05d825b1a26349c12d82270ab6352c0ae81e90aee1c3c1018ef9117246648788c431009344e0ad82270ab6352c0ae81e903a2345c2bb82031df2344c69a88050bbe310a12dc15b044e156c6a5815d03d2074468b876f017616ac12d8d278c0217743ff425b8e1e080c45c91990cfe43c4454880504b635fc5084817944e28c450f8a2f06023e7440b4d258e1e15c4454883b0cfd348e2ac8a8a9a372bcc2a090028c832d346898b6116960b043204d1780063c540298d631b31344e2d58c2d06f9310e1be838504b61292594cc43169d0f8629483eb07c22ca2681c65f079d33c66ec853099df25a4670c08b136d1d762ad875c99b3124424a84dd19a9333e205848e972f2e5c20a4c3b802a05fc61d4c918a86243a320cb6116a22bfc6488619169518ee2cb859b18d9155e57985568a1b1904286863a999713747154caf8f3620246574cc389a639dc46287df038e1f546a84cbf8caa3ec48654cbb80062532657c5a50be932862a19092993f0b045a54557981e14fc2e6857f0aae128a64ac1070571324e47c81c1191b040c2474c8b90da10d2644cc89155e0d9c4d548d38cea187c4694afd9d0e2bf2498c529126132261ad83591375321e5578aab09a62aa2641ce9721662a02469c6a50e510f8e1f18a2a858b0b144694a3983a628e2640cb5116da18f240ec175103931d60d681a103b131be20e8f1c8bd70ae42f58f58929f253c5854c65825e02622b3c5db0acd31663a5914898af1bc47b64c558e2244da629c95f2081313e764833104f5069619381a5070130d660e88a4986715147ea86b90b9930c60608a2497bf3624419410ba06a041e085810703b1047608e8b4c858f2c7c5f782c717bd30be5a98b591e862d2a616cc45064a16aa57ecc53070119f6383867c8f5714dc679802d0f552b7615f8b4a8b3316542cc4a3f84d228fa541cafd005e00b456e411d823a2c2a4a7c2cf16c124d649a8a83129e11044a94c2b870a16aa614c6bb1819309e3258680984b14fc487479794fe29dc3cb8a7c9843040c82b466b8cd6081c7e44c1f93060ae260ec59b0b2e1ca25c4c6611fa920b633a8b888c7b314431e86e3905a2c2a255c6e309552ec65d88a26982f074421e4c13a2ee391a15dc3311d960aea608cd6116061b7a607c5210a3215fa31ecb51076a2d8431e8b4a885f01342174c0d8de21bac33d446b88d614c2604c4790835301e37a86f30c6221b2601c9d11256111c4e94c01992a3c725f1c3e9098d28fe46a8c448973105425c841a902b1ce440a49fb947e26da0ccc7070331265e251826a9263146c2e642ef85de2fda3dac93113f624c43da8996965311d42454b2390da10ea57ecafd00562c8a57fc02d15c10bbe57f8b29030e30045f18c1105de2ca2412c2ef169503060258ea1018220925ffcf7b06752fb657588c0971319bc7ea88a49473073c0db45158e1e14524d8c5c51471236e1ae88da8fdb11043f644cf83a2133a44bc12f112d05be0f4816e897f26c425f47c584e61f12177c02f05dd22ae74888aa8a0b146428242e38a520b8a425cbdb10950406316810096ef2e24005417b82f62fb24fcc0c516ed22fe4fc88be97eb11146ba413f827e40c24fcc9f90e592f6e7ee872c8eff07743bf4429888a10a25ecc6f522211e5e2e887968ee30d746fb438d83c20e32137c26f0ee12f560f490c0979f163484842199906)) (q (ReplayFast.packedGroup 6 0x8e8508011004618f40e082b721fa148c75b48c18042234456f4663950618f2218c5cb00b20c4c8b281510296054c18a830f11c2428401180310b72100c5b4845f0cc610c45d8867515ee23041b78fd711a52bde13d8af71d912ec60ec8bb10c792f2681b8bc90f952ec680c8c4e967b157475b49779eae25da14bc2971d71273611a890e9183076446086f692ab122c5d88474852f358414b43cba176032406683ca852f0a5c875851712a9198e22f8b3d1c7101665b48058850f198c7214059850e172c02c8313125709e413b853f080e0fec058865b062a2d2448789b480b30c4c143853f062a01640748f9703e236e425b8157017e15fc293885c80b30c3c14386710cf219dc18a85cb05f61cb402c895f20de1dec0808bed11de24ac4e686e30292053c0ec88730ed901665e98287062a172c6078b490e5a2d3c13d8c830cb605c4126825303d20e6c0de800d002e04dc02c840311a22c925e9c287062a30925d9cb3316a2334c5684bb1a07e1252478c8f100410a1e1898286967b195422f812d07da1da2253cb3d094d0a1e5b48286975b1c4457741bd837a33d458b4287850e09d45a785cb15e2196a0b5c3d302d52e7671c876c825b117c1f686de824b04b40924287850e02c45ce4b9f85862d2a56bcb3516622b5a5cec2870b9609e4534c65b169d0d1e5348a6d068e264a5c8ce1918e63ae25c0c23f06163ae24e3c437086a032c5c042979ac243ac42590a7052d06de0ea81d1036d0a1e18a828691cf070424844ab9fb222ba143c27b06820a1c6d08db90b420bec18788e709562cd44f589f513b22cc44e344ab8caa157c3b6876907da10ea143c4ab050d239e6b0876d88be2c92255c20311cd0a1e091812b025205240a785cb04d20bec5bc830f062a09ec5c885c90b7212ac59a8b31050d12ae1c083170caa157c10e8a870956148c0ea88c102fa1ca423a8c5109162d4420183f715fe0ed421d8b550f46258c3fb876d17a52e463a584b5896a0a6a5c4c63716b52e1e81b838096f321846dc4ad997822b646698bf0869b3a4c1a6903d13750d361b3834d15492dd65568acd06c226e2220cacd1596110455e47699f4e086c2af804f087912363b481c109192cc649789f5088e27ca56bcad7050d2bc627a8ddc93ab22bc23a83c31c89274e32d849a91a3031c46843438686269a4e8c0bf10b90ede37783b6939f21d40ab49cd94fa29fc4a68a6d088e1c624e3c5d3023d27064a6844714f906ae8b48c82833f06ac0cf81d8866707641998c9492f704ec253888d8dda2232255c65509521bb4255442187da10823cbcc47056e04d40ab46e783b232ac5ce86f6846316844b0849514da298c4ef8a7d148e134411887970ad217c437344c1882612342608ef292c312440e082c4911b1bc437a888c92570e04652863686d3217c682435186a20da4552406d92c2170c495824100d925864b7892b92c224aa4b7c24100a525862e1857d00a524ae2be806c9253005479548dd936e110c4d94287976a0a1a420c1e510811b6e36d8d7719dd096e12d89ca879b23740ec83cd018e0082490cafb17ee034c56c48f1907e01623b2c76519f91fee43987fa917301e459848919bbe33c2442c0111f25205e056809f107d203e80f8e228fdb040c7ac444988922ec22b9c57319311fae32e8d028f732e7c4e1897b1391108e21181ba8db71b6c4ae47b58872322c06583ce8c53197431446af92fa0d54511468792522584490465b99121aba320cb911ea518263d78eb48bf3161477d44678c122aaa215c1d1112206e216cc69906f9089e3698d9080db01b4215414195e214c4331868680db014c0ad80bb0282156c320806d043a18046b1883b08cd050659b815b0ede000c39680530e1e21142bb8641028204a454a8489090a246c2ec867f1a3e324c20090d922d905060a0815b044e2cdc3208b868283000c39688450aee1c3c2f6805304d22a542c082d880db15dc001872d108a1c3c64d806d0c1e20140a08bad0cfd119e38780030e5a466433f90f11152119c10e4125824a093a233c2510eb910960eb914680a30f3c1e4805122b50ec676c83c885b32de416c8b7480a739cc02941fb99ae0ff40fd433d881243fa12dc92f011625d203bc9f50b4a27da029c76f02b6044c029807704b6168477c86810c6617e41d889d113921c140f3865b13aa04a44b7833d06c213642128fdf08ce273c3b49119138d196e09786810a8a33ac5db819911fe164c3b48cf705110cf64b789d11392079c382812f19d616844ea87b909b2119c1d189c70b260cf22fcc5f90d010ec603b86811df2096c0ad83b10bf304a47a343b182b604a40ad80770d0233ac77c80530ede120432584870762132c4788bf88b1704a40ad45578276223425586f5222a421212dc15b0252096a144c9c9138a270c14489c684b701dc3408ef91e7e096c0f880bb1b7204bc22ac09b0b15096e77c80770d023cfc77c84550e5a01dc340805304b6192c3dc425ba0d216ac05d815b04b601d40f8858a80ab015421e445580ee10ae7458ef485e712248cd418d8fd627ca03bc0bb00ee06347dd8db8831b196c03b82f31df2014c0ad876f0e5a0634215845503d2049c0ae887507be221222ac72d031a16842b4845504d63d1c2ab445593a2274c495896f0f72359426a8d93139d10ae05d83fb080e) (ReplayFast.packedGroup 6 0x5fc03182b1060e13cc10381f1070206941558861161d0ac6189806700be052c80c8ae50436081c0bf806302f607c42f881d912ee037443085cf09e6081c1c2838113060ac4457447180ce3a8468580c115ca1484588417f877205ec247830f00ce0bec0a58313093604bc854805f03e2000c1728c0d0fba11c40bf86370a9105fe06e809b20fe1e2c655817e8a930704162879717fe2ce45fc447183e211c46948864893742a40bd848f00be07c42a4851f0a8e150c60690cf070a0e0424d878b81ba407c3b1454982f6123c033800305ca30342a490cf1e9e17042e585b50cbe171c1be801d0f1515260bd848f21520e141c080ab093708340e08b5703e2000c07580c30dc62fa20bdc489090605ec24d80a91585126e0018549091205ec0ad806705ca11940f88159027204d40e9848308fa192c6759035099621c40fb833b1672126a438cceb00c63be417cc1d3070a0e0419f820504a620fa172d09316ed05ee241848902f628940bd864b05f6120c244863303e2017c03180670152119417288d710fa0be4438888310f60c4c3fc887682f7192c2418313061e42a40bd814b148604bc51b89d289af25fc26b4a43890642a423e83130c962d6c51ec3811d0e18da51bc48308fa3a1c7268a36944305e45d74797887e0ffc61c85ab0ed2285c38c8a0e841b0ffc58d80e482f712240f88645061e1e5c18a8483215211f4189864b07762884106812f09ca05ec24d84bf96723b8c25f420d89123684189820d1b7128866d08a2110e30be44384a3788fa12240f88d2922462192510ca211b7128960548bd4944307c401c809b09c904460eb811111a126b64d68ab08bef17dc5a8446d803611b441e43d18e1e0f42412cb51104a2d824fdcd63131e0a621e8c3d10c2120964128b0a912b191444a49d58b86008a4e3c27b13832f3442e466b8cd63dfa4c8c3f710e926064468fe692f735fc16542bb80fa0aea40ec01d10391ade35b8a2092f3027c6c649438dfe3392422c527108914165ed85048d47165c35144c580fe131218ec207063923d6396800311e904c6380813087b315f41ec493f887e2a4a17bc20716fd086610c82f692572dbc30644d7948628f426b898091431fcc286484b928624fc4a08445146d1da650d897909b2285a35bc35706960d9454e46b5a0ca299c4c88a0e8d470a4c7e8466b805a384a167c1e51fa50b2e16782cb165e0b245fe42cb85960b3459042cf97ce2fbc1678b1e8c37041c159424f80462df412744c1887210dc2f283ce849f093c01183f309820ffc5ab89630c361cb42a383bb091e18f6317810f08f1186e371858d96ae14764e08a7e8983102401142e38caa1b7c3b44233846a08cc1858c3f17020b8a246cc3f1f4e271a23cc8d110da10e2220ce2903710b8e21a8437009e4082069cadb01a62c02127c12900460c543968547049e0ffc1f9895f1692322c0d5424f82a2008c18a82fb07e60ffc2e58da90be22b5c1878655086a06ae5498b56825b21cc21d40598422093a011c313004619dc02c80230472054429f90931052172c4958a8319b218f2011c31300b2172c26082e3004604b413c827500be018c3198153029605442d082fb08f206ac3128e29061e2da40728f57091a23642688b5713f62a9c35a8440835711e45b481aa88f3147443c41ab91b20e0435186370b1a3dec0758be11eae02f423c8bb8825b0164335802385c6130402c815302a2008c2e58269035609e413a812d0c361894714830f1b6a35a230dcb690c3606045418b5115c217dc1da87ad0e7e3aac0498b1d001210ca30dca8307021a8c5a886370bee0ed43d1871d0b1a2d5c4b18b3318de2d4a2c6c40316b504b60d584c100b2008c096830f1d4104b613a8d6116d204b459241ab89820164470815302a2008c2e581ab0b1a09ec05883fb080e196c4da458d8c3609346418b4e8357130402c815302a2172c025806900622d3c0d5865a85c7130402c82e3109609d44508a2500be018c0a581510b9616344bd86b711b20e0235bc32701ca308435b497b8dc60c3c5998a4713be082c53148a1909609d417184c100b20c3c060484b80b20b8c335c05f00c6054c0a885cb0156225c53442e3898201640a9814b02a2172c33582790cc622842e4827504f2212c171916910661242171c72d07020c9c6b481d90022406c248849505c6070426e89d490970b8c42548a1809601a400886e79dca148c773466b80b2054c0a885cb169e196c64180b122d1186e13b859304ce45a4534442f886210bc5a8458d840e1b8c450455d8352067465944efa0a210f2260c05904664352218c4ef171e14d45c5442f92122c2a0ffc8d10875008e02c804d00461bd421781ff21022cf4061815319ce367c655827918c907fe02c80230aba163437a872d167a17247f3402380b2008c0a5815303fe17242dc80ab1b3e3dec0618977200225ec23686b683ff016401181530296172c06f8eff03fe16e42288f892002148c2b08ce70cea1b9a0ffc05900463bfc033815101c62a0c06f806302a601341f684511f1240042918bc90c7a334415a91490cd5008e02c872d086205441898315061e36a401185b92142004401888a5206a2d5c4b183c30e5a09a42e585b9114a153439484c108f20fdc26e84f511a6196c5a88317169e17dc5a58b5916aa09d430d81ff1685))))) (q (q (q (ReplayFast.packedGroup 6 0x149c07f40e5814a01fc0618067028e017c05f81f121a2000c1be878b0a4e147c2bf82aa818701fc05580bf00a607c405f807f1fea1152052c0bf21a2039c06187810149026e03f81f102b2074c09a82e501362192052c0bf00fe039c0f88385014a037407287cb041d039605f81f10329029605f807f1a220b9405240bf862601fc07280bf03e2052480f81230256000c0738023070a0df419380eb15ca454486f40eb81ca02fc03f840702a23832072c00301ce02fc011807f03e2039406e8227021a41fa072c07f017e36847dd40c3815601fa05fc07f01560c4c05ec38509e60e141be8f3f034901fe0f880c301ca04bc03f81d7017a02fc0bd407f8186039474480c303e203ac09d8159073236e4033800301860394328807f01d607c409d815901fa432c5a4868081fb04bc4e0828081d7039409780c30ca203ac6dc89c700fd03ae6dc806701d601fc03180e5025e030c07381f10006056409a883f01fa094c179864b05d903f60f88159026a1944073800310ea0bcc3228c23148103ae177807f818607c407e813b02b20e6407e813b1b72019c06181f100fe03ac8658b670d0103f603f8db900ce030c072812f03e205fc09c8b0f02b2288414485451e4603f2144c1f1025e0f520bfc0c301ca3a2403f8db900ce018c061865101ca04bc07381f1000605fc091885d07c6151481a83511d42192c32290a51e4e42742bf8bab04d6431c14443e39b72000c0f880e701860394031806700fe05fc0a3812f01d61a044af886b080625520bfc159026a05fc179cc530d0105fe09785450c9619148528f270f8621d203fc0e5025e05fc06181f1027205646dc8b0f0ca2018c5cc807f05e60394097817f018607c46dc83d5961e288403380031a6a1a044af8c9482ff030c0728e8902fd0e66240914686a3019c4e08c3082ff05fc1a880e5025e030c328885d1b72051c0f881d900fe0bca1a8c0e503e205fc6dc8063025e030c0ac8135107e40d42d5864b142212fc5a7417f9b7207c40bf813b06a105fe06180e51b72019c07381f10b5605fc0a3835183b20394061812f144225ec35a417f82b2258424a849103a604d44e18a0b141e070425d817f06022f9a177c0e5050503f659689fd01f908c6118835113760d4c4d342318d5e28d2072c23100ce017c06181f1000603940eb80bd02b22174158c527040603fe28f857f218e21e2072c0ff0462039406180e703e203ac7368c7d0f96089c20183ed07aa28aa07fc23101fe030c1778ef905610bbe02f81f103ae02f40ac902910b90ac60f880eb01fe40a4118806300be039406180e718fa1f2c5cc82b1170e0fac1f142b189e60f8c1cc420f9d0a192c383919d0dea1b8410740ff9df203fc118806300be039406181f101d63ff405e815910ba0c74102882281ff08c403380e50186039c0f8800301be3cfc34080ff12be31f43e590408463030c83a410d800614ac17740e59df23e34033805f03a6030c0f8800301ca0564086857f0a3e14fc51089c104fe0df2086c5270cba2884742838081cb3e3403380c30d02192c1c082ab1441030e07380030462008c14183130186000c07382310046173c0a58151205209fc0868ae508ca0e044c182b101ca3022232c00300460dc4368916a821b08c400180e7004609fc81485cf02a207c40ea8b1b00fa0e044328cab2339030e07385cf02a2000c118802304fe0434073849103e203ac06184b8821b173c0a880e7092208c40018023092a04340a580e4821b09fc58d84bd021a2d02177ca21070508c618984650006173c118830f02a2039c33b84910382184c4b0814b03e21e5c0728f5717d20bba3cbc12f14421ad635a8b4e84630c3c2e7861304621e368568b4e85db2ce45a7423180ce017c0a8805b01ce000c893864b0de20bb42eb8c590461184e2e780670296054407381f10006184c1be8385061e19dc338919d092a1f240e086d92006208c28f8a208c27173c0a880e70c261e0611383848c2723341c245cf862641cc091812b01ce000c7c68b79040a081c0978823004609fa2a4c6750cde2bb203bc9cb00ee2e0a24dc10d0935130e37886eb1865126e03f84c312190bc627a88ec841b20fc0bdc85d02b103f6690890b05e1039e073817b000603f4033820d0d0103f607e81f101ce1eec0ae42e5840a081c411812e81fb07c407380fc81db3a1c3c640e781ce02a4076877501cd03b6076806301ce017c0018067041a0ffc60d82050f023114409886e81db039c05480e701d304a483940e781ce04ac09181f102a20b940768861025e081405e80bf063a383407480ab0935139e5af853316b90b960738151024604ac172812f08022de2172c0e702560ffc23f848502460b9420080e702a2048c0958f8d16f20814814849b8626208a172c151029207c4103832705ca2de44308a790c250c9e103832710c2318a172cc7717c504264c18109160d0aee38c8aae82ff0b1419d86b481cf07c40bf8da101cd069634c90ce81cf3e84073410783b2041c15d417f82fe06940a581f108120ff4273840b1ef60a0c7ab80030b563f845ab41a58006019c106817f08ee052c8a381a4841b150c17241a5834a0c4c10642b180c6017c0f8878b17362884072420d82fe052c15884f3070a08341c042b180ce0aae4098878841b11dc031805f03e21e2c1068b9a834b) (q (ReplayFast.packedGroup 6 0x1594170822321aa13aa111c5270e7a179421c80c7086a15842ac82e10a42145c1e8822300461a041e885270a2e14842f282e1086a158421c80c70e7a088c01185650ab20f1c3ae841303ae074449942239cb2088c2e643d18bca10d41e183c70ab20f4239ec5e5086a0f1c21c85590aca1cf40ea8a848e7b00c43ba873c8a4f179421a83c70ab215943c6875d0f1a179421c80c703a210d417085270f151e362f28435078e0b843ba8435062a1e2e46384148eeb00c418a80688a4f149c4274773929a022c4c9476389fa17bc4de475d80621cf611e80688dc3154c20781b68cd700ac1da87ad0ea21b843354739805644bc0c386e18012045a363c05f126d000638e80008d6f1dec02946b58b5201a2188c1bf06211abe0df897c85eb075c17a898e8d3b301c21e468f8a760eb20d8c1b10db90a96387867e82d31a3c152816886bf001469d8ea286a707a434e8158868b1adc1a98a7514360d1453543538d4e28341a9835f14cd1a8e032857e8d3b017c3968817071519f60f481290c060564328c05f0e5a215a309c079053d180e0b88a850b9e0c5402f81e902e224422ebc111056d173e02f872d046116b602f872d102d15e621a86a3086d13de5db8198898b192c27b848e872b37c4683433d83a2075c1ea41418afa170c0a0414383a2075c0ac41418006050c47081110b66129c2df86050bfa1cb40a08151006604a40a6885d10a62cdc28d90a308920e140258893098a26d20a0c0030b66050430185fd0e5a2bd444442318252215c1ca41438286000c39685b31111050e02985b3094e16fc2fe869d04621c7c0a1830905df320c1a18b4e84630cf42d984a70d3a17f4301861f0c4e050430285bf00062e548d08231070609ac177433d8bfa180c30f86271e7a0506302833d0281129e001872d115231e20a1d0e312521d720a0c5fd0c06000c39685b306aa170c0a088890c4e014c33b83f30812123c2fe80030e5a15c429f877b113a161c0a1873d0252053c0918c3a828717f4001872d0ef6161c3028c41081a2d5c8a5808304d63be41a141418ab2170c02986710c0a180c2fe814302820fcc31384a70761050e2ac88be828315642e180530b5a14a42fe80030e5a19c433b86050c0614fc31381410286075c2bc84388b5b17f430185590b86014c33b86050762189c2bcc3f70915152663d82cd11421ea211ac235192114f60c580048a5715142a4451f8e5a04b228dc05f2141138e02584bf806201a225ec04b00d112ee18b8ea48973198433e4355918e2dda049c06b18c21ce43fe8ee901260d5476d44a580623e7c47088111ad111c60a78149101d11964a78b4e8883360c2f9437b8b960dec8c743c58af242621dfc441037d0ef67a983bc81c700c40718d6887271b541c986950d26229a1decb1903710e4e24c86d4853f394c35186f6848f3aac6f28eda80ab075c02a421d8a32146c28f85450a8e16f402f83bf043a091c20183ed053e117c2f486df092a122c1e28d8b077a25542508d6104b20e4a1e2c0cd1ac22c4463143bd9b1625541e2849513f22172123c3bd048d11561c283e388922d3a188c26b0a5a25f210ec21d0a8a151c2018494843b017c1df83bd080e14fc28b821d048f17141c28246843b05441838311043a2cd412d8ae087ab00cc0ac43bf8a8a14fc34042478b8a1e320b0c24702c10ef62a38545080634621ccc24300a50d462f78ed2868f07047438e4c8687000c3968b2a864f2ce45508cb522e50bfe0a48a3885e707cc73642f1992a0ae400d810c85df248449e42e5816a312a16cc44d1b510ac610f806c85573114616891905650a2615982b50036221a125c5850495089e5e788de84471b1c209420fa0b20ef20fbc2751e4d007e38388bd0b6a007a0f8c27f229e094c1c041eb89c636241c1400f802a003c034c05f00d1069629f84a482ff06bc01b807504e602ce02f80b282f71ab42d6415f946624f42238a308223004400b8068821b011c06740ff878612a207ec4e10e8503ae0ea811081d30f0c4c040e789f21b72072caad13722b143728acc81c317bc51940df891e0ff424840bf817e277a06ec8b7079d03061a380e506b20d0a054c6990bad029e03e86f70b360efa04dc2230485026629e815e812f0fec447843880ff080c02b802080cf1b5416c86dc80c70c0c17f8a1c80bf01fc094805f0132019c03180030136025c158811a813701fc178805f8132018c02f807f0252039c001809b014e008c81488d8813702640a5807f0136037463a812f01c1026e03f8775062601fc04c814b01be017c0f8812900c6225c07381eb025213dc325849481330264054807e813303a403fc1f100fe026409c901f0136017c03180dd02720c3c3b98b9881373f7c04cc07f0156026403f80c100be04bc0f8809b10ba051c80f409b8182026407581f7013503ae03f80c101ba017c04c812f03e2052c07580750ec602ac2388f7081d7039c04c800301d6008c13e40eb818201fc0a5805f013204bc0f8878b169e419c6e88230818301fc05580c081cb40e44d540c1813204bc03f81f108aa0264097807f03e203047ff8d4502ae407c4e840a5814a3fec4be40c1862601fc203809901821124061c64b212d030604c8b4e817f272c1b18974814b0d5c1b189aa813301fc00180bf014a048c061805f00ce039413980990182) (ReplayFast.packedGroup 6 0x544335873903022d3c36980f3166615442b685ed0046100c18987b481e71b4c29585ed1df215b476e850f062e33b2047c02b076a1e9c3fe87a90fa61eb439f87a30fee2d0c0358c4516be21ec1248ed5011e02dc46284ae81c320c40048ae10056001c5a18225166a017c0708b5b031203cc6228b5f0a6609bc1238eab062e0444354873516c21f1c78b832681e72cd401a82250a36001c1ff83f300dd038620483fd0012001c13f8b5f188a2d5c30680e08013089459a805f0062001c850800907f6101c0374009844a2cd486381530062017c6b4800901e617dc5a88831005e0ed43d387fd169e11bc0038b4316be30dc13e85851cb205ec0d18b5a81e7103459a8031044a146c02f90c708de001c0a8827d1cb2102c1fa84011cfe154c5ab843706b9002659a90c702a600242068b5f0802102c5ab850302e9002659a805f218e11bc018883102961cb45a885f70012060463a8433008e1f0a004c5f7166a431c5a88831005e0ed43d387fd0f521f4c3d187f7073e041c1a0805f08de001c5a18e5904d209e45af85850bf23b6c0be856b0b1210cc2568ec1001203cc07a86530c6a1a24125861d0f220c820becb3500be431c2378e5904f22d7c13485f716a220c401783b50f521f4c413835116ae12bc20284d916b5041e59a805f218e11bc018883102a61cb40838b510bee34746a480f101ea00846598b59169618bc7d24107966a017c863846f02a6041c0c0901d080209e42058b570a062d7c0bac60d1e662d6a083cb3500be431c2378153020e4074200827908162d5c2818b5f0c1a1d8c5ad4107844a2cd402f90c70062054c0d08d68800f089459a805f02ea001c0be8b4e800f041c5b08b5d0a6a2cd40ba80311062001c02f818316a235c448486ab03022d7c13b85ae8307041c5b081751062001c2068b5f0d56143440c874f0a7a102c5ad417d84e612920bacae1166a431c083845d02ea05f40c1822922a1060e8638831020e2d8400384e700560c4c5a5846d06be0aa435384ba82fb2b8459a90c708ba20c40a98151169e061c0be82830b5625f40db8d431ee105f60c1800702f9060e5708831169e061c003810716a210c4484417d844a2cd402f83ff09d60fcc5ab825f1b5215820bac107044a2cd48638175061e07020bac15302a2017c0ba83311966142a0bac05f022209d2003c107166a017c863845d02a605445ae846516661b8c2a881fd10160c945b08b590a6a0e9430b800715c208a48a88ec504ce2d7c5aa85810a521d6c17887271dd9001e0188273100e1f145818006827b00d428d41078526098c5a78225166a017c863845d1062411c1898c1d04ce180c08381d502ea04f459941758c4a175a09ecb9f1a0221dc105829e820f431c59a805f08ba0a4c60e82670c06411c337867504c62d3c0a581530e5a220408380a7066a05d40be81830c9204f20c1c831173e431c18990470cea017c39688770c9a1914842855708ea0a7c1058182853f408c522418397862efc0c18bc485271d2c1128b35218e0c4c823867504c62d3c02f845d053a16a430f81d50c9604443ba839b056e2ce419b844884c72cd4863845d0296054c33a866f183a0a4c13186d9053e0a72149cb35218e3074149888106562c5c3a5829c85272cd4863805f08ba30743968293021a39d4394842f8bca2292149c1d508ba19d4337842f183a0c4c0a98151049a0a4c30f87290d761a948ba8380885f017c01882731f3e0a7c4404327806a146c23e8c2e8453089459a90c700be0444114832504eb0c3c159422995c238e41228b35218e05443718773110e09a4282827511062cd4112843f045200d42f886b48453139c59a90c702a21b8c418822900be1cb45a8842f0a9621ec1898bad092606041934887844a2cd402f894d1062431c0a581531af6284436c914b09d6022c273890916a11dce02f824d06562844542877291072d5c306805f0dc636a449a44ef9d8a13ba43ec3db087921ee0c4866a90f314fc339866d0aea3f544598aec8af3391c46a857886bb09f48348082859303a426040a5814a2844536835d13250af615e82c9161921de43b887914c20d84532487986ce0d645484877933e26341ad89a28f6b0e145fb84650f6914ae011852a90e3017c4b1439590ce22ea19bc24d066e07541ca486f80c201945e540d7816e035a435c00b10cb0fa421e48618876002a427c23906a920f602f845e902701840328020901f14dc7bf47cb91a210da3e4c88d10791f0e07880208f77050408c428d8ba60a323dac43f00be36a428e4797891a258a25ec0350979199e68f8f4e8c7f005c008806888db03d430c863e874705041d1445b802211b202ac6f500a903fe33380fe82f305e422d435580be0d52167c1e700be0b3a098c1e502611e3643687b48f17111c66143e187d20f82028c55900a11d7609788908c7b265c6224207840e18f2199c62d06650ec62ac83b089c305cc27088f507b605dc3ae81e911ea076642b81d88ebb07446dd88d08e8f22cc867473d8c96433a398c6110282183a2b0ca7d14ee2fa42218cba84c722e4131452785061122290d09900061cb438486d50c8e226a013c731004d13a67c8860e87a307d41e8401f9ede007a1e8c4e91e4e087428440d981b21d1c47543c7844617946d0843885c32aac2238aac8447179421a83c70ab2))) (q (q (ReplayFast.packedGroup 6 0x1165a78b9f1615001e84f84f9000e16fc02b816100be04740038e7f008a1474593404580ae01140038079012e20cc16a409780ae0604412400780be1cb40038161034101e66f383731cce06fa02bc09700ae06bc02f804500f239fc22f8417147e039a04bc0570dba06a40ce805f000e05847a88d1f008a025c090809b0476090c2ad8127018e25e445c83df087a05141e74127800e058402280570dba347c04b805f0e5a217a090c72d10be031c63e4095863a210a02bc05702de02540228161000e017c39681ad1b961cb437a897910be025e0d4819d0aba085404d4057876e01140b78dcb012a0584003805f0e5a04840938097024e25e402b4127887610d41fd8c3c80af1cb411e82431d72386402b80db18e504861db804502de372c04a805f02c2001c3968407187a25e41f6843d012e0484093807f047905be0228de706e6399c2c981e90379025602f80791cfe2c4c02f8e7f12c501e6003805f0e5a1c2403c882f1e1901e60a0857280df04a404a404586f601bc27c8161000e017c3968045034101be0f484f900be1cb40b88de706e609640fe81bb1ce2217a022c00700de01e438f8213008901e60b08078812b07a40dc8f6703aa041c68840798dea3a12022c09503d213e40b0800700be1cb438f829b042207540eb80c502de0da40dd80650d9212d48748717008901be0f484f902c2001c02f872d0b26201c03c87db163206e463e86bf0d92090c0378291034902560f484f902c2001c02f872d0272387404a8e1f0cca19a445c8d1f03fa16dc79541fd8d323d020d6c8bd09450686383839282af3d9c0f48157037207540834161862a001a073c84b16ad025e2da85590349018e073815500c6272417e89c480f301e4795400782521c1c1728007012e1b2435f8f6f20c6001c04b86bf0b62129a003c70703fa001c37a9126800f001c04b837306f6017c39683791cfe43a41a2816104421b0434b8695034200240d682990dc627744f189db13c20c8c4eb41ad8de22b8c309829c8343001c04b837306f6068462281e9077906861bd809706e61b8c02f8e7f035a06847a98a871ac224d458942219cfe017c1bd809706e6001c396834502c213e436a4161a1d2168435f84a30dc60884004871f13c624b44f289db02c2275a110cba30ac6088449489ec868b182c19bc4a30b6216ec2e34301878a43c2003c0070dc6025c1b988330989001e1bd809706f2283c02f89391cfe285c1b9872d0602055400343018e0e0b9604b805f09f21cb436a8c29233212544278230800f1c1c1a08e630f36202438289c30b421afc1728a19088e3a7c3a985f513fe284c2b480071822015c46442e58e0e16c42dd82850b8e2e8c63c800881cf283c4e1830102aa282a04bc09706f61194508409786f6039c0f48097147209ac6a185931172099204bc0e708ca017c73f85bf080e1b8404b893516ad06c62df8962835f06bc0d842298a4a1b6c4678aaf12ba374c42087e1038e380a05ac449000618dc1148acb12d226dc5558a3101161bfc55d80b50172312c55c42298c6e1124001822909b228d44b68aaf01161c1455d80b50172312c55e4229889218dc4be89ab13761bf416789430f3a1d1417284d1070a05544c9800312460d1c4d091191c7608a2172c003124637cc55d82e513650cce5658969136e2aac51886ff11b6071c3b8433182820cc42038b0486631c3c1988545000619dc203872d11290cc6203832b828217c408c43278a82187c298418b83162422192c1f31d190c8687e91168573219c2a082b90a610c1e2a286c30b6a22dc29842f18a6e0ed215cc58f18d90abe3888838855b078c85842a98dbe13ba14fc34517cd067e02f872d001a005409b819f0235041e02f872d00ca01840834295995e1fc2149c8a719d50a3e09d81e9020e0f543df41998b7616c40cc42778fae1d6213ac3f5098d099e11d805284c72d5c001870f18d236a42334247809a12fa120c4d903c2374c66490048453288c04589a682ab0e740aa4187846e044415c8f590b4e257a0aac1551a7a061c105c345169d07f61878680830f055469e867d07c5055677c81a31df205541058139208e34d4187866100be1cb438386cf094607f42fe839520de0abc15690d3042a08dc1be85eb12f20da20aacef9061e19840aa867d1d0a0e120aac139208e34d4187805f0e5a0dfc1be870709f207a411481d5009e090437986930d76126434a81871eb2229c088815484831c1c330872d21e2342414a86d50e8e17847dc890684531c1c64a83331b49082e09c90471a6a0c941478f8504163c441bf81e9066623fa105cd350e2607cc7c18b0e83fb0c3c25c8ab503470e140c4c67d06fd061e50a87ec83070c3c3308711215207d470084870cfd05f6378886282f7053442941758d0615ec54a410783d20e8202cc059115503ce26c89a881c30c54341408f8b5614b4357406f9ede3424120400996ba001e0378b3501c2431c02d8831000e00245708b510bee023c0a9815116b6062443d8589086609a41358b5901ea2d2c0e0862f060e0efc3c0406f81c22cd402d8831000e00245708b510bee023c01583b50f521f4c079826904d62ccc3698551095a15b424b85ed080642941fb8eb700dd03ce0708b35218e016c418800700122b845a885f7011e00ac1da87ad0e7e1d443d187f71686) (ReplayFast.packedGroup 6 0xdb61f483eb07b625521b4c3dd08790d9638388bd0ded0d7e2f885e1085d019e033838485fb017c17e42ef8e5a0bbc22f435d83c60e243ce8745190a1f6452443518c8a21b4636434b8bbe17747e5400d802a0034408805f1f3e32ca1a2cc571cad0cf651a8a3101e6289a198c6ff223a1e82195c84b091a002460143279f4e157c21d4323886a1f2c0818c0685970b2c28e431d80be057a188c2eb10ea10e42608ff910d903ae64584370c46189407541b7881606da09ec31502790bf618a811085eb2c845b982bf16c906f602681bc85df234443240ad827602b4254411b82b604bc1c5803102350bae439814282fb05dc8d240fd8a8600ec02f800b01fa1cb45ec817c819710e4212878c80fb191c17583ed0dbe01f422684070d9e1b342e2872d10da10f406584b70e5a217418842eb8d9e001c36186b90b8a16d420e872d0af20bac323853113622c8c6458f6f03aa0fcc1fd8cf720ce2fc45f98afb17f62f04600880e85d71b3c6e842e5884210ea16ac1391f150a6e02f872d10e64422127c315049e3be402f872d21de168417d829b0c66151416a89df13e627ac4fb87f9071a1eec4f889752236213216ac24f053605040048f1f0f7634d4225429b8656093e02f829b00461224189824e856300243cb8b5685370a6c49890ef00be2d5c0af851d169e0544856836306960d946568aa51376311c1b6429b82520c4c1c24285859e14944d742518096243c06f8d9883eb07d4746421783d204a474641a58aaa0962047c283011d066637b83291eb1061e66a9135038105f621a8439076204fc46841259c3208ea08ccbbd086903f6396854300162a3c1ee8bd9034a445c28f40c5818a21740a140df8bbe000c396870f01fa15f40a085710aee326c03680df152a046433090f10a2a166c6b1883705ea061c13f805281bf3be407e80030e5a177c338851511ca0bbc07e80030e5a177c338851511ca050464d806d22da03f42ef877b0282326c03680030e5a05f410b812501be166c6b181d503a2031442d40df81fa000c39685df0cee050464d870f1112189c06f417d81fa177c3bd82eb0ae215f438780030e5a27ec2cd8889025239ac1aa8af4823303f42bb85710afa177c001872d13f620ec8cc828504a205f435986b5067a0a7207ec0030e5a1c3c6a380fd0b660e8a07ec0fd0e1e351c001872d0b7a20b42d98aee81fb1c3c001872d1a8e153407e85df033204642f68ef9096611241c283ff17e21ec45fd40fd8e1e351c19885df00061cb40cc829b074616f457782850b8e187c4528aeb0c0603f46c7429b8e1e16cc6a3429983aa10aa06cc1e501b10a1e1b087ce84cb12f4004426180be1cb20fec05f127905f638785770ae21adc4fd817d0b3607f20ccc1991159096e113853f2006128a12cc5591ede21f43a142578cda16641934255805a00a45674221891219fa10ac5bf15d2193c2904195839a0652109c05f0e5a26042ac8286817f1c2c6af407d8b26098434c807d08061f7203ec0bf00fa1b3c34040bf8e0e01f42c982610d32081400f407d862a017c2c982610d32399403e801b002a399c1028463043a02fc36786c915de1adc0a09002817f087434c800706761b9c05f814120061dea05fc00904b602fc57d4211812e2164394419b870a0c4207bcc130435038e02f8b30815b017c396813b0f7e339c0ac804d11c2036a04fc20f145101b604f806d0429027e110806d84aa1c3c001872d0afa180404f80ad106e319c0ea81d101c601b435b86710b0e1902056c3310ae215f427186b70de2084c0aa898e813f0cc4387840500061cb42bb8571089e09542be86010336115c200821104ae1dec3388587113a03dc056809f1fb6122c313895481ef1cb43bd889d0d6203dc1c1906909ae2d6a12bc003089e09542be8601033615c41f782571e2a1f9c15842578aee0cc4387867f0cfa3aa4314419b8e5a19dc02980310fce1ad4470810d026e3c540cd811a84ab0cc438780030e5a02c442282310c020954193883b0cda1c3c654881b0662096212ac2310c0215f405080af01620fbc227840508021c3c00182570fce1ad40868ef904aa19fc3af888084ab0cc438780030e5a15dc42280f7115218a412a827305d9095e2be833104ae099433086710523201403642658e1e000c3968577108a03dc37b85151bb609668d3827c84af15f4198870f00061cb42bb884501ee095c28a867f04b209f44fd830907010966001872d0e1e1bdc12888890c56122a12bc57700061cb445482510c5108c610a822186621c3c2f8860a842b000c3968331108a1c3c30585d91149084e38780030e5a177c6a3829b0a2a1902108c4050802084c22790eb042a1c3c108800306621cb4326889a842b19dc7c7806c8427113c87580030e5a2dc42b88f8f19f60f2480b806d0cbe1254118875f18c5084630f86230bba41820feca3b04c906f6023843c8377028412b41af835211920d6c1c1091d06a61c08983070906960198b850f92013406d419d80061cb41bf817d1ee901464c18eb0803300642a1855919421c3c579919910722a547f2844f00a105be03a8e5882c31b4435d86cf0e79055e1ee8c8a828b237449141278a823dbc2bf412180061cb44264107902e0562003c64b000d039e6878d0d0137154c08340978d8a1aec37b407996da2d4202bc12902ad)) (q (ReplayFast.packedGroup 6 0x2d3a046c0c713aa02341f6800916d20554171845e818f0234203819b0b72172407480c700120434837805f16d20db2063c08d033616e42e480e90406243c2e38bb70d061c4402f845f084207540e880c70176044409340e996920864004408d8806023485482f6811b047c0cd85cb13ea0fb4201843f1df21684226845101d202345a4906f06db02ec210408d8d0233ac31989eb125e27cc4fb81e30baa25d46cb89f109a60232074c4510e5a113408f819b0b9216e41f684070806043408888e119d62edc0de8021006606540a184cd05ca03a4779419b87da101c2018ef9043a014c086805f16d233ac5db872d022223843b68365037a3c9c01080331586066a08fc9d5043a0bec4fa843f1df216844f5836d13de174483c811f12ea001c3dc436d93ea0fb421f85a1089a27cc0f38d6d0ba6276436f8d611c720f2c1e1861482332d2408c435d9d6e1dbc54542199f4e195470c821918e50cfe436842116450bde02f876c84f31c4c55941f780be14720bcc6770a8215f41ae866d0ce63f5457682f706da017c39688a70c420cfc13c8ca70e5a15f40fb8575070205e440e881284f31cb413c857d03ee15d409481e90d462b0c4c88ee0867f15f41ae86730cda3f5402f872d114e188433b854106da0bdc1b981f7067e329c1c0433f8ede0cfa1b9c12916110db633985750cda3f5409786770a822a5204ec12903d2027408d4125a22e04921aec57d0b961b3c097887883bb077487440c985f623b2062c35d1b5a0324062435d8bc62bcc2f388a4867b0dac69e429f89b20a7a197ccc903be135476f42ff8cfa320a163c5190a52164464541dd8566077430d427180061cb40a08271230e0b1c3848c6b01062d5c30088e4858f461c163814104e225f417d800305fe2d5c84a80830bba1dea17fcef9087e0cf2173c0030e5a19c428a42c780061cb4163881705fd0b1e7358129065e39fc0a080510e1e01b4634856116ad09c62d5906904d209c406f8f3a84e309c483442b7806e017c2d742938d361a7c149422d92be467a115c22d04560b9a0bbc2c7056e05da1a5cdd70fae365219cc05f08e1041e02f812903d21cb408343358cfa001c1bf432f8cee119218bc72d11a21db2166ca0114120d2450142c186b20d5c4be402980522b4212bc2c104ad06ee2dc81ba81af111c06b423384661232155c64b0f99007600e845a83bb000c1a54191811607740c8426d84d20aaa049c26d01250b0606f83d8857f081461a42b785820b345864177965e2f9415f82c6815f1cb421f896307b6388405785170772104420985c902ee1bcc6df84c71e2a385a0bbc3db189242bc0ea84c8815f0f6c0bb84f110da11e466583bb113a104420980af21490a7e4208dd3038e238c3f040cb90da0f1c065408d8d160232140c48d001109de1bf800706f909c62cb859b0ef509665a68c9f16c1095e2be824284a3307c2948b068087010c347424d8e260e5c66090f106521fb20bdc72d022223840bd419f821a36a20c3c3410a4d043621f805100be016c1aa811112be043437c86ed0dd61bbc38887070e2619cc33c845f033e06541288495092241047d184d10806118405681db023a096412b834108922ce41268187067509664a58a7314de29d43c58a7084af35dc1c78a8d133209dc544424d86822ce4126828084a306540a18ac309620fac88b843c833f014402f810d0e22117c33c86730dda257c1aa814d070602b41b6419d95c22d545a887b70765049e4298142821b3574028895f00be04441aa845f021a049c0a8830f056e198a093c05f0e5a2bcc33f883905d645941b6843c821b014402f845f181e04441aa872d0c9a19dc09388a50c96400c849821305d6108421e825907d60f6c18b8ef318fa0cbc19a8d3d050209c41b9401380264422028c05f0afa0144189830f0282238408883550e5a037c0ce85dd0bb21804086841f1101067633885770ae21c3c3bd88e5118623e46ed827f033a082a028c05f0afa01440aa819f04ae065408883550e5a3be412885770ae21c3c47c829f1076198a14fc19d000e208a128c5770ae21c3c2ec8a9480a3050402f85770ae21c3c396827f00a2165c54a4051828209fc2bb857d04a2411c02f819f02220d542b8870f10760144331425782820a0c12b805f0afa067c0ca814311c204440aa86b30e1e037c7b8901522b2377c15b425780be15f40cf88e1023606540a081110aee15c438782710502055412b8c6b01062d5c300875d1d620114508425782aa1acc41b857d1a7a15dc2b8870f00be016c6d48453087e18043ae8eb1008a018c49c8a0f20ca0d720cfc57d006601a402f814d1966050447083550ae21c3c396819f053e19b412b85990bba180420f429f80be15f41c58d3d02a200cc034819f0096411c0a085770e1e1cb48cc8ab315e61b5c2ce827105020ce4031829e8717017c2be811102a200cc034814d1966067c02590472142051c86581410aee15c4387872d20322a541ee85950936095c1f08970833f017c2be803300d2011c0a68cb3028205441aa85770ae21cb420a84190c02067c3af85c70c5231f43968ef90e76244c38d83e28707054401980690706346c0de438392be017c01980690096146c438845f082611ec8238c4716d62e4c5d287b316750de632e85710acd095612a8ad5004a2b9a1b9c06315f1) (ReplayFast.packedGroup 6 0x42a402f872d022600ec0a784890d022bcc8cc856908fe048c07b90fd0996023c21f845f05de386400c8637012e423402c896915562b24381820f0efe059c71c8a5e80b324944df89af137a0a54107897d00b2262a04bc52f09fe1f843f48cc70f3e025c491865b216a26aa04bc0a7012d03861b3891c814f196c6eb905f1551025e32d824e811f013c0a784890d0211fc87e805f0e5a2bcc5ab893f025a00640a781250d010206491895d12da0d2c4b3404f8092013c01d831501d242a402f872d091201540408ca102460bbc0ff81aa8103012400980e9009e122404086dd08fe04a418990a9181a023c13a8b88811f004c36e8187169d02060248313009e04a407480130912020460690cf08fe2bf48548b888103012418a804f091201540a8812900760c4c00980e92152017c3968679046a32840338123062e0bbc04088f080ab420c2f8404f80920c5407490a900be013c22f83e900aa328484182b10879015602f8049062a03a4854804f08be042c69a83e905c6100402a800913be0c5469a83e905c638e4189805f0e5a1b8c33782b1012e0eec1af843d027a273c10886750cde0c4c074805f0e5a11f41af82bf0dee029c196874311de03b2027c049062a042c69a80e92152017c0478b570b1a1db459886e3009e19dc004408f80920c540858d3501d242a402f8c130ed901560248013021603a4854805f011e1004022858c8093042c07490a900be03f422f83e90092122402f872d0d02150c23f887321fa06b434e404981fa03a4854805f07d2100422f810b0e5a05640ad81431586012402a803509d606bc5cc88750c9605d40708ceb0e26115410f82f91dc503f607e803b006a056a07ec0e92152017c39681350a86006c07e86f50dde1bcc579908304420d440058b0881fb03f43b3819502b6050c69188608037017c396801b002e083209ac16d01d2017c3968681176e12240ac815b009204d4460893f174d05b607490a900be1cb4613868119d611f42448159032a215c2658636821705b40858103007603a4854805f091211fc3408af321fa03f417781ad8ab20d7207ec4890076017c3968b5701fa258c0ae8137118105b60b680e916b505b6074810b061e311c316801300be1cb429185290e8e04a41a390a90c6d040636a81010db9042e074816d1c02042c0d641af82b2056c3408af30276445c435410b9c02042a0b6c2b1062a050a074c3fd050209b4187805f0e5a03a40f4867d0566006c00b816d035e06d442d41af84da0a0418780e90cfa07a430d8485036d03a66d4825304da03a41408315061e004c02f81af0b820ad41f8840b130630b41958b56835f36a4129828104da1214189801300be102c2c68483035d09b6140826d09060a7c387801301d2182a14fc3fd053d0ac602f81d51b4200d46b4429f890a017c1408da90b1a09b47e1893f07e210d421c813d1b4109b607484830be1094e07482810026195a074c281062a0c3c009805f0cf219dc2a183fd1f6a102c242829f177a420c2ec85df01d209b43ff8109821209fc1298ed0853f0a043bd829f07fa004c84a429f8502213c2a184851b420ff418a805f0e5a257c6508b2303550a464828b5885030a041fe84850522056c0a1835508ee01841f890fd09810a460ad800b0503120c340425d877226020cbc0b100ad064e02f8f2882c7064c0cb8163192d02a61b880a8818702f4061425b922e422a127cd77155d08a619d821e844f0c441758e0b134a09741644019994200643f582a4843f0e04176421b816213d403742198c9603de38380f6840b04a469e864b07c5080e009828304e107e65ab82590a3907be0e58777051905d62ba866d0ce619dc102863b02e9077e445884681b3174c05b844701b102ae0558405215107660f181e71281069e0f181df124d02ae055845e833716fc06f80030e5a1c2430785d90bb622cc06f870909d1037e302860100061cb4384857d00da0c0406f88e5021a0a4204bc88b012d049e70a876c81ef2bcc33f919906ca347a077d01f117209fa075c29f01dd03a65ab86e30ac1031e01a854509121cb412f822301d612ac1e74013862a004a011c5511c21004e5b480f71df2170c011805f002605440a98b570b7e0bec06380e881bb013406e40f780462c9c0468b568047008c21f805f0b7a16cc07b872d0e1e2254577402381ee10fc02f89631662008c14040f7887e017c29f814112c60464011c3f313aa10fc011910f00be2cc44b1815f0012049c20e848d07ee03dc088819a81ef258c21f804b061e03da0cdc25515c22d445ad81a709fa3382093c009087e0fec207812703f207bc27683d11e2a42948b0821e824f10fc02f82b08047275421f822700462d24276805f0af2258a011c53f20de05045a48c0f139a418c01188df1df21974046877b09da001c35f86990d7a2d5c8338bf9136a0fec27e863d1461047e2228c84822304a45ea40138b7e004a074c449016a0ccc83b82290e3226aa009cef908aa004c62680131b42017c0f4872d03b1031e203840303722c547f740138b86004c2ff805f02523be439680a5169e0cdc1c240138b7e0c5412784d10e2a05040948ef905f6017c32d80c70b860e1456983f7168a004c0c640c78b8605040aa870f08961842027c21b009e0c9a046c0c700be275477c808d044e19c412d8007014a)))) (q (q (ReplayFast.packedGroup 6 0x31207bc26101ed095e130829282f7017c0bd415784c2055a129c26106bd093e13082ea8453017c142422784c22aca110c261053105be02f816e843f098415c421584c20c1a0d0c2610341084602f8466841b017c80e420b84c21d32103c261118107fe02f888483db09843b2418d80be06320efc05f0d0d076e13082d68397098454a408380be020a039c05f00e506de13084e4836b017c29241b184c2133a0d7c261114d06b613088a4835709841f2419f84c2171a0cdc05f1ad10626130886c830f017c7b5418580be39620bbc05f1c4505b6130885282d7098441f40cf80be033a0afc05f1291051e02f89568283017c4a9402184c2008209fc05f127104f602f893a826b017c4ad412f84c214c2096c05f1289045e02f895c822b017c4b6410d80be2562082c05f12cd03ae02f894681cb017c4b240dd80be247a06dc05f1249034602f895081733a8c40a8ec6805f00bc08b8c710f523e0466f8c18809b08f4026812f1f1e156405c85411a7a1fac33981df0642188c298886d0c7616647ea859f04fa1a8410540b9a22e02e40a3914700be00cc8508151009a05347448129028e1564097810501b60f3463f88b910de09ec5ee40b9864202e488b84a1054a20e438382af00be0b2c8cc8d3d009a04bc0ca8143051e034411b8cdb038208a2068c04d097e04345ab40b9809a017c11c84bf061e04340cf805103820b142c640b5810e007a01dc05f007502be279819b0429000e4b6805900061c3c0578b571b5231ac22c40af80da10fc2278457157a2b2c05780b501da1c6402d84d1022218da05ac087016a27da057c43f010e27dc2278abd08ae2b2c0368513015e02d61818a80815f2b0405c81e307221c64156879d09a21f046de89bb030a072c24f8133084e2a641e98d35022a05f2043c31504ad007e00f80af1ce6421c0438b5a815f23d405781ed0252215c057831302b102be05a80071ce62b24556870500be25ac00f8ac51372059c8438771146602d404385cb015e29fc0428359216a35dc3ce843f0f26105c0688b4e816b007c06e80e5010a02d206ecaad159a03740c48e731592007c56284d3068235dc21f81e71b8a1684043836f016229fc551816b082d0376556812d169d03461b883d31b462a8a05ace731592007c5628acd09a62ab40f3808713722dd41a58dc51aee0f4c2d08724815f02bc7398087003e421c58040af80be25ac7398ac9155a1c1400f8ac5010a001c4dc908702ce1dc47818a331546192c2e580a8810f017c7398ac912d607942798acd0dfa134400f8ac509ea26e40b38ef9155a03945ba87710696021c6e283311aee160c29c8443191e1ef41eb401f803e136c854401f816a03443b684dd003e2b3447a80b5159202bc47988f709c2362c4dc80eb1545007e47a80b5015e2d5c00f8aad0e1a1a5c6be813d026a075426f80b501a223d422f84f107b621b4778843d08d203743b7413d80260aaa09ac0b501a2364c3b6412d86b629fa00fc8f5016a007c057c0d1015e258a05ac05f12d502be068843f09ba13c41ed8e2d015e38847788697116e11a405a41199246111c4dc403b80b200ea085c9f313d62e845da8d7681fb02c447640ed83ca37e464240ad829a02b2073c67702b5007e02f872d070e25ac56481e514fe007c4dc867d000e04a40f48aa319062b346bb84d31c022b1454b85131d2a2afa00fcac903020d646bb84d109b2421c56686970e0e1cf46be8013003e16d427b40cb825213d407340b59afa1e32047c0b70dd2328c3bc82db19f101f602f807c80b3004c0a08059087e2c1202ccb570806004c2df840711da181c6af8ef90b86112405a838517f100ee396843f0a8e004c01d918303620fcc2da805902321c1c2ba8a9480b310fc01d91830776172c1f9840903621cb42a38059191601f421a87cb201211cc6464059887e00ec8c183bb03620fcc61f85cb081a1cb42a3801300b2097c11340598a8e1cb401d843f230616d40d883f3187e01642e5801312dd01662b28b9108d6386201dd10f0076443c2dc83bb12c60fcc396843f0a8e004c04780c704be088c02c825d040e3adc26083230285023e2a383f3011d029e00b813f079d023e2dc89630e5a10fc00987fb08721bbc2f28a948077057c2a383f304d224c4047803b214a3fc421f801312c642bc21c81d10ecd00ee396843f0076040c23c8962811f10fc02cc05f011e01641f9910f0a3a0a6c2b0408f814e004c04781410d01029e20483ff0026023c02f90ef03f1025e4ab895309a62542047cef9012e1b3c0478409081a004c2e188ed0709025e0478409081a06fc2df801321f6170c22a408f9df210342048097037e016402f808f07fe16342818501039a1bac1144097812e240c04784c31df23dd204bc3ff07e6017c04b80c70355025e009815a811f017c02c83ff09da163202cc05f012e004c0bb808f00b210241f983ff0fde43bc0098963018e056a047c72d0026025c0bb8059011e0bd4367840908fa0fcc4818547098624c47ba83ff019638bc4b187ee812f1224009825880b30504593801300b2025c2448b7a812f016423f843f229a1e14001872d0a8e0a9c244863110d224ac6e383a680b3004c0bb840d0906004c0bb843f00b1023e15e8b1f05862d8a02cc013008a1b3c1538ef915860e1200cc04f03d207cc0e681db01d2) (q (ReplayFast.packedGroup 6 0x1b45ae403b8076021e2f78b5e8107107402c407ba30600b4003807a8033000c00c407b9df2030a020c0030dc6047411c863f0459009e2a88041004e15ba024c983009101b62f7801e80930ba40244069800620f202cc00305ed014600489e6808f0c241444035800606ba00ac1470282037441a815e80073be43878003002a04ba00bc64b0ccd00562ec85db0dea000c38781ad0cf5000e04380470aee000c01a91870c022d5c0c6819f0ac20c0c5a686770bb2177c2b880590406014400a8f61002e2e5c03d812b03b6318a00bcb6116661b8c5858b531fc60a4200ad18716ae2d842b081210bb2177c37a800300b2005400b806916661b8c58582511fc6071c5ac8905010641845a34069802a2d5c8c3800300b22e5c51f83e7010609fc65c8ec480a3021c187844a806b000c0288087006a014c1a18270806b072406f800300a20164141803505ce173c1c04035806a072406f800300a215dc3878059044e162c4894035800600d2023c70f0285000e0438003048e138c05780850e1e01b46d4837916ae011c1408ef90462246c2bb800b1b5206b40e5815101fa0512023c003010e00c4034804701ed000e036800281332d7c5a786ab16c1000e77c8715015e000c0ea80cf046219dc02c8b610132102c5ad86a916bd026606782310cee2d8405780590bda02645a88029076a1e9c3fe80ad070a09a41398b5f0d523bf476a8b5b07f22f420a2c211092a13740c3814480072abc565870500050756067823101fa02bc53441878dca061a056c0ad019d07263878730819f01b4387889900da1c3c2bb85711236072a00ece19003a01fa03dc07b019d071e7e6881b1e2506f605081f0837328cc516844503f906d6112800b04c905a684487d1095d024e854847b228d01ae06d811080bb1614035802500ba0ea4395872f0fee1d840498169049506c63258081212d06be0a9804e835704c427f401b8cee099a008c0110035046e094811a833f0164131416f8b5a05ba0bdc12906a505e6094833882af0164793414380b231aa097c0590c1503f6056867703d204a40278c810cfa0c3c0f481290c360acc17e8da0817721c41198009047e038a03bce7f015a00b400380bb03461ee403b40bb815a02c405d8e7f015a20f400381e9009e19f4016812909ea214424a825308320f7446940d38546072205dce7f01c62d5a056c4f5061e034c09480bb0aa621240df867d1cfe07a4036870f16ae07740568677058a31342b080f7848e3272056c129017602b2069c0bb025215f405640bb825207a405d80b10372034c33e8e7f005a1c3c24e827f2056182a06dc5ad1cd5034e33e81291df207a413b80b10372014462640c7826608aa05dcef9066902b611881be814f0b7416f81ee811b06d416780db045102065b4802c80cb13d4247406195c22d745a887ab16a5013641081c718b900b6030806500b224c4852802d043e020446f859305ee358400991991df214fc2bf81551d72029c43f804d04cd0206032806100b200b446f82f700fa24c4852821f0a7e055c12f840303ae02048658954805b00b4030805900ca429400982f7018e15147938d6101a6459475b808d02aa410c056408d80c2016403280c70a8a0bdc009808d087e050c05d408d80c2016403280c70a8a01f40168f2700262d5c046823d02aa0a5a069c06100260e62063c0130d0102ee02c85cd1fe22cfa016c06100ca016449890a5005a02ec41e8403080e42fc10e812e81770184032805900260bdc13c85cd0a8a1a02016c06500b20bdc03e802d080e0fec2078e21171100b602c82f700c20194009802d04f217342a288bb086a0f6c1fb8b88805b016417b841d00c2019420183ed017630545808c0b180a14dc01683b50f461ebc75f8bd7043a3c9a05dc06100ca016420182f71262429431b821d0103016412f81d5035501f601d8b2680df0b8408b406580c2016400982f709e603dc02c86430d72085403e406180b2004c17b85b90b920204037817b02f201940308af301760fb412781ae817705e402c82f700262d5c10381f903ee040c08e406f8102016417b80130d0201bc1ff83f3018d01be0098bb70102016417b806f01760fdc1118439215e06c487e40bb80de01642e485b9033e004c34182f71c5a03f42e58b8880df004c5db8ceb010201642e582f708060fb4203808d00de06f4032820b1711020602c85cb05ee3be4009815b0176006409482130d022edc13d8081011a120411e90fd1c31020602c82f716ae10e462483d307f60fdc31b80d30101084e02c82f7002602ec0bd817915e609ec2e485b9042604920bdc53f00b2004c5a4895f05ee097c0ea814302f602ea0ddcef9034505f60f4842280bf2f7c0be404985660ad400b8eee806b0164422883b04fd002e1aa80610afa00d44278543001603a42ba8ef900920064127805f03d209840d78529025e029c01081bb08a906be10981af222e3fa421e42618aea0f741ef81af035a2f1c136412f825e06241b44219816e1d2206dc1e301b5017e13082188007017c001411980be046204bc05f012d020602f808084bb098412e414580be0512140c05f08b109f602f8b9c83b3017c0ec41a780be069a0fcc05f03f1031e02f80c684f7017c172427984c20b1a13ac26104f109b61308812824f017c093425f80be098419f40c584c2) (ReplayFast.packedGroup 6 0x14e002803714fa0e1c0318719036224044658768804b0dec4c94021a1ea1f7c66685d31ace2ea43808cb711d232f41458cf9004a09bc18c831b00420c143c38e54808f29f40f0801f006e43d40c0800514da35dc14383410362077c45a88b102621c8a022ca7d0e0207943f2902f09fd010e06e807f17ea265201ccef914d900de887812a8043174c05b80a7011d003669e8b38800b011c0408b5f0072001400580c2800b00dc002800d16162d345a880210d4e15240b08b608043020402f8b5e801b011c01c803104d20014006814b02a6407c01080f1016606040408b5f006e2c2c0228b61008614e42198b50808b09a40238081000a00e4018814b02a6407c05980371616003401080f1030219dc017803516a100e6134804701022d7c002803702b6313406d81ff007219dc5ae804500da10141f781eb1de60c9479f4045808e00dc0ad80390cee120c1fa840121de02ec5ab403984d2011c00280db006e313401c83f50802102c5ad90ef03d6019c31b4039810200dc5af915700bd001601b808116be001401c804502b619dc057404580722d5c00280810b5641a403a8b5f04d206140bd8677015900e604085ab20d201d401b8269007205bc0c2803107de07a473f84050846154c04d817100b2146c1544039806e31340be80810b5609a42008005006e056c33b8b0b03fe101401c8045206a3b3c1858cad00122b641b1835712e500e62fb8b4f16a2062c5ad4005810216ac8348075006e09a40028053007208340f481b680a700dc040846516162d4404c8d7116c1001601b8465010216ac834807516162d7c13481850302010c03c800518e21ea466f8b508087002c0674037825200dc04082690b560adc8344037825209a40238179006e05fc0bb807300e231f41338053044a02045af8ad102aa006414b8b5100862d4a023c269012606ec049808b04d2011c5a88067812a001c77c870701d2019a05fc6810147002c00c815a808f024c04a8b5f01162d8429c8c45000e1a9c1348aff076a1ea43f986390c322d2c788919101260254622800704d230b40238f10812b00b436980be812702042d5408b84d2022c2d5826b005a15148c1815681173be4134864b0345017e02685a5003d017609d809303e901360088e731595004608a801f088e00440268ef9155e0bfc6bb404d822a017c02d801f0022317c4dd808b1df20172008c05f009a13ec0168115003e111c2688095019a18dc0088a81068e028c00c800b032a1fbc67581c28023033402f805b022a007c223808501aa316c3cd801103e62abc32d8e628023017c268809509f6033431b803101a6045400f844700b6021406a8741198e26ec0f281590022407c0898a8102da3be4644818e81a7074c0e7816b0336095c71940cd812a134408388ec812b017c02d804d1532007c3808115088e0bec1898095155e2a0433e8cb11cf62a9464180d280bf013454c805f019a035c06d80959502134427d89bb0c6e144c04a8ac081af017c26884fb0b161dbc0ad863700b20f6c6cd84cd09024662066c05f09a2013454c84fb005a04444dd86370a262b04540809502b60064051c41b019a106204ac133022a007c17d8313155e32c42148799157a1e0c6c590131549017e08a801f088e017c17d83130575017e08a81e5003e111c87a87e318b61f8466387010b16056c4dd8113032228d402e833d1a7a2a941a0816480bb28d400f8701022a111c0f284fb11fa23ec5578d7706822ce409381ab14b9013627d802d022a007c2238139061e34d40c389bb00ba2b1c0518aaf0066073404a815b0032013402f865b1aed017e01684d100be2eec066c3db00d1013669a810302262abc4dd805d158e411c0aa801f0e0204542238085006e0134268865b1c9e02846d9885514b9025627d802d0066073409c830f030e26ec02e8ac7208e045400f844700b6012c04a8085097e317c5ab825709a2397204ac4fb005a028c09c830f030e34d40aa8aaf13760a8400f827f130609145528b39063e361a019c30f208e04e4330815502ba3804025803301de0252051c30f05e5017600f811509aa017405183631501017608a801f088e1c0486d87df0f12060427d88fd11f628d401f8a5d00b217a40668d611b5a0914552834d1b4d00fe223870121b61f8c4048c5b0fbe1e2466687e902ce13540f285d3016e0864146828b01ae23a465e8e9f1e0a00fc2a8853300b906360a286c7088e281a0c3c1e902520562001c003037101be001806e8177000c05d41198006046200fc003003d01560018054809f000c027414f800609f20a4c003034d02ae00180aa824f000c0934145800628ca0a1c00319410506001831c825f000c11a412b800607da071c00301c5048e001895e8243000c60740fb800614ba07bc00310e1037e001857e80ff000c4cd406d80da2d5a01ec677002603dc2448b8d006e05240a781510246407c010803d01be01fc0048ad1075a2d4206fc677002612245c68b510052037c1da40f7890e1224009841b091204840a8825501ee3c7c33b8481090e2d6c5ae8ae116b22d445a582f101f61e8c48a87c716aa3a9c24b842c824319dc244815100122eca07bc1510026122412a8b5f16a2337c06fc7a30e3a2d4c33b848115a22d741e08b5880db000c03640cf8d02004c5af80c3880202be5ab80ad8006))) (q (q (ReplayFast.packedGroup 6 0x1c6416887f30c323cc2003ce39000d00ce2688a3c8037156c00d402b81c6042a00dc54101bd0056081814d0252020477c803315e6070480c88f9091605b436581bd0179004631282d502c2020477c81870351003e009804880170e247808148800f3be4529801509f600b40038387000a03ac502800f13121754008864b015203046db84d50015003e00a8005140a0dec33e800e802b39cc52d4007800e02d44ec400f94ba001c4ec8015016a3be452880eb0036003c4c3401b8baa262200ac015000e276418a821a802b13ec77c800713b20b3450486c7031a006c6bb801509a225f418a810700ad006e0028a02802b00140a285d51405001e1128006801f111c00a40079df203ac00f8007004a276452d918314ba003c02d8e7f1312375c1b087990f0636a416c805d030610fc85e8a57149e35cc32c80c6801f001c52d918314ba00940f1801f001e26246eb879d0e8a047c16c8a54801f001c73f8a5a800f007c00780071311003e01289d9001e0c0c006400f804a03ac223828709f600b438c84d514ba002e1558a58800700e401b800f000a00ac005801b02860154388800307fa357a001cb5721de142400183f1182d00de007800502822d5c007802b0016006c00c8039028601546d080368073002c00c8b08801f006400580e7001d00de1f4843d00d1003e00c800d08ca00e401b80bf0ce219e4009800f003200fc18681c10086333c4c14043801e00ac1c080b1021239fc0a7403f8032150c06f80551ede0664194810f00ca0e0201cc00d00321b8a01bc0bf0cf2006400686e300260c3c0748100801f0c4c0158543001600dc11d800e806f00ac2a1800b047607ec1bb86731cda34f406f805903a20dac0d2402b825e028a007c12104e9001e00f802503ce003c01b80e5000e013409481e90cfa380409a802b021900de00784fb005a009438281e7000a04a40f4834502761d9c17d810503fa0e441bd879d00221f9473b843f01ee02c427a841b082e03fc1ee825c801f00943828447006e003c17d85f30e321e743ca84d10e8a1e2409481e9068a085c02d84411cf603b43ec8085037e08041a080070022134c52c8a9f156e1a342fd400f801e009201bc447004a003c17d871909a201ac07e807705f604a4012805b0c7e11040428851036a3bca007c58b006e003c268811b068236da01bc58b030e23b409b84be80573a54006402580722aa4015803f001a191432681890c6639cc0378039004a045c0f2803701f627ac0028c87144e004400f84ff19ba32f44d58a5309ea01ca01fce7300de00e408b8037004a011402180e9009e123c0f48461135a00fa022c0fb022604a40068aa9002203844d540439ce601bc01c8025022e079401b80fb092a124426884f508c213fc3ef87d5008500fe55481e501f613fc3ef87d5007e0042021c011155200fe3ac89aa807300dc01c88cb0f1e068a01cc9ab022e00dc0128e7313d60164713806f0022374c26c81e501f6007c54d8cbd22ba019a01bce73006e001c0128e73000a01bc51381b106e2007c0d883410c961c044d58a9b123a1a44089805f228900de01682ab155100ae0158e7300d100ae5ab8e7300dd00967398aaa8043047400640158eaa0036739800d00a600dc53e802d002a001c06e81b10556426c1a080d1105629b200ac00d028e00dc53e801501ba0a1c01c4015802a0bec0068021010a00dc53e806d14da00ac38c4015801a007c0168b5f028e168c01b8b57004202140028015030213d404887350e7e1ebc3d6880107660094015c851012d00960168b5f180a0fa40c98c0a802b007c0168b5f001a051c2d1802100a600dc0028a7d01ba078426c8dd3050e1f7c3f08a6d0f12331c4018e8906820dac0af80150d1a39e40e28ce9005602e2010ca7d001a008406e8037004a051c120815f14fa13640068053006e0cf4536804701e604b417d80c4804b003401080dd00a600dc53e802d213606c41558a6d068203441978f4880430034029803714fa0dec0a383750cfa29b40af83491aee1e3c04b400d80420034029801f000a29f4016837b008a264c52388a3113e00fa010c01f14fa3be453680210baa0042010c00d1df200845368053003e29f40128a4d01622bc442883411496134c6db4025804a0084029804306822bc2021c0b7003e174c77c8a6d14fa079401b8d85041e0d3c37d856904120142012c0250043003477c8a6d14fa079400f8701006e26144ce86fb216a17cc59c80210d5a134439b8e9f1b1220343e08042804b014c01282fb0435009677c8a6d006e29f4012871880db0dd4029400d9df20032021c3d307b6010a012c4d1032e014a006c01f14da003453e802d004a175426a8011008b0aac53d402580a60094006806d205a003402980b114da007c01b80710be601143ce4073816208840f481290b9e194414e804f1c02207c515407189a20322036c99302e623bc029400d94fa007c01b8ef914da36dc38c82fb068206c402980c5013a0032033cce30fc2200c66387df0f12079438090050a0e071441a8e79011203d41d5824880bf13cc230848e80a700e4029801f000a04fc1c3803714fa017c6db87190682029417d80ca80bf13440298387000a00b418a805f12021da40d188ca80bf192c0d04053870e001401b8a7d005a018c38c84d100a609dc0d186990e79) (ReplayFast.packedGroup 5 0x94015905d0f321dac0008005002a2d340a8805b00262d7c5ae8533006a0c3c5a88079076a1e943908037001100060008007a30639fc0034001862a0002003c00d007632245a740018002162c0168033002e2d3a000c059005208dc0038569000a007402d80010072032a000c005003e174c046801b006600046b980d9001d00a60068681184e00bc5a7802917d50006000809e807700041c2403980020cd2019c001014900c6000807a805f00040d1402b80020762014c0010409008e00082c0804300040bc401f8002051200ec0010281006e000897c802f000405e40158002018a008c001143d003e000813c800728bc000c0010006003c01e8b4d0022048400d85411df200340f68025060627a2008c003001e00f40008b4d0c963be40948025001a0c0c4f48c550055003e00880030cee003c00640118006192c026801f0c6600045858b5d1df20094006808106b6021c5a78b57001e0bec78087990efa0b4c07a801101d211f4200803516b642a4088803280232c2c5a8807901f203cc017400f80023be401280030c9601341ad8b4f169a056c1818039002227a427190468007003c0898081003e00045af826916c214e400a82fb02a22b4400b800316a20ebc01487ad00461cfc35486ab1a9e02640d9831301f200940f38f011aee1e7408c875702c5005e000800f002a054417d8081003e2d740438b57002e13441fe8b5100520c4c07c87190049005e0408b5f002e353c0264015801e0034000868115e646645a68b2904b2048c6238f210cc223fc126836f1d060094181802a801f00340408b5f16c214e458586e3001e000c0208b5115a2096c24b8cd8801f00340008b6116161b8c010808116be14e400a80cf006a003c0138ad0802b003401086e3061e239a000c08116be007c00a864b009a168c000801d00062d44339866d0aea05d40d68481090e0ebc5a1859916b22d6c3d1860916a9005618a80148047209c2888d3e802b0034000800316a2314400e83af0f521f4c3d68733044a2ca412c8015095a2b4401484970d0a04945a9401d80020034040800316a22d7c29d8b0b1a9a1ea43e987a30f5e15d400e866d0ce605d40d6859916862d542578ebf09f6020a00ec11d0dc60c344734001862a00345ae801f000200ec5ab807d0d022d3424484010506004401c4001862a007c5ae8081010e2d5c5af8b51044a08f4121801d16a60184679854f01561fd4708841d0001007602590eb0fd6401c20e819d0062028400e40098012008c599403995ba2c2a01bc2090caa08bc6798b52804f2d7400480271665002e5af8ae100162d445688b610f320ecc0b4877d0f52)) (q (ReplayFast.packedGroup 2 0x1c0008005001a00545a6800301fa00940118b4f006200ea001c00900060004002801f001a00545a6801316ba021c0128113004200f409480190046002a001c001000a00545a6830f00122b440098b5f16ba14cc00f8025005641743cc87831616009c00882090caa39bc414800280130004002801f002a) (ReplayFast.packedGroup 0 0x1df2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25361 : (runProg 6 (evenMask 217) (s25361,get4 s25361 0) p25361).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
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
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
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
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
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
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  intro h18 h24 h36 h76 h82 h88 h90 h100 h102 h106 h124
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u108 := (R u124 (R u106 (R u76 Z2284 76) 106) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6177 u18 18) u24 24) u82 82) u88 88)
  have u95 := (R (R (R (R Z6178 u18 18) u24 24) u82 82) u88 88)
  have u47 := (R (R (R (R Z6179 u18 18) u24 24) u82 82) u88 88)
  have u111 := (R (R (R (R Z6180 u18 18) u24 24) u82 82) u88 88)
  have u44 := (R (R (R (R (R Z7210 u18 18) u24 24) u82 82) u88 88) u108 108)
  have good : Claims4 f s25361 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3817,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5315,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1963 102),(R (R Z7524 u24 24) u88 88),(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2891⟩,⟨⟨(R u65 Z239 65),Z4242,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1127 u82 82),(R (R (R Z5550 u36 36) u90 90) u100 100),(R Z1127 u82 82),(R Z1127 u82 82)⟩,(R u106 Z2172 106),(R u124 (R Z3121 u108 108) 124)⟩,⟨⟨(R u65 Z437 65),Z4628,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1399,(R (R Z6955 u24 24) u88 88),Z1399,Z1399⟩,(R (R Z2501 u108 108) u111 111),(R u63 Z3272 63)⟩,⟨⟨Z671,Z5084,Z671,Z671⟩,⟨(R Z1549 u90 90),(R (R Z7245 u18 18) u82 82),(R Z1549 u90 90),(R Z1549 u90 90)⟩,Z2700,Z3574⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z967,Z5352,Z967,Z967⟩,⟨Z1980,Z7572,Z1980,Z1980⟩,(R u113 Z2943 113)⟩,⟨⟨(R u102 Z283 102),(R (R (R Z4382 u36 36) u90 90) u100 100),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨Z1235,(R (R Z5668 u36 36) u100 100),Z1235,Z1235⟩,Z2229,(R u127 Z3165 127)⟩,⟨⟨(R u76 Z486 76),Z4757,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R Z1470 u31 31),(R (R Z7084 u24 24) u88 88),(R Z1470 u31 31),(R Z1470 u31 31)⟩,(R u113 Z2530 113),Z3320⟩,⟨⟨Z705,(R (R Z5117 u36 36) u100 100),Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7270 u18 18) u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2753,Z3620⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3998,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1021 u88 88),Z5412,(R Z1021 u88 88),(R Z1021 u88 88)⟩,Z2038,(R (R Z2991 u42 42) u60 60)⟩,⟨⟨(R u79 Z334 79),(R (R Z4432 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1292,(R (R Z5778 u36 36) u100 100),Z1292,Z1292⟩,Z2338,Z3213⟩,⟨⟨(R u79 Z555 79),Z4795,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1500,(R (R Z7186 u18 18) u82 82),Z1500,Z1500⟩,(R u113 Z2569 113),Z3393⟩,⟨⟨Z723,Z5193,Z723,Z723⟩,⟨(R Z1789 u36 36),(R (R Z7309 u24 24) u88 88),(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2794,Z3686⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R Z4152 u36 36) u100 100),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1071,(R Z5510 u90 90),Z1071,Z1071⟩,Z2083,(R u127 (R u124 Z3051 124) 127)⟩,⟨⟨Z390,Z4512,Z390,Z390⟩,⟨Z1355,(R (R (R (R Z6903 u18 18) u24 24) u82 82) u88 88),Z1355,Z1355⟩,(R u106 Z2381 106),(R u63 Z3232 63)⟩,⟨⟨Z618,Z4858,Z618,Z618⟩,⟨Z1516,(R (R (R (R Z7214 u18 18) u24 24) u82 82) u88 88),Z1516,Z1516⟩,(R u113 Z2634 113),Z3467⟩,⟨⟨(R u15 Z762 15),(R Z5230 u90 90),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u102 Z1905 102),(R (R Z7490 u24 24) u88 88),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u127 Z2846 127),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3829,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z917,Z5326,Z917,Z917⟩,⟨(R u102 Z1967 102),(R (R Z7539 u24 24) u88 88),(R u102 Z1967 102),(R u102 Z1967 102)⟩,Z2902⟩,⟨⟨Z258,Z4266,Z258,Z258⟩,⟨Z1142,(R Z5577 u90 90),Z1142,Z1142⟩,(R u106 Z2182 106),(R u63 Z3125 63)⟩,⟨⟨(R u65 Z447 65),Z4638,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 Z1427 124),Z6986,(R u124 Z1427 124),(R u124 Z1427 124)⟩,(R (R Z2505 u108 108) u111 111),(R u127 Z3292 127)⟩,⟨⟨Z689,(R (R Z5092 u36 36) u100 100),Z689,Z689⟩,⟨(R (R Z1627 u24 24) u31 31),(R (R Z7251 u18 18) u82 82),(R (R Z1627 u24 24) u31 31),(R (R Z1627 u24 24) u31 31)⟩,(R u49 Z2717 49),Z3589⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z979,Z5369,Z979,Z979⟩,⟨(R Z2001 u47 47),Z7697,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u113 Z2953 113)⟩,⟨⟨(R u102 Z288 102),(R Z4400 u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1260,(R (R Z5712 u36 36) u100 100),Z1260,Z1260⟩,(R (R Z2240 u108 108) u111 111),Z3194⟩,⟨⟨(R u106 (R u76 Z498 76) 106),Z4767,(R u106 (R u76 Z498 76) 106),(R u106 (R u76 Z498 76) 106)⟩,⟨Z1480,(R (R Z7088 u24 24) u88 88),Z1480,Z1480⟩,(R u113 Z2534 113),Z3328⟩,⟨⟨Z709,Z5137,Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7275 u18 18) u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2776 u38 38),Z3637⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4028,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1046,(R Z5423 u90 90),Z1046,Z1046⟩,(R (R Z2052 u36 36) u38 38),(R u124 Z3002 124)⟩,⟨⟨(R u79 Z343 79),Z4454,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1300,(R (R Z5783 u36 36) u100 100),Z1300,Z1300⟩,(R Z2343 u111 111),Z3218⟩,⟨⟨(R u76 Z594 76),(R Z4814 u90 90),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1504,(R (R Z7196 u18 18) u82 82),Z1504,Z1504⟩,(R u113 Z2575 113),Z3403⟩,⟨⟨(R u15 Z735 15),Z5197,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1812 u100 100),Z7332,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u102 Z2798 102),Z3701⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4176,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1076,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1076,Z1076⟩,(R u106 Z2110 106),(R u127 Z3062 127)⟩,⟨⟨(R Z402 u88 88),Z4550,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1369,(R (R Z6908 u18 18) u82 82),Z1369,Z1369⟩,(R u106 Z2386 106),(R u63 (R (R Z3247 u31 31) u47 47) 63)⟩,⟨⟨(R u15 Z630 15),(R (R Z4864 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1520,(R (R Z7219 u18 18) u82 82),Z1520,Z1520⟩,Z2647,Z3506⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z5237 u36 36) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u102 Z1951 102),(R (R Z7502 u24 24) u88 88),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u127 Z2852 127),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3841,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z949,(R (R (R Z5330 u36 36) u90 90) u100 100),Z949,Z949⟩,⟨(R u102 Z1971 102),(R (R Z7551 u24 24) u88 88),(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R Z2910 u88 88)⟩,⟨⟨(R Z271 u38 38),Z4310,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨Z1168,Z5607,Z1168,Z1168⟩,(R (R u106 Z2186 106) u108 108),(R u63 Z3140 63)⟩,⟨⟨Z455,Z4684,Z455,Z455⟩,⟨(R u76 Z1437 76),(R (R Z7044 u18 18) u82 82),(R u76 Z1437 76),(R u76 Z1437 76)⟩,(R u49 Z2518 49),(R u127 (R u124 Z3296 124) 127)⟩,⟨⟨Z693,(R Z5104 u90 90),Z693,Z693⟩,⟨(R (R Z1631 u24 24) u31 31),(R (R Z7257 u18 18) u82 82),(R (R Z1631 u24 24) u31 31),(R (R Z1631 u24 24) u31 31)⟩,(R u113 Z2732 113),Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z995 u24 24),(R (R Z5378 u36 36) u100 100),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2010,Z7712,Z2010,Z2010⟩,Z2961⟩,⟨⟨(R u102 Z293 102),(R Z4417 u90 90),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1280,Z5746,Z1280,Z1280⟩,Z2300,Z3200⟩,⟨⟨(R u15 Z524 15),Z4776,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1490,Z7119,Z1490,Z1490⟩,(R u113 Z2540 113),Z3357⟩,⟨⟨Z715,Z5147,Z715,Z715⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R Z7281 u18 18) u82 82),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,Z2781,Z3644⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4122,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1053,(R (R Z5444 u36 36) u100 100),Z1053,Z1053⟩,(R u102 Z2060 102),Z3018⟩,⟨⟨Z353,Z4468,Z353,Z353⟩,⟨(R Z1309 u18 18),(R (R (R (R Z6750 u18 18) u24 24) u82 82) u88 88),(R Z1309 u18 18),(R Z1309 u18 18)⟩,Z2348,Z3222⟩,⟨⟨(R u76 Z605 76),(R Z4821 u90 90),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1508,(R (R (R (R Z7205 u18 18) u24 24) u82 82) u88 88),Z1508,Z1508⟩,(R u49 Z2598 49),Z3420⟩,⟨⟨(R u79 Z744 79),Z5204,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1817,(R (R Z7403 u24 24) u88 88),Z1817,Z1817⟩,(R u63 Z2814 63),Z3726⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4198 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1096,(R Z5538 u90 90),Z1096,Z1096⟩,(R u106 Z2116 106),(R u124 Z3106 124)⟩,⟨⟨Z406,(R (R Z4576 u36 36) u100 100),Z406,Z406⟩,⟨(R Z1388 u95 95),(R (R Z6913 u18 18) u82 82),(R Z1388 u95 95),(R Z1388 u95 95)⟩,Z2390,(R u127 Z3253 127)⟩,⟨⟨(R u79 Z647 79),(R Z5059 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1535,(R (R Z7226 u18 18) u82 82),Z1535,Z1535⟩,(R u124 Z2678 124),Z3524⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z5272 u36 36) u100 100),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1955 102),(R (R Z7512 u24 24) u88 88),(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z2880,Z3773⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3848,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z961,(R Z5337 u90 90),Z961,Z961⟩,⟨(R u102 Z1975 102),(R (R Z7564 u24 24) u88 88),(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R u49 Z2921 49)⟩,⟨⟨Z276,(R Z4370 u90 90),Z276,Z276⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R Z5616 u36 36) u100 100),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,(R u44 Z2191 44),(R u127 Z3154 127)⟩,⟨⟨(R (R Z482 u12 12) u42 42),Z4710,(R (R Z482 u12 12) u42 42),(R (R Z482 u12 12) u42 42)⟩,⟨Z1455,(R (R Z7052 u18 18) u82 82),Z1455,Z1455⟩,(R u113 Z2526 113),(R u127 Z3300 127)⟩,⟨⟨Z697,(R Z5111 u90 90),Z697,Z697⟩,⟨(R (R Z1656 u88 88) u95 95),(R (R Z7263 u18 18) u82 82),(R (R Z1656 u88 88) u95 95),(R (R Z1656 u88 88) u95 95)⟩,(R u113 Z2743 113),Z3616⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3982,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1016,Z5394,Z1016,Z1016⟩,(R Z2027 u111 111),(R (R Z2986 u42 42) u60 60)⟩,⟨⟨(R u15 Z309 15),Z4422,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1286 u90 90),(R (R Z5764 u36 36) u100 100),(R Z1286 u90 90),(R Z1286 u90 90)⟩,Z2326,Z3208⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4785 u90 90),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R Z1495 u95 95),(R (R Z7180 u18 18) u82 82),(R Z1495 u95 95),(R Z1495 u95 95)⟩,(R u49 Z2546 49),Z3375⟩,⟨⟨Z719,(R (R Z5154 u36 36) u100 100),Z719,Z719⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z7291 u18 18) u82 82),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u102 Z2789 102),Z3663⟩⟩,⟨⟨⟨Z139,Z4138,Z139,Z139⟩,⟨Z1063,(R (R Z5468 u36 36) u100 100),Z1063,Z1063⟩,(R u102 Z2071 102),(R u63 Z3037 63)⟩,⟨⟨(R Z378 u24 24),Z4498,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1343,(R (R Z6795 u24 24) u88 88),Z1343,Z1343⟩,Z2364,Z3226⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z4828 u36 36) u100 100),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1512,(R (R (R (R Z7209 u18 18) u24 24) u82 82) u88 88),Z1512,Z1512⟩,(R u113 Z2623 113),Z3458⟩,⟨⟨(R (R (R u79 Z757 79) u95 95) u111 111),(R (R Z5212 u36 36) u100 100),(R (R (R u79 Z757 79) u95 95) u111 111),(R (R (R u79 Z757 79) u95 95) u111 111)⟩,⟨(R Z1896 u38 38),(R (R Z7409 u24 24) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u127 Z2834 127),Z3739⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4214 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1122,(R (R (R Z5545 u36 36) u90 90) u100 100),Z1122,Z1122⟩,(R u106 Z2168 106),(R u124 Z3115 124)⟩,⟨⟨(R u1 Z424 1),(R (R Z4580 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1393 u95 95),(R (R Z6947 u24 24) u88 88),(R Z1393 u95 95),(R Z1393 u95 95)⟩,(R u102 Z2394 102),Z3264⟩,⟨⟨(R u79 Z658 79),(R Z5074 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1542,(R (R Z7236 u18 18) u82 82),Z1542,Z1542⟩,Z2686,Z3543⟩,⟨⟨(R u79 Z793 79),Z5288,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u102 Z1959 102),(R (R Z7518 u24 24) u88 88),(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R Z2884 u24 24),Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5316,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u102 Z1964 102),(R (R Z7525 u24 24) u88 88),(R u102 Z1964 102),(R u102 Z1964 102)⟩,Z2896⟩,⟨⟨Z244,Z4250,Z244,Z244⟩,⟨(R (R Z1128 u82 82) u88 88),(R Z5562 u90 90),(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,(R u106 Z2179 106),(R u124 (R Z3122 u108 108) 124)⟩,⟨⟨(R u65 Z440 65),Z4632,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1405,(R (R Z6957 u24 24) u88 88),Z1405,Z1405⟩,(R (R Z2502 u108 108) u111 111),(R u63 Z3273 63)⟩,⟨⟨Z679,Z5087,Z679,Z679⟩,⟨(R Z1551 u90 90),(R (R Z7246 u18 18) u82 82),(R Z1551 u90 90),(R Z1551 u90 90)⟩,(R u49 Z2706 49),Z3575⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨Z969,(R (R Z5353 u36 36) u100 100),Z969,Z969⟩,⟨Z1981,Z7577,Z1981,Z1981⟩,(R u113 Z2946 113)⟩,⟨⟨Z285,(R (R (R Z4383 u36 36) u90 90) u100 100),Z285,Z285⟩,⟨Z1236,(R (R Z5669 u36 36) u100 100),Z1236,Z1236⟩,Z2235,(R u127 Z3166 127)⟩,⟨⟨(R u106 (R u76 Z489 76) 106),(R (R Z4758 u36 36) u100 100),(R u106 (R u76 Z489 76) 106),(R u106 (R u76 Z489 76) 106)⟩,⟨(R Z1471 u31 31),(R (R Z7085 u24 24) u88 88),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R u113 Z2531 113),Z3324⟩,⟨⟨Z706,Z5126,Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z7271 u18 18) u82 82),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2764,Z3632⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4002,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5414,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,Z2039,(R u124 Z2992 124)⟩,⟨⟨(R u79 Z335 79),Z4448,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1294,(R (R Z5779 u36 36) u100 100),Z1294,Z1294⟩,Z2339,Z3214⟩,⟨⟨(R u79 Z556 79),Z4796,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1501,(R (R (R (R Z7188 u18 18) u24 24) u82 82) u88 88),Z1501,Z1501⟩,(R u113 Z2570 113),Z3395⟩,⟨⟨(R u15 Z726 15),(R Z5194 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1808,(R (R Z7311 u24 24) u88 88),Z1808,Z1808⟩,(R u102 Z2795 102),Z3690⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4160,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1072,(R (R (R Z5511 u36 36) u90 90) u100 100),Z1072,Z1072⟩,(R Z2105 u42 42),(R u127 Z3056 127)⟩,⟨⟨Z392,(R (R Z4516 u36 36) u100 100),Z392,Z392⟩,⟨Z1357,(R (R Z6904 u18 18) u82 82),Z1357,Z1357⟩,(R u102 Z2382 102),(R u63 Z3234 63)⟩,⟨⟨(R u15 Z620 15),(R (R Z4860 u36 36) u100 100),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1517,(R (R Z7215 u18 18) u82 82),Z1517,Z1517⟩,(R u113 Z2635 113),Z3498⟩,⟨⟨(R u15 Z766 15),(R Z5231 u90 90),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u102 Z1906 102),(R (R Z7494 u24 24) u88 88),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u127 Z2847 127),Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R Z5327 u90 90),Z922,Z922⟩,⟨(R u102 Z1968 102),(R (R Z7542 u24 24) u88 88),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R Z2907 u88 88)⟩,⟨⟨Z261,Z4270,Z261,Z261⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z5581 u90 90),(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,(R (R u106 Z2183 106) u108 108),(R u63 Z3127 63)⟩,⟨⟨(R u65 Z449 65),Z4648,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1428 76),(R (R (R (R Z7039 u18 18) u24 24) u82 82) u88 88),(R u76 Z1428 76),(R u76 Z1428 76)⟩,(R u49 Z2510 49),(R u127 Z3293 127)⟩,⟨⟨Z690,Z5098,Z690,Z690⟩,⟨(R (R Z1628 u24 24) u31 31),(R (R Z7254 u18 18) u82 82),(R (R Z1628 u24 24) u31 31),(R (R Z1628 u24 24) u31 31)⟩,(R u49 Z2719 49),Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z980,Z5372,Z980,Z980⟩,⟨(R Z2002 u47 47),Z7699,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u113 Z2955 113)⟩,⟨⟨(R u102 Z289 102),(R Z4406 u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1273,(R (R Z5713 u36 36) u100 100),Z1273,Z1273⟩,(R Z2241 u111 111),Z3195⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4768,(R u106 (R u76 Z500 76) 106),(R u106 (R u76 Z500 76) 106)⟩,⟨Z1481,(R (R Z7089 u24 24) u88 88),Z1481,Z1481⟩,(R u113 Z2536 113),Z3351⟩,⟨⟨Z710,(R (R Z5138 u36 36) u100 100),Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7276 u18 18) u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R Z2777 u38 38),Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4034,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1048,(R Z5426 u90 90),Z1048,Z1048⟩,(R (R Z2053 u36 36) u38 38),(R u124 (R u106 Z3003 106) 124)⟩,⟨⟨(R u79 Z344 79),Z4456,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1301,(R (R Z5785 u36 36) u100 100),Z1301,Z1301⟩,(R Z2344 u111 111),Z3219⟩,⟨⟨(R u76 Z599 76),(R Z4815 u90 90),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1505,(R (R (R (R Z7202 u18 18) u24 24) u82 82) u88 88),Z1505,Z1505⟩,(R Z2593 u82 82),Z3412⟩,⟨⟨(R (R (R u15 Z741 15) u31 31) u47 47),(R (R Z5198 u36 36) u100 100),(R (R (R u15 Z741 15) u31 31) u47 47),(R (R (R u15 Z741 15) u31 31) u47 47)⟩,⟨(R Z1813 u100 100),(R (R Z7399 u24 24) u88 88),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u102 Z2799 102),Z3703⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4186,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1084,(R Z5531 u90 90),Z1084,Z1084⟩,(R u106 Z2112 106),(R u127 Z3063 127)⟩,⟨⟨(R Z403 u88 88),(R (R Z4560 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1375,(R (R Z6909 u18 18) u82 82),Z1375,Z1375⟩,(R u106 Z2387 106),(R u127 Z3248 127)⟩,⟨⟨(R u15 Z634 15),(R (R Z4865 u36 36) u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1528,(R (R Z7220 u18 18) u82 82),Z1528,Z1528⟩,Z2654,Z3510⟩,⟨⟨(R u79 Z786 79),(R (R Z5258 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1952 102),(R (R Z7505 u24 24) u88 88),(R u102 Z1952 102),(R u102 Z1952 102)⟩,Z2855,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3842,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z950,(R Z5332 u90 90),Z950,Z950⟩,⟨(R u102 Z1972 102),(R (R Z7555 u24 24) u88 88),(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R Z2911 u88 88)⟩,⟨⟨(R Z272 u38 38),(R (R Z4330 u36 36) u100 100),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1171,(R (R Z5609 u36 36) u100 100),Z1171,Z1171⟩,(R u106 Z2187 106),(R u127 Z3151 127)⟩,⟨⟨Z459,Z4692,Z459,Z459⟩,⟨(R u124 (R u76 Z1439 76) 124),(R (R Z7045 u18 18) u82 82),(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,(R u49 Z2520 49),(R u127 (R u124 Z3297 124) 127)⟩,⟨⟨Z694,(R (R (R Z5105 u36 36) u90 90) u100 100),Z694,Z694⟩,⟨Z1645,(R (R Z7258 u18 18) u82 82),Z1645,Z1645⟩,(R u113 Z2733 113),Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1004,(R (R Z5379 u36 36) u100 100),Z1004,Z1004⟩,⟨Z2016,Z7721,Z2016,Z2016⟩,Z2965⟩,⟨⟨Z294,(R Z4418 u90 90),Z294,Z294⟩,⟨(R Z1282 u90 90),Z5751,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2312,Z3201⟩,⟨⟨(R u15 Z531 15),Z4780,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1492,(R (R (R (R Z7174 u18 18) u24 24) u82 82) u88 88),Z1492,Z1492⟩,(R u49 Z2542 49),Z3359⟩,⟨⟨Z716,(R (R Z5149 u36 36) u100 100),Z716,Z716⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z7282 u18 18) u82 82),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u102 Z2782 102),Z3647⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4126,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1057,(R (R Z5454 u36 36) u100 100),Z1057,Z1057⟩,Z2064,(R u63 Z3030 63)⟩,⟨⟨Z366,Z4470,Z366,Z366⟩,⟨(R Z1310 u18 18),(R (R Z6753 u18 18) u82 82),(R Z1310 u18 18),(R Z1310 u18 18)⟩,Z2351,Z3223⟩,⟨⟨(R u76 Z608 76),(R Z4822 u90 90),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1509,(R (R (R (R Z7206 u18 18) u24 24) u82 82) u88 88),Z1509,Z1509⟩,(R u49 Z2610 49),Z3451⟩,⟨⟨(R u79 Z747 79),Z5205,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R (R Z7404 u24 24) u88 88),Z1871,Z1871⟩,(R u63 Z2815 63),Z3729⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4202,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1110,(R Z5539 u90 90),Z1110,Z1110⟩,(R u106 Z2119 106),(R u124 Z3108 124)⟩,⟨⟨(R u1 Z411 1),(R (R Z4577 u36 36) u100 100),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R Z1389 u95 95),(R (R Z6915 u18 18) u82 82),(R Z1389 u95 95),(R Z1389 u95 95)⟩,(R u106 (R u102 Z2391 102) 106),(R u127 Z3254 127)⟩,⟨⟨(R u79 Z648 79),Z5062,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1536,(R (R Z7227 u18 18) u82 82),Z1536,Z1536⟩,Z2680,Z3525⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z5273 u36 36) u100 100),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1956 102),(R (R Z7513 u24 24) u88 88),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R Z2881 u24 24),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z964,(R Z5339 u90 90),Z964,Z964⟩,⟨(R u102 Z1976 102),Z7567,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R u49 Z2932 49)⟩,⟨⟨(R u102 Z277 102),(R Z4374 u90 90),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R Z5653 u36 36) u100 100),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,(R u44 Z2192 44),(R u127 Z3162 127)⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4712,(R (R Z483 u12 12) u42 42),(R (R Z483 u12 12) u42 42)⟩,⟨Z1456,(R (R Z7054 u24 24) u88 88),Z1456,Z1456⟩,(R u113 Z2527 113),Z3317⟩,⟨⟨Z702,(R Z5112 u90 90),Z702,Z702⟩,⟨(R (R Z1657 u88 88) u95 95),(R (R Z7264 u18 18) u82 82),(R (R Z1657 u88 88) u95 95),(R (R Z1657 u88 88) u95 95)⟩,(R u113 Z2744 113),Z3617⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3986,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1017 u82 82) u88 88),Z5404,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,(R Z2028 u111 111),(R (R Z2988 u42 42) u60 60)⟩,⟨⟨(R u15 Z320 15),Z4424,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1287,(R (R Z5765 u36 36) u100 100),Z1287,Z1287⟩,Z2327,Z3210⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4788,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z1496 u95 95),(R (R Z7181 u18 18) u82 82),(R Z1496 u95 95),(R Z1496 u95 95)⟩,(R u49 Z2547 49),Z3376⟩,⟨⟨Z720,(R (R Z5156 u36 36) u100 100),Z720,Z720⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z7292 u18 18) u82 82),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,Z2790,Z3665⟩⟩,⟨⟨⟨Z141,Z4140,Z141,Z141⟩,⟨Z1064,(R (R Z5469 u36 36) u100 100),Z1064,Z1064⟩,(R u102 Z2072 102),(R u127 (R u124 Z3045 124) 127)⟩,⟨⟨(R Z379 u24 24),Z4500,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1349,(R (R Z6802 u24 24) u88 88),Z1349,Z1349⟩,(R u106 Z2375 106),Z3227⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4839 u36 36) u100 100),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1513,(R (R (R (R Z7211 u18 18) u24 24) u82 82) u88 88),Z1513,Z1513⟩,(R u113 Z2624 113),Z3460⟩,⟨⟨Z758,(R Z5223 u90 90),Z758,Z758⟩,⟨(R u102 Z1899 102),Z7412,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u127 Z2837 127),Z3741⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4234,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R (R Z5546 u36 36) u90 90) u100 100),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,(R u106 Z2169 106),(R u124 (R Z3118 u108 108) 124)⟩,⟨⟨(R u1 Z426 1),(R (R Z4585 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1394,(R (R Z6948 u24 24) u88 88),Z1394,Z1394⟩,Z2454,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z659 79),Z5077,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1546,(R (R Z7237 u18 18) u82 82),Z1546,Z1546⟩,(R u124 Z2688 124),Z3553⟩,⟨⟨(R u79 Z794 79),Z5289,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u102 Z1960 102),(R (R Z7519 u24 24) u88 88),(R u102 Z1960 102),(R u102 Z1960 102)⟩,(R Z2885 u24 24),Z3810⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5317 u36 36) u100 100),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u102 Z1965 102),(R (R Z7527 u24 24) u88 88),(R u102 Z1965 102),(R u102 Z1965 102)⟩,Z2897⟩,⟨⟨Z247,(R Z4258 u90 90),Z247,Z247⟩,⟨Z1129,(R Z5563 u90 90),Z1129,Z1129⟩,(R u106 Z2180 106),(R u124 (R Z3123 u108 108) 124)⟩,⟨⟨(R u65 Z441 65),Z4634,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R Z1418 u12 12) u60 60),Z6959,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,(R (R Z2503 u108 108) u111 111),(R u63 Z3274 63)⟩,⟨⟨Z680,(R Z5088 u90 90),Z680,Z680⟩,⟨(R Z1552 u90 90),(R (R Z7247 u18 18) u82 82),(R Z1552 u90 90),(R Z1552 u90 90)⟩,(R u49 Z2707 49),Z3578⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z970,Z5362,Z970,Z970⟩,⟨Z1990,Z7688,Z1990,Z1990⟩,(R u113 Z2947 113)⟩,⟨⟨(R u102 Z286 102),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1254,(R (R Z5671 u36 36) u100 100),Z1254,Z1254⟩,(R (R Z2236 u108 108) u111 111),Z3175⟩,⟨⟨(R u106 Z492 106),Z4764,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1478,(R (R Z7086 u24 24) u88 88),Z1478,Z1478⟩,(R u113 Z2532 113),Z3325⟩,⟨⟨Z707,Z5127,Z707,Z707⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7272 u18 18) u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2768,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4012 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1023,(R Z5420 u90 90),Z1023,Z1023⟩,Z2040,(R u124 (R u106 Z2994 106) 124)⟩,⟨⟨(R u79 Z340 79),Z4450,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1295,(R (R Z5780 u36 36) u100 100),Z1295,Z1295⟩,Z2341,Z3216⟩,⟨⟨(R u79 Z557 79),(R Z4799 u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1502,(R (R Z7191 u18 18) u82 82),Z1502,Z1502⟩,(R u113 Z2572 113),Z3397⟩,⟨⟨(R u15 Z728 15),Z5195,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1809,(R (R Z7314 u24 24) u88 88),Z1809,Z1809⟩,(R u102 Z2796 102),Z3691⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4168,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1074,(R Z5520 u90 90),Z1074,Z1074⟩,(R Z2107 u42 42),(R u127 Z3057 127)⟩,⟨⟨Z397,Z4534,Z397,Z397⟩,⟨(R Z1364 u31 31),(R (R Z6906 u18 18) u82 82),(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u102 Z2383 102),(R u63 Z3237 63)⟩,⟨⟨(R u15 Z621 15),(R (R Z4862 u36 36) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1518,(R (R Z7216 u18 18) u82 82),Z1518,Z1518⟩,(R u113 Z2636 113),Z3500⟩,⟨⟨(R u15 Z767 15),(R Z5232 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,(R (R Z7500 u24 24) u88 88),Z1911,Z1911⟩,(R u127 Z2849 127),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R Z5328 u90 90),Z941,Z941⟩,⟨(R u102 Z1969 102),(R (R Z7548 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,(R Z2908 u88 88)⟩,⟨⟨(R Z269 u38 38),(R (R Z4274 u36 36) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1154 u24 24) u31 31),(R Z5583 u90 90),(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,(R (R u106 Z2184 106) u108 108),(R u63 Z3128 63)⟩,⟨⟨(R u65 Z450 65),Z4676,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u124 Z1429 124),(R (R Z7040 u18 18) u82 82),(R u124 Z1429 124),(R u124 Z1429 124)⟩,(R u49 Z2511 49),(R u127 Z3294 127)⟩,⟨⟨Z691,(R Z5102 u90 90),Z691,Z691⟩,⟨(R Z1629 u31 31),(R (R Z7255 u18 18) u82 82),(R Z1629 u31 31),(R Z1629 u31 31)⟩,(R u113 Z2727 113),Z3593⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z990,(R (R Z5374 u36 36) u100 100),Z990,Z990⟩,⟨Z2004,Z7704,Z2004,Z2004⟩,(R u113 Z2956 113)⟩,⟨⟨(R u102 Z291 102),(R Z4408 u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1274,(R (R Z5714 u36 36) u100 100),Z1274,Z1274⟩,(R (R u44 (R (R (R Z2266 u12 12) u36 36) u42 42) 44) u60 60),Z3197⟩,⟨⟨(R u106 Z503 106),(R Z4770 u90 90),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1482,(R (R Z7091 u24 24) u88 88),Z1482,Z1482⟩,(R u113 Z2537 113),Z3352⟩,⟨⟨Z711,Z5143,Z711,Z711⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z7277 u18 18) u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R Z2778 u38 38),Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4036,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1051,(R Z5430 u90 90),Z1051,Z1051⟩,(R u102 Z2058 102),(R u124 (R u106 Z3005 106) 124)⟩,⟨⟨(R u79 Z346 79),Z4458,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1304,(R (R Z5787 u36 36) u100 100),Z1304,Z1304⟩,(R Z2345 u111 111),Z3220⟩,⟨⟨(R u76 Z602 76),(R (R (R Z4816 u36 36) u90 90) u100 100),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1506,(R (R (R (R Z7203 u18 18) u24 24) u82 82) u88 88),Z1506,Z1506⟩,Z2594,Z3417⟩,⟨⟨(R u79 Z742 79),Z5200,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1814 u100 100),(R (R Z7400 u24 24) u88 88),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2801,Z3706⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4188,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1085,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1085,Z1085⟩,(R u106 Z2113 106),(R u124 Z3099 124)⟩,⟨⟨(R Z404 u88 88),(R (R Z4568 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1376,(R (R Z6910 u18 18) u82 82),Z1376,Z1376⟩,(R u102 Z2388 102),(R u127 Z3249 127)⟩,⟨⟨(R u79 Z645 79),(R (R Z4867 u36 36) u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1529,(R (R Z7221 u18 18) u82 82),Z1529,Z1529⟩,(R (R Z2668 u36 36) u60 60),Z3517⟩,⟨⟨(R u79 Z787 79),Z5267,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1953 102),(R (R Z7510 u24 24) u88 88),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2859,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3845,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z951,(R Z5335 u90 90),Z951,Z951⟩,⟨(R u102 Z1973 102),(R (R Z7561 u24 24) u88 88),(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z2912⟩,⟨⟨(R Z273 u38 38),(R (R Z4332 u36 36) u100 100),(R Z273 u38 38),(R Z273 u38 38)⟩,⟨Z1174,(R (R Z5613 u36 36) u100 100),Z1174,Z1174⟩,(R (R u106 Z2188 106) u108 108),(R u127 Z3152 127)⟩,⟨⟨Z476,Z4696,Z476,Z476⟩,⟨(R u124 (R u76 Z1440 76) 124),(R (R Z7046 u18 18) u82 82),(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,(R u49 Z2524 49),(R u127 Z3298 127)⟩,⟨⟨Z695,(R Z5107 u90 90),Z695,Z695⟩,⟨(R (R Z1653 u88 88) u95 95),(R (R Z7259 u18 18) u82 82),(R (R Z1653 u88 88) u95 95),(R (R Z1653 u88 88) u95 95)⟩,(R u113 Z2738 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1005,(R (R Z5381 u36 36) u100 100),Z1005,Z1005⟩,(R Z2024 u111 111),Z2972⟩,⟨⟨Z300,(R Z4419 u90 90),Z300,Z300⟩,⟨(R Z1283 u90 90),(R (R Z5762 u36 36) u100 100),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R Z2318 u47 47),Z3202⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4781,(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1493,(R (R Z7177 u18 18) u82 82),Z1493,Z1493⟩,(R u49 Z2543 49),Z3372⟩,⟨⟨Z717,(R (R Z5152 u36 36) u100 100),Z717,Z717⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z7289 u18 18) u82 82),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,(R u102 Z2787 102),Z3649⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4134 u90 90),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1058,(R (R Z5465 u36 36) u100 100),Z1058,Z1058⟩,Z2066,(R u63 Z3031 63)⟩,⟨⟨(R Z376 u24 24),(R (R Z4474 u36 36) u100 100),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1311,(R (R Z6754 u18 18) u82 82),Z1311,Z1311⟩,Z2352,Z3224⟩,⟨⟨(R u76 Z612 76),(R Z4823 u90 90),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1510,(R (R (R (R Z7207 u18 18) u24 24) u82 82) u88 88),Z1510,Z1510⟩,(R u113 Z2621 113),Z3452⟩,⟨⟨(R u79 Z748 79),Z5207,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1893 u38 38),(R (R Z7405 u24 24) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u63 Z2824 63),Z3733⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4206,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1111,(R Z5541 u90 90),Z1111,Z1111⟩,Z2135,(R u124 Z3110 124)⟩,⟨⟨(R u1 Z414 1),(R (R Z4578 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1390 u95 95),(R (R Z6916 u18 18) u82 82),(R Z1390 u95 95),(R Z1390 u95 95)⟩,(R u106 (R u102 Z2392 102) 106),(R u127 Z3257 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5063 u36 36) u100 100),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1540,(R (R Z7228 u18 18) u82 82),Z1540,Z1540⟩,(R u124 Z2682 124),Z3536⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z5274 u36 36) u100 100),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u102 Z1957 102),(R (R Z7514 u24 24) u88 88),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2882 u24 24),Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3861,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z965,Z5341,Z965,Z965⟩,⟨Z1977,Z7568,Z1977,Z1977⟩,Z2935⟩,⟨⟨Z281,(R Z4378 u90 90),Z281,Z281⟩,⟨(R (R Z1180 u88 88) u95 95),Z5662,(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,(R u44 Z2193 44),(R u127 Z3163 127)⟩,⟨⟨(R Z484 u42 42),Z4720,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1464,(R (R Z7068 u24 24) u88 88),Z1464,Z1464⟩,(R u113 Z2528 113),Z3318⟩,⟨⟨Z703,(R Z5114 u90 90),Z703,Z703⟩,⟨Z1659,(R (R Z7266 u18 18) u82 82),Z1659,Z1659⟩,(R u113 Z2745 113),Z3618⟩⟩,⟨⟨⟨Z88,(R Z3994 u90 90),Z88,Z88⟩,⟨(R (R Z1018 u82 82) u88 88),Z5408,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,(R Z2029 u111 111),(R (R Z2989 u42 42) u60 60)⟩,⟨⟨(R u79 Z328 79),Z4426,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1289,(R (R Z5767 u36 36) u100 100),Z1289,Z1289⟩,Z2328,Z3211⟩,⟨⟨(R u79 Z550 79),(R (R Z4789 u36 36) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1497 u95 95),(R (R Z7182 u18 18) u82 82),(R Z1497 u95 95),(R Z1497 u95 95)⟩,(R u49 Z2549 49),Z3378⟩,⟨⟨Z721,Z5187,Z721,Z721⟩,⟨Z1783,Z7296,Z1783,Z1783⟩,(R u102 Z2791 102),Z3668⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z4142,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1069,(R (R Z5472 u36 36) u100 100),Z1069,Z1069⟩,Z2076,(R u127 (R u124 Z3049 124) 127)⟩,⟨⟨Z380,Z4502,Z380,Z380⟩,⟨Z1350,(R (R Z6887 u24 24) u88 88),Z1350,Z1350⟩,(R u106 (R u102 Z2379 102) 106),Z3228⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z4849 u36 36) u100 100),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1514,(R (R (R (R Z7212 u18 18) u24 24) u82 82) u88 88),Z1514,Z1514⟩,(R u113 Z2632 113),Z3462⟩,⟨⟨(R u15 Z760 15),(R Z5224 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u102 Z1900 102),Z7423,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u127 Z2840 127),Z3756⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4238,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R (R Z5547 u36 36) u90 90) u100 100),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,(R u106 Z2170 106),(R u124 Z3119 124)⟩,⟨⟨Z429,(R (R Z4587 u36 36) u100 100),Z429,Z429⟩,⟨Z1395,(R (R Z6949 u24 24) u88 88),Z1395,Z1395⟩,(R u44 Z2465 44),(R u63 Z3267 63)⟩,⟨⟨(R u79 Z660 79),(R (R Z5078 u36 36) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1547 u90 90),(R (R Z7239 u18 18) u82 82),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u124 Z2691 124),Z3566⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5307,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1961 102),(R (R Z7521 u24 24) u88 88),(R u102 Z1961 102),(R u102 Z1961 102)⟩,Z2886,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3827,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5323,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1966 102),(R (R Z7537 u24 24) u88 88),(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2899⟩,⟨⟨Z249,Z4262,Z249,Z249⟩,⟨Z1141,(R Z5565 u90 90),Z1141,Z1141⟩,(R u106 Z2181 106),Z3124⟩,⟨⟨(R u65 Z446 65),Z4636,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u76 Z1426 76),Z6983,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R Z2504 u111 111),(R u127 (R u124 Z3291 124) 127)⟩,⟨⟨Z688,Z5091,Z688,Z688⟩,⟨Z1606,(R (R Z7248 u18 18) u82 82),Z1606,Z1606⟩,(R u49 Z2712 49),Z3581⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R (R Z5363 u36 36) u100 100),Z978,Z978⟩,⟨(R Z1999 u47 47),Z7691,(R Z1999 u47 47),(R Z1999 u47 47)⟩,(R u113 Z2952 113)⟩,⟨⟨Z287,(R Z4392 u90 90),Z287,Z287⟩,⟨Z1259,(R (R Z5709 u36 36) u100 100),Z1259,Z1259⟩,(R (R Z2238 u108 108) u111 111),Z3177⟩,⟨⟨(R u76 Z496 76),Z4765,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1479,(R (R Z7087 u24 24) u88 88),Z1479,Z1479⟩,(R u113 Z2533 113),Z3326⟩,⟨⟨Z708,(R (R Z5128 u36 36) u100 100),Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7274 u18 18) u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R Z2774 u38 38),Z3635⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4018,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,(R (R (R Z5421 u36 36) u90 90) u100 100),Z1025,Z1025⟩,Z2050,(R u106 Z2997 106)⟩,⟨⟨(R u79 Z341 79),Z4452,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1298,(R (R Z5782 u36 36) u100 100),Z1298,Z1298⟩,(R Z2342 u111 111),Z3217⟩,⟨⟨(R u76 Z593 76),(R (R Z4803 u36 36) u100 100),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1503,(R (R Z7193 u18 18) u82 82),Z1503,Z1503⟩,(R u113 Z2573 113),Z3399⟩,⟨⟨(R u15 Z732 15),Z5196,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1810,(R (R Z7316 u24 24) u88 88),Z1810,Z1810⟩,Z2797,Z3697⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4172,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1075,(R Z5521 u90 90),Z1075,Z1075⟩,(R Z2108 u42 42),(R u127 Z3061 127)⟩,⟨⟨(R Z400 u88 88),Z4542,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R Z1366 u31 31),(R (R Z6907 u18 18) u82 82),(R Z1366 u31 31),(R Z1366 u31 31)⟩,(R u106 (R u102 Z2385 102) 106),(R u63 Z3238 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z4863 u36 36) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1519,(R (R Z7218 u18 18) u82 82),Z1519,Z1519⟩,Z2645,Z3501⟩,⟨⟨(R u15 Z768 15),(R Z5234 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1923,(R (R Z7501 u24 24) u88 88),Z1923,Z1923⟩,(R u127 Z2850 127),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z948,(R Z5329 u90 90),Z948,Z948⟩,⟨(R u102 Z1970 102),(R (R Z7550 u24 24) u88 88),(R u102 Z1970 102),(R u102 Z1970 102)⟩,(R Z2909 u88 88)⟩,⟨⟨(R Z270 u38 38),(R (R Z4276 u36 36) u100 100),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1167,(R Z5585 u90 90),Z1167,Z1167⟩,(R (R u106 Z2185 106) u108 108),(R u63 Z3137 63)⟩,⟨⟨(R u65 Z452 65),Z4680,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 (R u76 Z1430 76) 124),(R (R Z7042 u18 18) u82 82),(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,(R u49 Z2514 49),(R u127 (R u124 Z3295 124) 127)⟩,⟨⟨Z692,(R Z5103 u90 90),Z692,Z692⟩,⟨(R (R Z1630 u24 24) u31 31),(R (R Z7256 u18 18) u82 82),(R (R Z1630 u24 24) u31 31),(R (R Z1630 u24 24) u31 31)⟩,(R u113 Z2731 113),Z3595⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R (R Z5376 u36 36) u100 100),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2009,Z7706,Z2009,Z2009⟩,(R u113 Z2958 113)⟩,⟨⟨(R u102 Z292 102),(R Z4410 u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1277,(R (R Z5716 u36 36) u100 100),Z1277,Z1277⟩,(R (R u44 (R (R (R Z2268 u12 12) u36 36) u42 42) 44) u60 60),Z3198⟩,⟨⟨Z512,(R (R Z4774 u36 36) u100 100),Z512,Z512⟩,⟨Z1483,(R (R Z7094 u24 24) u88 88),Z1483,Z1483⟩,(R u113 Z2538 113),Z3353⟩,⟨⟨Z714,Z5144,Z714,Z714⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R Z7279 u18 18) u82 82),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,(R Z2779 u38 38),Z3642⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4038,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1052,(R (R Z5433 u36 36) u100 100),Z1052,Z1052⟩,(R u102 Z2059 102),(R u106 Z3008 106)⟩,⟨⟨Z349,Z4466,Z349,Z349⟩,⟨Z1307,(R (R Z6714 u18 18) u82 82),Z1307,Z1307⟩,(R Z2347 u111 111),Z3221⟩,⟨⟨(R u76 Z603 76),(R Z4818 u90 90),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1507,(R (R (R (R Z7204 u18 18) u24 24) u82 82) u88 88),Z1507,Z1507⟩,(R u49 Z2597 49),Z3418⟩,⟨⟨(R u79 Z743 79),Z5203,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1815 u100 100),(R (R Z7402 u24 24) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2806,Z3725⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4190,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1086,(R Z5537 u90 90),Z1086,Z1086⟩,(R u106 Z2115 106),(R u124 Z3101 124)⟩,⟨⟨(R Z405 u88 88),(R (R Z4572 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1381,(R (R Z6911 u18 18) u82 82),Z1381,Z1381⟩,(R u102 Z2389 102),(R u127 Z3250 127)⟩,⟨⟨(R u79 Z646 79),Z5057,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1534,(R (R Z7223 u18 18) u82 82),Z1534,Z1534⟩,(R (R Z2671 u36 36) u60 60),Z3521⟩,⟨⟨(R u79 Z788 79),(R (R Z5269 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u102 Z1954 102),(R (R Z7511 u24 24) u88 88),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2871,Z3771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3847,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,(R Z5336 u90 90),Z960,Z960⟩,⟨(R u102 Z1974 102),(R (R Z7562 u24 24) u88 88),(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R u49 Z2920 49)⟩,⟨⟨Z275,Z4356,Z275,Z275⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R Z5614 u36 36) u100 100),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,Z2189,(R u127 Z3153 127)⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4708,(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z1447,(R (R Z7047 u18 18) u82 82),Z1447,Z1447⟩,(R u113 Z2525 113),(R u127 Z3299 127)⟩,⟨⟨Z696,(R Z5110 u90 90),Z696,Z696⟩,⟨(R (R Z1654 u88 88) u95 95),(R (R Z7261 u18 18) u82 82),(R (R Z1654 u88 88) u95 95),(R (R Z1654 u88 88) u95 95)⟩,(R u113 Z2739 113),Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1006,Z5393,Z1006,Z1006⟩,(R Z2025 u111 111),Z2983⟩,⟨⟨(R u15 Z308 15),(R Z4420 u90 90),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1285 u90 90),(R (R Z5763 u36 36) u100 100),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R Z2319 u47 47),Z3203⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4784,(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R Z1494 u95 95),(R (R Z7179 u18 18) u82 82),(R Z1494 u95 95),(R Z1494 u95 95)⟩,(R u49 Z2544 49),Z3373⟩,⟨⟨Z718,(R (R Z5153 u36 36) u100 100),Z718,Z718⟩,⟨(R (R Z1737 u38 38) u42 42),(R (R Z7290 u18 18) u82 82),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,Z2788,Z3661⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4136 u90 90),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1059,(R (R Z5467 u36 36) u100 100),Z1059,Z1059⟩,(R u102 Z2070 102),(R u63 Z3036 63)⟩,⟨⟨(R Z377 u24 24),Z4492,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1341,(R (R Z6757 u18 18) u82 82),Z1341,Z1341⟩,Z2358,Z3225⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R Z4825 u90 90),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1511,(R (R (R (R Z7208 u18 18) u24 24) u82 82) u88 88),Z1511,Z1511⟩,(R u113 Z2622 113),Z3456⟩,⟨⟨(R u79 Z751 79),(R Z5208 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1894 u38 38),(R (R Z7407 u24 24) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u63 Z2826 63),Z3735⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4210,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1112,(R (R (R Z5543 u36 36) u90 90) u100 100),Z1112,Z1112⟩,(R u106 Z2167 106),(R u124 Z3112 124)⟩,⟨⟨(R u1 Z415 1),(R (R Z4579 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1392 u95 95),(R (R Z6932 u24 24) u88 88),(R Z1392 u95 95),(R Z1392 u95 95)⟩,(R u106 Z2393 106),(R u127 (R (R Z3263 u95 95) u111 111) 127)⟩,⟨⟨(R u79 Z657 79),Z5072,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1541,(R (R Z7231 u18 18) u82 82),Z1541,Z1541⟩,(R u124 Z2684 124),Z3542⟩,⟨⟨(R u79 Z792 79),(R (R Z5276 u36 36) u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1958 102),(R (R Z7515 u24 24) u88 88),(R u102 Z1958 102),(R u102 Z1958 102)⟩,(R Z2883 u24 24),Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,(R (R Z5342 u36 36) u100 100),Z966,Z966⟩,⟨Z1978,Z7569,Z1978,Z1978⟩,(R u113 Z2940 113)⟩,⟨⟨(R u102 Z282 102),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1181 u95 95),(R (R Z5667 u36 36) u100 100),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R u44 Z2198 44),(R u127 Z3164 127)⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4754 u90 90),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R Z1468 u31 31),(R (R Z7083 u24 24) u88 88),(R Z1468 u31 31),(R Z1468 u31 31)⟩,(R u113 Z2529 113),Z3319⟩,⟨⟨Z704,Z5116,Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7268 u18 18) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2750,Z3619⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3996 u90 90),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5411,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,Z2030,(R Z2990 u42 42)⟩,⟨⟨(R u79 Z331 79),(R (R Z4430 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1291,(R (R Z5776 u36 36) u100 100),Z1291,Z1291⟩,Z2330,Z3212⟩,⟨⟨(R u79 Z551 79),Z4791,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1499 u95 95),(R (R Z7184 u18 18) u82 82),(R Z1499 u95 95),(R Z1499 u95 95)⟩,(R u113 Z2568 113),Z3380⟩,⟨⟨Z722,Z5189,Z722,Z722⟩,⟨(R Z1788 u36 36),(R (R Z7307 u24 24) u88 88),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u102 Z2793 102),Z3680⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4146,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1070,Z5499,Z1070,Z1070⟩,(R Z2081 u100 100),(R u127 (R u124 Z3050 124) 127)⟩,⟨⟨Z386,Z4510,Z386,Z386⟩,⟨Z1351,(R (R Z6901 u18 18) u82 82),Z1351,Z1351⟩,(R u106 Z2380 106),Z3229⟩,⟨⟨(R (R u76 Z617 76) u108 108),Z4855,(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1515,(R (R (R (R Z7213 u18 18) u24 24) u82 82) u88 88),Z1515,Z1515⟩,(R u113 Z2633 113),Z3465⟩,⟨⟨(R u15 Z761 15),(R (R (R Z5225 u36 36) u90 90) u100 100),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u102 Z1901 102),(R (R Z7489 u24 24) u88 88),(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u127 Z2841 127),Z3758⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4240,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R Z5548 u36 36) u90 90) u100 100),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,(R u106 Z2171 106),(R u124 (R Z3120 u108 108) 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4588 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1396,(R (R Z6952 u24 24) u88 88),Z1396,Z1396⟩,(R Z2478 u47 47),(R u63 Z3268 63)⟩,⟨⟨Z669,Z5083,Z669,Z669⟩,⟨(R Z1548 u90 90),(R (R Z7241 u18 18) u82 82),(R Z1548 u90 90),(R Z1548 u90 90)⟩,(R Z2696 u100 100),Z3572⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5313 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1962 102),(R (R Z7522 u24 24) u88 88),(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2888,Z3814⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25361 ok25361)
