import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s27856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3514795) (lf 1062964968028782640) (lf 57349)) (node (lf 15100813457) (lf 102264245534736) (lf 15100813457) (lf 15100813457)) (node (lf 7583965201) (lf 9150593980134220103758) (lf 7583965201) (lf 7583965201)) (node (lf 17181843692) (lf 1062964973599031378) (lf 17181843692) (lf 17181843692))) (node (node (lf 13624270987) (lf 954870333050617872) (lf 8707854105766852788298) (lf 13624270987)) (node (lf 1400973) (lf 7822239225953552613400) (lf 1400973) (lf 1400973)) (node (lf 15101239449) (lf 1062926485121916940) (lf 15101239449) (lf 15101239449)) (node (lf 8389615707) (lf 909804095509413900) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981044251920580612) (lf 11678277678) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 138549740404776) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778327) (lf 105014500917286) (lf 778327) (lf 778327)) (node (lf 8657969217) (lf 1062930883168305172) (lf 8657969217) (lf 8657969217))) (node (node (lf 51129237020685) (lf 1116999922857476160) (lf 51129237020685) (lf 51129237020685)) (node (lf 614467) (lf 131953878499386) (lf 614467) (lf 614467)) (node (lf 66527500754985) (lf 122607895101496) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211569) (lf 8707691956389057855526) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1204363) (lf 3457393) (lf 909828285167910968) (lf 1204363)) (node (lf 10773348921001831055364) (lf 7896071233846752313360) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133605361377491) (lf 9150593986731289870426) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 134153237332072) (lf 2007157) (lf 2007157))) (node (node (lf 1140973575) (lf 878307490654584856) (lf 1098993765584797778) (lf 1140973575)) (node (lf 91277957943849737030778894) (lf 9150666008041444212760) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 121510733373595) (lf 122605479165972) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 9003001976861882023948) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 12483584058) (lf 5838675991) (lf 5838675991)) (node (lf 136901614297257) (lf 9298113868637915480104) (lf 136901614297257) (lf 136901614297257)) (node (lf 843877) (lf 105014769352746) (lf 843877) (lf 843877)) (node (lf 3285391) (lf 765702099828031524) (lf 3285391) (lf 3285391))) (node (node (lf 14832378013) (lf 1080980471888609364) (lf 14832378013) (lf 14832378013)) (node (lf 981897982089117834) (lf 123159530176596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15906726091) (lf 14965932100) (lf 15906726091) (lf 15906726091)) (node (lf 3375425) (lf 9003001991155533185062) (lf 3375425) (lf 3375425)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 111057654333508) (lf 10000375941)) (node (lf 8486285992611741450374) (lf 8855446040869469945872) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132995510293) (lf 134153237332063) (lf 51132995510293) (lf 51132995510293)) (node (lf 1117027414004498644) (lf 738667310071709708) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1187857) (lf 13087506460) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333678120) (lf 116558702215196) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8389369947) (lf 1098983322371915796) (lf 8389369947) (lf 8389369947)) (node (lf 1056863) (lf 765693305882492948) (lf 1056863) (lf 1056863))) (node (node (lf 1261038683667218452) (lf 16107724912) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12550824091) (lf 138550143057966) (lf 12550824091) (lf 12550824091)) (node (lf 1990891) (lf 14965833776) (lf 1990891) (lf 1990891)) (node (lf 3408153) (lf 90165322743844) (lf 3408153) (lf 3408153))) (node (node (lf 1319067) (lf 1117024662070427760) (lf 1319067) (lf 1319067)) (node (lf 5436383245) (lf 138555109113976) (lf 5436383245) (lf 5436383245)) (node (lf 1957999) (lf 6375997510) (lf 1957999) (lf 1957999)) (node (lf 3293511) (lf 828760191729549360) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1384581) (lf 117660831105059) (lf 111056043720774) (lf 1384581)) (node (lf 12416524455) (lf 8043564126041450856472) (lf 12416524455) (lf 12416524455)) (node (lf 12618104422856248672278) (lf 76972189843468) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577650871) (lf 76972793659404) (lf 16577650871) (lf 16577650871))) (node (node (lf 3422773267) (lf 878297596123529256) (lf 3422773267) (lf 3422773267)) (node (lf 1499191) (lf 9298167905236374257692) (lf 1499191) (lf 1499191)) (node (lf 139103053766869) (lf 122606552924196) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023663) (lf 81368558632980) (lf 2023663) (lf 2023663))) (node (node (lf 3959660571) (lf 864793393975787578) (lf 3959660571) (lf 3959660571)) (node (lf 516143) (lf 9150666020136072118318) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 122607492431922) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 1062939679261524004) (lf 3227941) (lf 3227941))) (node (node (lf 2214830097) (lf 6420223621556246741008) (lf 2214830097) (lf 2214830097)) (node (lf 100949364644900102929465358) (lf 8265105220901695832128) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040714415) (lf 1062972121162809418) (lf 16040714415) (lf 16040714415)) (node (lf 3359063) (lf 120952453627952) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 155655) (lf 3260771) (lf 129749620686896) (lf 155655)) (node (lf 303139) (lf 117657408552976) (lf 303139) (lf 303139)) (node (lf 50033618231379) (lf 8855401042256591503444) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679219) (lf 1098993765584724050) (lf 7852679219) (lf 7852679219))) (node (node (lf 7453250302387237781643) (lf 1008913528579162128) (lf 115455700910160) (lf 7453250302387237781643)) (node (lf 1941669) (lf 8265006119719660945432) (lf 1941669) (lf 1941669)) (node (lf 1843353) (lf 1099000914021089292) (lf 1843353) (lf 1843353)) (node (lf 8255135803) (lf 7748542315054057996300) (lf 8255135803) (lf 8255135803))) (node (node (lf 86321931657349) (lf 878304193596047406) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023607) (lf 9150404808059149271080) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827031) (lf 1004403883113906214) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 9002956945263654748180) (lf 17249050849) (lf 17249050849))) (node (node (lf 10478164980977407000588) (lf 954876383787122766) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6778691653) (lf 116561118134336) (lf 6778691653) (lf 6778691653)) (node (lf 108807751488355205487820840) (lf 1004418177973239864) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3277107) (lf 91266444984358) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1597587) (lf 3178869) (lf 101162049732664) (lf 1597587)) (node (lf 1026913085091496068) (lf 9150449830861283524624) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8043744303020015894674) (lf 9298240000213807661152) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867093) (lf 6051198665889813790732) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301723143) (lf 963877532842246168) (lf 1099008059235991656) (lf 5301723143)) (node (lf 1071961176664227982) (lf 7600815248872875294748) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8191345281055680184474) (lf 1004413777510744084) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 14020102025498824900700) (lf 738671707312914452) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12282159251) (lf 13825761358) (lf 12282159251) (lf 12282159251)) (node (lf 864792845495894168) (lf 9150593959243499175976) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 942183) (lf 909832139498405930) (lf 942183) (lf 942183)) (node (lf 3482023) (lf 90164651491364) (lf 3482023) (lf 3482023))) (node (node (lf 14832345229) (lf 1008923977362178134) (lf 14832345229) (lf 14832345229)) (node (lf 5436432453) (lf 119861129461846) (lf 5436432453) (lf 5436432453)) (node (lf 15772246187) (lf 120952655151172) (lf 15772246187) (lf 15772246187)) (node (lf 3506497) (lf 93463052156970) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4764852231) (lf 3441021) (lf 120952453726276) (lf 4764852231)) (node (lf 26940786663461) (lf 85772107743256) (lf 26940786663461) (lf 26940786663461)) (node (lf 16443416787) (lf 860277698176778252) (lf 16443416787) (lf 16443416787)) (node (lf 8121147495) (lf 6789149493632830849036) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035244966473436872716) (lf 878307490923020316) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 63225878470707) (lf 136349911810076) (lf 63225878470707) (lf 63225878470707)) (node (lf 68725987057749) (lf 1004393987374891044) (lf 68725987057749) (lf 68725987057749)) (node (lf 974943) (lf 909808493555744788) (lf 974943) (lf 974943))) (node (node (lf 10268893333) (lf 16913031292) (lf 10268893333) (lf 10268893333)) (node (lf 16980123835) (lf 7822284274044454305838) (lf 16980123835) (lf 16980123835)) (node (lf 1990819) (lf 14965932080) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 1098968476817063972) (lf 3375389) (lf 3375389))) (node (node (lf 1826977) (lf 83572547584016) (lf 1826977) (lf 1826977)) (node (lf 7315628101) (lf 9150449851752004452406) (lf 7315628101) (lf 7315628101)) (node (lf 7449960527) (lf 122610311200838) (lf 7449960527) (lf 7449960527)) (node (lf 3490125) (lf 101159633616944) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1384601) (lf 878294295977984016) (lf 129749620490310) (lf 1384601)) (node (lf 32438747488267) (lf 9297942723055982067736) (lf 32438747488267) (lf 32438747488267)) (node (lf 1108007568553951382) (lf 122604942311436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 13872528070710259515496) (lf 7453313345080875483148) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12013707411) (lf 837761900606865448) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 8264925063722461151272) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709890928797) (lf 90166329475108) (lf 123709890928797) (lf 123709890928797)) (node (lf 1958079) (lf 990873288056537108) (lf 1958079) (lf 1958079))) (node (node (lf 6107389979) (lf 981886984287633466) (lf 6107389979) (lf 6107389979)) (node (lf 1564847) (lf 116560447045686) (lf 1564847) (lf 1564847)) (node (lf 134156258156708) (lf 97862910869554) (lf 134156258156708) (lf 134156258156708)) (node (lf 3162407) (lf 801731996492890150) (lf 3162407) (lf 3162407))) (node (node (lf 4362346521) (lf 7822176171160722800656) (lf 4362346521) (lf 4362346521)) (node (lf 122059683872910) (lf 9150593972437638709312) (lf 122059683872910) (lf 122059683872910)) (node (lf 62129722695761) (lf 115455096930384) (lf 62129722695761) (lf 62129722695761)) (node (lf 3359067) (lf 5369282608) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1138821) (lf 3211625) (lf 101159767932984) (lf 1138821)) (node (lf 1351843) (lf 136349106503696) (lf 1351843) (lf 1351843)) (node (lf 102157552558725185994768402) (lf 9298140914424935563348) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 1062970465587028060) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887580933094851559428) (lf 878294296514854936) (lf 1062970465587003472) (lf 9887580933094851559428)) (node (lf 1433647) (lf 7896134288639582126104) (lf 1433647) (lf 1433647)) (node (lf 51133398278219) (lf 1004396185324437524) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315739) (lf 9002920912068589207564) (lf 16846315739) (lf 16846315739))) (node (node (lf 954848893111279762) (lf 954870335063883822) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 35737953443865) (lf 9150449844055423057960) (lf 35737953443865) (lf 35737953443865)) (node (lf 12986944728738600452128) (lf 122606687141926) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249018049) (lf 1062930883168501780) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506572230805) (lf 1008919579315667022) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736546106338197510) (lf 136352327729216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13282196226605860028456) (lf 1062972119954849848) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424567) (lf 1062940778772873254) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 8707854095871248138296) (lf 2483134469)) (node (lf 56628540203047) (lf 8855364976076177129488) (lf 56628540203047) (lf 56628540203047)) (node (lf 1744981) (lf 122606687084582) (lf 1744981) (lf 1744981)) (node (lf 136905641320661) (lf 666609716033650700) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11745239183) (lf 1080971123154092056) (lf 11745239183) (lf 11745239183)) (node (lf 62125695688745) (lf 8855193845887406506012) (lf 62125695688745) (lf 62125695688745)) (node (lf 1810525) (lf 1004418175557320724) (lf 1810525) (lf 1810525)) (node (lf 17249050861) (lf 747678905225494548) (lf 17249050861) (lf 17249050861))) (node (node (lf 14429905047) (lf 14362632278) (lf 14429905047) (lf 14429905047)) (node (lf 1116998273120665752) (lf 105564793733166) (lf 1116998273120665752) (lf 1116998273120665752)) (node (lf 1892581) (lf 1062972119015325738) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 1062939679261065252) (lf 3408145) (lf 3408145))) (node (node (lf 270351) (lf 1008926176385433690) (lf 270351) (lf 270351)) (node (lf 6241738821) (lf 123159932829786) (lf 6241738821) (lf 6241738821)) (node (lf 8389533805) (lf 14966128708) (lf 8389533805) (lf 8389533805)) (node (lf 3195205) (lf 828755795293700138) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1368199) (lf 3383707) (lf 990907372917112900) (lf 1368199)) (node (lf 57727649128487) (lf 6715371531134182948888) (lf 57727649128487) (lf 57727649128487)) (node (lf 134704470319253) (lf 1004396184787566604) (lf 134704470319253) (lf 134704470319253)) (node (lf 7986667575) (lf 747674510937079820) (lf 7986667575) (lf 7986667575))) (node (node (lf 10035389090458612408332) (lf 963877533110681628) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 133603213631667) (lf 8855301932278463594524) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725987057693) (lf 860285396368900132) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105591) (lf 81370840170516) (lf 2105591) (lf 2105591))) (node (node (lf 10805780629) (lf 954870335600754742) (lf 10805780629) (lf 10805780629)) (node (lf 2072769) (lf 9150449847353957941294) (lf 2072769) (lf 2072769)) (node (lf 7852597349) (lf 122610311200816) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 909817291662245924) (lf 3490077) (lf 3490077))) (node (node (lf 1826971) (lf 8264825971336519286800) (lf 1826971) (lf 1826971)) (node (lf 12249124504285802479684) (lf 7822347334334842257472) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 16175194347) (lf 129757338239046) (lf 16175194347) (lf 16175194347)) (node (lf 3490127) (lf 990893079265738800) (lf 3490127) (lf 3490127)))) (node (node (node (lf 2885804043) (lf 9664225296) (lf 1099008059235991622) (lf 2885804043)) (node (lf 10994736881380117200906) (lf 113259898847256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1843415) (lf 945832893937762316) (lf 1843415) (lf 1843415)) (node (lf 16712130805) (lf 8707691942095406694412) (lf 16712130805) (lf 16712130805))) (node (node (lf 12013756563) (lf 954855490918711336) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669491) (lf 105564391079976) (lf 135802102669491) (lf 135802102669491)) (node (lf 1008927827197329564) (lf 990896932388569124) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 8658067577) (lf 81369229738004) (lf 8658067577) (lf 8658067577))) (node (node (lf 14698127515) (lf 927847087293972544) (lf 14698127515) (lf 14698127515)) (node (lf 11806492703664705503264) (lf 136351656640566) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 7047274535) (lf 105015306682418) (lf 7047274535) (lf 7047274535)) (node (lf 3326247) (lf 91264834207782) (lf 3326247) (lf 3326247))) (node (node (lf 6510092321) (lf 6715398548333900709904) (lf 6510092321) (lf 6510092321)) (node (lf 6510223439) (lf 7896161339924160348238) (lf 6510223439) (lf 6510223439)) (node (lf 111225898279995991999184976) (lf 12818645072) (lf 111225898279995991999184976) (lf 111225898279995991999184976)) (node (lf 3490139) (lf 990902974870536240) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3244397) (lf 990893079265837112) (lf 1138823)) (node (lf 1351717) (lf 8855256889685120040976) (lf 1351717) (lf 1351717)) (node (lf 120410953392339) (lf 8855446079352376918102) (lf 120410953392339) (lf 120410953392339)) (node (lf 16846315731) (lf 1099000919389798492) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731940485) (lf 13087473688) (lf 1099008059235991632) (lf 9731940485)) (node (lf 61026184060967) (lf 8043744270026546003992) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510733439179) (lf 1004400583371014164) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 1062926485121794060) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1237015) (lf 1080971124630487086) (lf 1237015) (lf 1237015)) (node (lf 106115288719529) (lf 7896161319033439420456) (lf 106115288719529) (lf 106115288719529)) (node (lf 17248821469) (lf 105014501376038) (lf 17248821469) (lf 17248821469)) (node (lf 9482761497348356702400) (lf 747687702660694052) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 10805813397) (lf 963886881576763476) (lf 10805813397) (lf 10805813397)) (node (lf 5302214667) (lf 131955220676686) (lf 5302214667) (lf 5302214667)) (node (lf 7449960491) (lf 111063492804676) (lf 7449960491) (lf 7449960491)) (node (lf 3440955) (lf 990883183661285414) (lf 3440955) (lf 3440955)))) (node (node (node (lf 4630814725) (lf 3449251) (lf 134148203790404) (lf 4630814725)) (node (lf 100617059377319) (lf 8265096187314162008080) (lf 100617059377319) (lf 100617059377319)) (node (lf 64327135158341) (lf 14965850175) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 738667307924226060) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 11745222791) (lf 878297595318222876) (lf 11745222791) (lf 11745222791)) (node (lf 35737416572945) (lf 100066027552796) (lf 35737416572945) (lf 35737416572945)) (node (lf 53332555816989) (lf 105013293416468) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980484317) (lf 8707610881700160389140) (lf 16980484317) (lf 16980484317))) (node (node (lf 31338296188949) (lf 14631329882) (lf 31338296188949) (lf 31338296188949)) (node (lf 11584834533905444192282) (lf 119858445107246) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1876131) (lf 105015708942384) (lf 1876131) (lf 1876131)) (node (lf 3277077) (lf 828752496758816804) (lf 3277077) (lf 3277077))) (node (node (lf 778267) (lf 1080987068958376032) (lf 778267) (lf 778267)) (node (lf 6241738765) (lf 136354475212896) (lf 6241738765) (lf 6241738765)) (node (lf 16175177957) (lf 134153237332036) (lf 16175177957) (lf 16175177957)) (node (lf 3162439) (lf 93465468338218) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1384583) (lf 3539327) (lf 1098999263142838340) (lf 1384583)) (node (lf 57728185999397) (lf 9150341748868272947224) (lf 57728185999397) (lf 57728185999397)) (node (lf 134705007206549) (lf 1004400582834143244) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130743) (lf 909804095509233676) (lf 16712130743) (lf 16712130743))) (node (node (lf 1204243) (lf 1080971123422527516) (lf 1204243) (lf 1204243)) (node (lf 1089973376620322978) (lf 8265105201110486532124) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8389369885) (lf 105014366863396) (lf 8389369885) (lf 8389369885)) (node (lf 2056439) (lf 828743700665794580) (lf 2056439) (lf 2056439))) (node (node (lf 1319065) (lf 1080963977066709046) (lf 1319065) (lf 1319065)) (node (lf 1564735) (lf 8855401021365870575662) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 134153237332016) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 90166933454884) (lf 3490079) (lf 3490079))) (node (node (lf 1826959) (lf 85771570872336) (lf 1826959) (lf 1826959)) (node (lf 61028331806791) (lf 9298086860234290741312) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040943823) (lf 122609103142986) (lf 16040943823) (lf 16040943823)) (node (lf 3195219) (lf 4698177584) (lf 3195219) (lf 3195219)))) (node (node (node (lf 10403029131) (lf 864780748316999696) (lf 1062960569982255178) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 131951596797976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1761433) (lf 1004423672578670604) (lf 1761433) (lf 1761433)) (node (lf 17249018041) (lf 990868890010025996) (lf 17249018041) (lf 17249018041))) (node (node (lf 15944596496403) (lf 1116999921246863400) (lf 15944596496403) (lf 15944596496403)) (node (lf 7010591510958326464662) (lf 119858042454056) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1135030266232471708) (lf 1062972118612672548) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 8658034801) (lf 9002920916466635718676) (lf 8658034801) (lf 8658034801))) (node (node (lf 14698373275) (lf 981891934036115520) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231119008) (lf 116560715481146) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 6912794663) (lf 1099000916571226162) (lf 6912794663) (lf 6912794663)) (node (lf 3359023) (lf 828753595465138214) (lf 3359023) (lf 3359023))) (node (node (lf 15100813469) (lf 8264925050528321617936) (lf 15100813469) (lf 15100813469)) (node (lf 53331750412305) (lf 8265105228598277226574) (lf 53331750412305) (lf 53331750412305)) (node (lf 140753663541484) (lf 129749620613200) (lf 140753663541484) (lf 140753663541484)) (node (lf 3408225) (lf 6979977264) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 1098993765584617520) (lf 155653)) (node (lf 15101075617) (lf 105562780467216) (lf 15101075617) (lf 15101075617)) (node (lf 62128917192721) (lf 9298167932724164952142) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 1062964968028889170) (lf 1990771) (lf 1990771))) (node (node (lf 11476885643) (lf 963877532305375248) (lf 9003002010946742485066) (lf 11476885643)) (node (lf 1941675) (lf 9150404799263056248856) (lf 1941675) (lf 1941675)) (node (lf 2040021) (lf 1062972117002059788) (lf 2040021) (lf 2040021)) (node (lf 8389615675) (lf 76971183226892) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046450943836164) (lf 11677491246) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515577) (lf 7084369471799921393704) (lf 1515577) (lf 1515577)) (node (lf 778319) (lf 91265840840742) (lf 778319) (lf 778319)) (node (lf 8657838145) (lf 1098959680724140052) (lf 8657838145) (lf 8657838145))) (node (node (lf 10477894764999764770828) (lf 1135012670153392192) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 680003) (lf 136351925076026) (lf 680003) (lf 680003)) (node (lf 66527500738601) (lf 1004413779926663224) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244337) (lf 909818389160558630) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1335435) (lf 3482023) (lf 8707773031077955321912) (lf 1335435)) (node (lf 1315106069256880132) (lf 8043645186436697161744) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 133605092909203) (lf 9298167939321234718810) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867123) (lf 1099008064269221996) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3154255887) (lf 927848735823216664) (lf 1062970465587101788) (lf 3154255887)) (node (lf 855780147877691534) (lf 6420223628153316507676) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 138003542139035) (lf 105013293137940) (lf 138003542139035) (lf 138003542139035)) (node (lf 14020102025499227619420) (lf 1062926485121990668) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 3691175943) (lf 13087752250) (lf 3691175943) (lf 3691175943)) (node (lf 106115288604825) (lf 8265105207707556298792) (lf 106115288604825) (lf 106115288604825)) (node (lf 876645) (lf 860285396771553322) (lf 876645) (lf 876645)) (node (lf 3293443) (lf 801730896981262372) (lf 3293443) (lf 3293443))) (node (node (lf 10537312397) (lf 1135023667417153620) (lf 10537312397) (lf 10537312397)) (node (lf 1053955576127045770) (lf 131955623329876) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040943819) (lf 115461539381316) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 1062940778773151782) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074117765) (lf 3375485) (lf 1062960569982206020) (lf 11074117765)) (node (lf 8486322021408760414342) (lf 9150593946049359642640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 64327672045589) (lf 860268902083624972) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135041812513980628) (lf 738667311682322444) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 26939175854093) (lf 878301993364799516) (lf 26939175854093) (lf 26939175854093)) (node (lf 11216124826914795094032) (lf 117658213859356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6241869853) (lf 1098959680724262932) (lf 6241869853) (lf 6241869853)) (node (lf 1007735) (lf 8707628896098669903892) (lf 1007735) (lf 1007735))) (node (node (lf 1261038684137005078) (lf 16644333688) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 16845856947) (lf 7084369475098456277038) (lf 16845856947) (lf 16845856947)) (node (lf 1925315) (lf 111063492804656) (lf 1925315) (lf 1925315)) (node (lf 3424537) (lf 990882084149559332) (lf 3424537) (lf 3424537))) (node (node (lf 1319063) (lf 1135043458626453624) (lf 1319063) (lf 1319063)) (node (lf 7315628113) (lf 7822284278442500816950) (lf 7315628113) (lf 7315628113)) (node (lf 7584211047) (lf 14965932102) (lf 7584211047) (lf 7584211047)) (node (lf 3342663) (lf 97861903990832) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11342651537) (lf 734170311808974864) (lf 945866977925742662) (lf 11342651537)) (node (lf 12416524453) (lf 8264925054926368129048) (lf 12416524453) (lf 12416524453)) (node (lf 12618104422856248573974) (lf 122604942295052) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9150697582724241866934) (lf 1062926485121531916) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5570453523) (lf 11275624488) (lf 5570453523) (lf 5570453523)) (node (lf 31339772796967) (lf 95668786282536) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733455517) (lf 909832139095752740) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023647) (lf 909808493555908628) (lf 2023647) (lf 2023647))) (node (node (lf 6107144219) (lf 878307492936286266) (lf 6107144219) (lf 6107144219)) (node (lf 1581247) (lf 9298276001523035996206) (lf 1581247) (lf 1581247)) (node (lf 16443613413) (lf 105015306403890) (lf 16443613413) (lf 16443613413)) (node (lf 3260709) (lf 1098968476817358884) (lf 3260709) (lf 3260709))) (node (node (lf 4362346525) (lf 92368640737296) (lf 4362346525) (lf 4362346525)) (node (lf 100949364644900102929432590) (lf 8855401031261475225664) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8855513644349823500462) (lf 1098989367538212938) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3408215) (lf 6979878960) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 286727) (lf 3309923) (lf 134148204068912) (lf 286727)) (node (lf 319523) (lf 119856431841296) (lf 319523) (lf 319523)) (node (lf 63227757764691) (lf 9150548947436481200212) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255332403) (lf 1099000918718709842) (lf 8255332403) (lf 8255332403))) (node (node (lf 1155085) (lf 1080953530431176720) (lf 1062964968028782672) (lf 1155085)) (node (lf 15906152589) (lf 8855301930079440338968) (lf 15906152589) (lf 15906152589)) (node (lf 2039961) (lf 860277698713649172) (lf 2039961) (lf 2039961)) (node (lf 16980599027) (lf 8117477196528920117260) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108525670533) (lf 864786790463569966) (lf 117108525670533) (lf 117108525670533)) (node (lf 31339772715033) (lf 7822284270745919422504) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827023) (lf 105014501081126) (lf 1827023) (lf 1827023)) (node (lf 17249050817) (lf 990873288862040084) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478164982626875768844) (lf 963883583041880142) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5704818693) (lf 119859653066816) (lf 5704818693) (lf 5704818693)) (node (lf 13282160193960349040680) (lf 990896933730746424) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309875) (lf 1062940778772856870) (lf 3309875) (lf 3309875)))) (node (node (node (lf 7158066364012550996100) (lf 3277173) (lf 1062950674377605176) (lf 7158066364012550996100)) (node (lf 1368103) (lf 9298023783451228373008) (lf 1368103) (lf 1368103)) (node (lf 8929188018558074372242) (lf 105012756471820) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13724918087124272316500) (lf 666609713886167052) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 5301985295) (lf 981891931351760920) (lf 5301985295) (lf 5301985295)) (node (lf 8781505959233624260750) (lf 7822176177757792567324) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9224371956933029675162) (lf 81370236452884) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599021) (lf 738671708118220820) (lf 16980599021) (lf 16980599021))) (node (node (lf 14429642899) (lf 13826023502) (lf 14429642899) (lf 14429642899)) (node (lf 1116998273120780456) (lf 9298167911833444024360) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 843843) (lf 990896932791222314) (lf 843843) (lf 843843)) (node (lf 3383707) (lf 90165322580004) (lf 3383707) (lf 3383707))) (node (node (lf 8117288054694580748428) (lf 1080981571400237142) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 6241787979) (lf 123159664394326) (lf 6241787979) (lf 6241787979)) (node (lf 1941613) (lf 122610311200836) (lf 1941613) (lf 1941613)) (node (lf 3522881) (lf 93465468076074) (lf 3522881) (lf 3522881)))) (node (node (node (lf 4765048839) (lf 3506557) (lf 6979977284) (lf 4765048839)) (node (lf 31338833174565) (lf 7084252369413516525592) (lf 31338833174565) (lf 31338833174565)) (node (lf 14295916693) (lf 1004392886252634124) (lf 14295916693) (lf 14295916693)) (node (lf 8121147479) (lf 747674508521160716) (lf 8121147479) (lf 8121147479))) (node (node (lf 10035389081661512728588) (lf 927831143905607708) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 11289920813158002606098) (lf 138548935098396) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 53332555767837) (lf 860280998322323492) (lf 53332555767837) (lf 53332555767837)) (node (lf 909407) (lf 81369229557780) (lf 909407) (lf 909407))) (node (node (lf 1253527) (lf 878304194132918326) (lf 1253527) (lf 1253527)) (node (lf 1532061) (lf 7896071250339426730030) (lf 1532061) (lf 1532061)) (node (lf 8929278100447367282850) (lf 115461539381296) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 90165322760228) (lf 3391773) (lf 3391773))) (node (node (lf 1269911) (lf 7084234350616960499728) (lf 1269911) (lf 1269911)) (node (lf 6241689613) (lf 8265069186607118663734) (lf 6241689613) (lf 6241689613)) (node (lf 7449927759) (lf 12818645062) (lf 7449927759) (lf 7449927759)) (node (lf 3359055) (lf 909828284765110320) (lf 3359055) (lf 3359055)))) (node (node (node (lf 756688309946728580) (lf 878297594512916496) (lf 134148203872326) (lf 756688309946728580)) (node (lf 58827831894059) (lf 100065759117336) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101255893) (lf 909804096918732812) (lf 15101255893) (lf 15101255893)) (node (lf 113643749955258445950943288) (lf 828739302619283468) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14161191059) (lf 878304193193394216) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407757334) (lf 8855220874082240544808) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 139103322218653) (lf 122606553006116) (lf 139103322218653) (lf 139103322218653)) (node (lf 1827007) (lf 81370840334356) (lf 1827007) (lf 1827007))) (node (node (lf 85232590957988797898440714) (lf 981891933633462330) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1581121) (lf 117659958689846) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 122607492530226) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 828753594659766310) (lf 3211559) (lf 3211559))) (node (node (lf 6509830169) (lf 8264898028930557345808) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998050958) (lf 9298167925027583557696) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129722695729) (lf 122609640030288) (lf 62129722695729) (lf 62129722695729)) (node (lf 3391835) (lf 115454224416816) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 909828284765208632) (lf 1204357)) (node (lf 1368227) (lf 138548129792016) (lf 1368227) (lf 1368227)) (node (lf 102158438002440724053245970) (lf 8855446078252865290324) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 1062972122370768988) (lf 16443662547) (lf 16443662547))) (node (node (lf 86321394720907) (lf 783715955561054232) (lf 1098999263142838352) (lf 86321394720907)) (node (lf 26941189349415) (lf 8265069170114444247064) (lf 26941189349415) (lf 26941189349415)) (node (lf 104576584825608357357961290) (lf 105013292957716) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16846315707) (lf 945832893065330700) (lf 16846315707) (lf 16846315707))) (node (node (lf 954846693886673028) (lf 963877534318641198) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 66524816023593) (lf 7822347321140702724136) (lf 66524816023593) (lf 66524816023593)) (node (lf 12987084341976450695200) (lf 1004413778718703654) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17248952545) (lf 1098959680724336660) (lf 17248952545) (lf 17248952545))) (node (node (lf 10537361549) (lf 1080977171206242382) (lf 10537361549) (lf 10537361549)) (node (lf 12027736550504384708614) (lf 138551351017536) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 12818366532) (lf 1925227) (lf 1925227)) (node (lf 3506487) (lf 909818389563260966) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 1062950674377801784) (lf 4630618117)) (node (lf 88859811120685952419553314) (lf 9150512881256066826256) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 51132995625029) (lf 105015306608690) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104664576213) (lf 7748299120674179547148) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 13892722831) (lf 1116999920173121560) (lf 13892722831) (lf 13892722831)) (node (lf 35737416622097) (lf 95667980976156) (lf 35737416622097) (lf 35737416622097)) (node (lf 53332555817045) (lf 990896931314827284) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104664527069) (lf 747678906567671828) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7896026202252887867526) (lf 14362894422) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1531963) (lf 113261375242286) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 1098983323848310826) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 1098968476816900132) (lf 3457297) (lf 3457297))) (node (node (lf 778273) (lf 1080983770423492698) (lf 778273) (lf 778273)) (node (lf 7315480645) (lf 131956025983066) (lf 7315480645) (lf 7315480645)) (node (lf 13429788193594314408036) (lf 129755190755396) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3260741) (lf 93463857627178) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11342585991) (lf 3408255) (lf 1098993765584617540) (lf 11342585991)) (node (lf 57728185999399) (lf 7084306412609045069848) (lf 57728185999399) (lf 57728185999399)) (node (lf 16443482325) (lf 105012756086796) (lf 16443482325) (lf 16443482325)) (node (lf 16712130803) (lf 8707610877302113878028) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956877) (lf 981874339434151964) (lf 9731956877) (lf 9731956877)) (node (lf 133602945163411) (lf 7896134290838605381660) (lf 133602945163411) (lf 133602945163411)) (node (lf 8389369941) (lf 1004400584444756004) (lf 8389369941) (lf 8389369941)) (node (lf 2105583) (lf 1062930883168043028) (lf 2105583) (lf 2105583))) (node (node (lf 12416393365) (lf 963877534855512118) (lf 12416393365) (lf 12416393365)) (node (lf 16980123805) (lf 8265069182209072152622) (lf 16980123805) (lf 16980123805)) (node (lf 7047258181) (lf 12818645040) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 8707773020082839044132) (lf 3522845) (lf 3522845))) (node (node (lf 1237135) (lf 8855121781696298680336) (lf 1237135) (lf 1237135)) (node (lf 12249124504285802479628) (lf 8265069192104676802624) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 16175194343) (lf 134153237332038) (lf 16175194343) (lf 16175194343)) (node (lf 3539279) (lf 101162049536048) (lf 3539279) (lf 3539279)))) (node (node (node (lf 5033385995) (lf 13087408144) (lf 945866977925791818) (lf 5033385995)) (node (lf 12550791339) (lf 116558433779736) (lf 12550791339) (lf 12550791339)) (node (lf 16711950551) (lf 1004418175020449804) (lf 16711950551) (lf 16711950551)) (node (lf 16712130745) (lf 9002839847275296391180) (lf 16712130745) (lf 16712130745))) (node (node (lf 14161240211) (lf 981891932425502760) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 113260972589096) (lf 101717107859607) (lf 101717107859607)) (node (lf 9298167940976811344028) (lf 1004423674189283364) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 8658067569) (lf 1062930883168223252) (lf 8658067569) (lf 8658067569))) (node (node (lf 12550627475) (lf 927848738507571264) (lf 12550627475) (lf 12550627475)) (node (lf 96718788228421268019740704) (lf 138550679928886) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 7449927751) (lf 1062954527366152242) (lf 7449927751) (lf 7449927751)) (node (lf 3162411) (lf 91266444820518) (lf 3162411) (lf 3162411))) (node (node (lf 10805813401) (lf 7084333429808762830864) (lf 10805813401) (lf 10805813401)) (node (lf 7583965263) (lf 8265096221399022469198) (lf 7583965263) (lf 7583965263)) (node (lf 111225898279995991999184944) (lf 6980100176) (lf 111225898279995991999184944) (lf 111225898279995991999184944)) (node (lf 3539291) (lf 1062960569982206000) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 101162049634360) (lf 1204359)) (node (lf 1315073083908046852) (lf 7084387473004291375120) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 133605361361107) (lf 9150593984532266614870) (lf 133605361361107) (lf 133605361361107)) (node (lf 16846315699) (lf 129755190755432) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537279629) (lf 878301993096364056) (lf 8707854110164899299410) (lf 10537279629)) (node (lf 61026049810471) (lf 9150548914451132366872) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003542139091) (lf 860288693830090772) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 1098955282677628940) (lf 2072701) (lf 2072701))) (node (node (lf 1677910035) (lf 1135014320159031342) (lf 1677910035) (lf 1677910035)) (node (lf 106115288719513) (lf 8265096200508301541416) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101304993) (lf 1062954526560845862) (lf 15101304993) (lf 15101304993)) (node (lf 3162371) (lf 7453232293481722200100) (lf 3162371) (lf 3162371))) (node (node (lf 121506840682645) (lf 981901280086278228) (lf 121506840682645) (lf 121506840682645)) (node (lf 129207314800843) (lf 136353267253326) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 111057050353732) (lf 7181262891) (lf 7181262891)) (node (lf 3506491) (lf 91266445082662) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1155205) (lf 3506553) (lf 111056043720772) (lf 1155205)) (node (lf 127005875314855) (lf 8855391997673941401616) (lf 127005875314855) (lf 127005875314855)) (node (lf 46734814781461) (lf 14965932095) (lf 46734814781461) (lf 46734814781461)) (node (lf 9298276040563618513108) (lf 6789140486433576091660) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13892706439) (lf 10469269532) (lf 13892706439) (lf 13892706439)) (node (lf 62126769446953) (lf 102265050841116) (lf 62126769446953) (lf 62126769446953)) (node (lf 6241869909) (lf 1062954525352886292) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131228) (lf 9002758786880050085908) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345598996) (lf 15033720928) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 11585104751532957909018) (lf 123156980039726) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925351) (lf 122607894986800) (lf 1925351) (lf 1925351)) (node (lf 3293461) (lf 828752498369429540) (lf 3293461) (lf 3293461))) (node (node (lf 188431) (lf 1117015865977405536) (lf 188431) (lf 188431)) (node (lf 7315480589) (lf 138553498501216) (lf 7315480589) (lf 7315480589)) (node (lf 16980517101) (lf 134148203995204) (lf 16980517101) (lf 16980517101)) (node (lf 3211591) (lf 1062942977796210730) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11342585989) (lf 1597475) (lf 129749620686916) (lf 11342585989)) (node (lf 57728186064937) (lf 95667712540696) (lf 57728186064937) (lf 57728186064937)) (node (lf 1098999269653364884) (lf 860288693293219852) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880279) (lf 76971183046668) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 1134996726765027356) (lf 3422724115) (lf 3422724115)) (node (lf 1089971177395601554) (lf 9150548916650155622428) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709890978005) (lf 90166329376804) (lf 123709890978005) (lf 123709890978005)) (node (lf 2056431) (lf 7748461254658811691028) (lf 2056431) (lf 2056431))) (node (node (lf 12416458905) (lf 1080971125167358006) (lf 12416458905) (lf 12416458905)) (node (lf 532543) (lf 8855419035764380090414) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 134155384815664) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 1062939679261327396) (lf 3522847) (lf 3522847))) (node (node (lf 8191210140627507527822) (lf 7600761199080276983824) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 61028197556295) (lf 8855392024062220468288) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040943791) (lf 1004423676739420234) (lf 16040943791) (lf 16040943791)) (node (lf 3277139) (lf 111055641018416) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11476770955) (lf 878307490117713936) (lf 1098989367538090058) (lf 11476770955)) (node (lf 1400997) (lf 136349643374616) (lf 1400997) (lf 1400997)) (node (lf 16711868569) (lf 105012756545548) (lf 16711868569) (lf 16711868569)) (node (lf 1153058410315284664) (lf 76972793823244) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15944596496389) (lf 1134999476013858856) (lf 15944596496389) (lf 15944596496389)) (node (lf 9076653869361651925158) (lf 123156577386536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1098983323445657636) (lf 1826911) (lf 1826911)) (node (lf 8658034785) (lf 945837291111841812) (lf 8658034785) (lf 8658034785))) (node (node (lf 1286173) (lf 1008913531800387648) (lf 1286173) (lf 1286173)) (node (lf 1597507) (lf 117660227125306) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 105015709040696) (lf 16040911015) (lf 16040911015)) (node (lf 3440943) (lf 828753595599355942) (lf 3440943) (lf 3440943))) (node (node (lf 12953329817) (lf 8855220860888101011472) (lf 12953329817) (lf 12953329817)) (node (lf 62127843434513) (lf 9298122896727891165262) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175186156) (lf 134148203995216) (lf 16175186156) (lf 16175186156)) (node (lf 3440993) (lf 129749620490288) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 286725) (lf 3162467) (lf 1062970465587003440) (lf 286725)) (node (lf 8265006124671490523280) (lf 113259361976336) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 12396716473473078771728) (lf 8043744303011894837332) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 7986913395) (lf 1062972121699680338) (lf 7986913395) (lf 7986913395))) (node (node (lf 13624369291) (lf 981891930814890000) (lf 1062960569982451786) (lf 13624369291)) (node (lf 15906201741) (lf 7600923333064909127704) (lf 15906201741) (lf 15906201741)) (node (lf 1745049) (lf 1098983321835044876) (lf 1745049) (lf 1745049)) (node (lf 8255332443) (lf 1098955282677547020) (lf 8255332443) (lf 8255332443))) (node (node (lf 86321931657363) (lf 13087653934) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558569) (lf 7822239234749645635624) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843423) (lf 1004400584578973734) (lf 1843423) (lf 1843423)) (node (lf 17249050873) (lf 8117513229723985657876) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478164982626875818004) (lf 1135014321366990912) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1663171) (lf 138550948364346) (lf 1663171) (lf 1663171)) (node (lf 66528037642281) (lf 105015709139000) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 91264834371622) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1597579) (lf 3506545) (lf 945857082321141816) (lf 1597579)) (node (lf 11342749829) (lf 8265006115321614434320) (lf 11342749829) (lf 11342749829)) (node (lf 133605361344659) (lf 9298239996915272777818) (lf 133605361344659) (lf 133605361344659)) (node (lf 66528306159701) (lf 1099008059235991647) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5301739535) (lf 954870333587488792) (lf 1098999263142936668) (lf 5301739535)) (node (lf 1071961176664260774) (lf 92369446043676) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 138003407855819) (lf 122605479182356) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227553884) (lf 9003074034455920082956) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 5838921751) (lf 12886237248) (lf 5838921751) (lf 5838921751)) (node (lf 136902151184553) (lf 8265123222106065813544) (lf 136902151184553) (lf 136902151184553)) (node (lf 942181) (lf 105014769516586) (lf 942181) (lf 942181)) (node (lf 3326211) (lf 828752495148138532) (lf 3326211) (lf 3326211))) (node (node (lf 121506572181645) (lf 981902379597906006) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173196812426) (lf 136353669906516) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040943787) (lf 115455096930372) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 9003074048749571244070) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11074183301) (lf 3391869) (lf 1098989367538040900) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 9150666003643397701648) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135043605) (lf 666609717040283660) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982748884) (lf 8707601870102859120652) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 26940249612301) (lf 837759151358033948) (lf 26940249612301) (lf 26940249612301)) (node (lf 11216124835161333628944) (lf 123155772080156) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 68725718605853) (lf 1099000914557960212) (lf 68725718605853) (lf 68725718605853)) (node (lf 1007727) (lf 828743699055116308) (lf 1007727) (lf 1007727))) (node (node (lf 1261038684137005076) (lf 16644595832) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 9224227823600260169882) (lf 8855256906177794457646) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 122609103093808) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 90166933356580) (lf 3490073) (lf 3490073))) (node (node (lf 1319055) (lf 5756068777307456864272) (lf 1319055) (lf 1319055)) (node (lf 6241787917) (lf 8043645207327418089526) (lf 6241787917) (lf 6241787917)) (node (lf 7584211023) (lf 115461539381318) (lf 7584211023) (lf 7584211023)) (node (lf 3375437) (lf 97863514603568) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1253521) (lf 878285499884830736) (lf 1062960569982206022) (lf 1253521)) (node (lf 101166412513444) (lf 8855220865286147522584) (lf 101166412513444) (lf 101166412513444)) (node (lf 16577650899) (lf 105012756267020) (lf 16577650899) (lf 16577650899)) (node (lf 2039929) (lf 1098955282677366796) (lf 2039929) (lf 2039929))) (node (node (lf 10134659219) (lf 11274838056) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 7084333443002902364200) (lf 30239992635415) (lf 30239992635415)) (node (lf 139103053766813) (lf 1004413778584485924) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023615) (lf 81369229721620) (lf 2023615) (lf 2023615))) (node (node (lf 3959644179) (lf 927848738104918074) (lf 3959644179) (lf 3959644179)) (node (lf 1564859) (lf 102266795671606) (lf 1564859) (lf 1564859)) (node (lf 15906676901) (lf 122607492448306) (lf 15906676901) (lf 15906676901)) (node (lf 3309861) (lf 9003074047650059616292) (lf 3309861) (lf 3309861))) (node (node (lf 6509830173) (lf 7084306408210998558736) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717199) (lf 9298140903429819285568) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 1099000918181838922) (lf 1974385) (lf 1974385)) (node (lf 3424599) (lf 129749620391984) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342691) (lf 1099008059235991600) (lf 77978150488493595035746308)) (node (lf 352291) (lf 123154966773776) (lf 352291) (lf 352291)) (node (lf 63228026200147) (lf 9298122900026426048596) (lf 63228026200147) (lf 63228026200147)) (node (lf 7718199347) (lf 120959097700444) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140957189) (lf 1080971122617221136) (lf 1098993765584617552) (lf 1140957189)) (node (lf 1941645) (lf 9150449835259330035736) (lf 1941645) (lf 1941645)) (node (lf 1117015867253227672) (lf 1004392886789505044) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980599019) (lf 909804097522712588) (lf 16980599019) (lf 16980599019))) (node (node (lf 702645114753925252) (lf 878307492130979886) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136297) (lf 8265006128515753967656) (lf 66524279136297) (lf 66524279136297)) (node (lf 1843297) (lf 122606687125542) (lf 1843297) (lf 1843297)) (node (lf 17249018097) (lf 8707854076080038838292) (lf 17249018097) (lf 17249018097))) (node (node (lf 86322065875085) (lf 981897981551394894) (lf 86322065875085) (lf 86322065875085)) (node (lf 11953940565910645915652) (lf 123158187999296) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196222757368004648) (lf 105015709335608) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326259) (lf 1098969576328691750) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1089541) (lf 3309941) (lf 1098979471933440056) (lf 1089541)) (node (lf 30239724216359) (lf 7822347307946563190800) (lf 30239724216359) (lf 30239724216359)) (node (lf 8929206032956583854226) (lf 105013293342740) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 13724936101522781798484) (lf 6789068428839538032652) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 9731956875) (lf 1008913529116033048) (lf 9731956875) (lf 9731956875)) (node (lf 35737416622121) (lf 8043537106642709839900) (lf 35737416622121) (lf 35737416622121)) (node (lf 9224371956933029609626) (lf 122605479264276) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224719085) (lf 7748371182666264117268) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 14228414548) (lf 12282159239) (lf 12282159239)) (node (lf 1116998273120780440) (lf 100067235512366) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 843811) (lf 105014769811498) (lf 843811) (lf 843811)) (node (lf 3244301) (lf 990882084149395492) (lf 3244301) (lf 3244301))) (node (node (lf 270363) (lf 1135024766928781398) (lf 270363) (lf 270363)) (node (lf 7315529803) (lf 136353804124246) (lf 7315529803) (lf 7315529803)) (node (lf 7584194667) (lf 12818645060) (lf 7584194667) (lf 7584194667)) (node (lf 3547567) (lf 1098971775351783466) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3539325) (lf 129749620490308) (lf 1171591)) (node (lf 57727112241189) (lf 8264843990133075312664) (lf 57727112241189) (lf 57727112241189)) (node (lf 134705007206611) (lf 1004393985764278284) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147447) (lf 7453232280287582666764) (lf 8121147447) (lf 8121147447))) (node (node (lf 82209907429036952849072140) (lf 927848736091652124) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 11289920815357025861650) (lf 7600923335263932383260) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 8389402717) (lf 105014366699556) (lf 8389402717) (lf 8389402717)) (node (lf 115457138689183988937637950) (lf 945837291111579668) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12416393367) (lf 878307492667850806) (lf 12416393367) (lf 12416393367)) (node (lf 2072763) (lf 8265006131814288850990) (lf 2072763) (lf 2072763)) (node (lf 1876069) (lf 122609640030256) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 909817290051633188) (lf 3440925) (lf 3440925))) (node (node (lf 1269903) (lf 7600743184681767469072) (lf 1269903) (lf 1269903)) (node (lf 7315431437) (lf 8043744286519220420662) (lf 7315431437) (lf 7315431437)) (node (lf 7449927727) (lf 129755190755398) (lf 7449927727) (lf 7449927727)) (node (lf 3408207) (lf 101160438923312) (lf 3408207) (lf 3408207)))) (node (node (node (lf 1138699) (lf 9663963152) (lf 1062970465587003462) (lf 1138699)) (node (lf 10994736881380318601250) (lf 102264782405656) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1761493) (lf 1004413776973873164) (lf 1761493) (lf 1761493)) (node (lf 13872528070710259515448) (lf 8117396131735627300876) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12013723795) (lf 864783498371137576) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 100066832859176) (lf 101717107957927) (lf 101717107957927)) (node (lf 139103053717661) (lf 945860936114782244) (lf 139103053717661) (lf 139103053717661)) (node (lf 9445859000902036996286) (lf 1062930883168206868) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361555) (lf 1008913531397734458) (lf 10537361555) (lf 10537361555)) (node (lf 11806208975238511067168) (lf 123157516910646) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7986815079) (lf 1004418177570586674) (lf 7986815079) (lf 7986815079)) (node (lf 3227943) (lf 91264028901414) (lf 3227943) (lf 3227943))) (node (node (lf 4362346513) (lf 8855193839290336739344) (lf 4362346513) (lf 4362346513)) (node (lf 130856783569038) (lf 9150666030031676768320) (lf 130856783569038) (lf 130856783569038)) (node (lf 62129722499121) (lf 120952655151184) (lf 62129722499121) (lf 62129722499121)) (node (lf 3440987) (lf 111056043720752) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1335429) (lf 3342697) (lf 101160439021624) (lf 1335429)) (node (lf 1400995) (lf 7084369458605781860368) (lf 1400995) (lf 1400995)) (node (lf 102158438020455122562727954) (lf 8265123247394833252438) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 1098999268176199772) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940491) (lf 878297595049787416) (lf 129749620686928) (lf 9731940491)) (node (lf 61026184060971) (lf 8855364980474223640600) (lf 61026184060971) (lf 61026184060971)) (node (lf 104576584825608357357961242) (lf 122605479002132) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250203) (lf 990868890010124300) (lf 16846250203) (lf 16846250203))) (node (node (lf 954848892909928580) (lf 981891932828155950) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 66524816023577) (lf 8265069178910537269288) (lf 66524816023577) (lf 66524816023577)) (node (lf 106390194929471084095471648) (lf 1004418176765280294) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952513) (lf 747687701318516772) (lf 17248952513) (lf 17248952513))) (node (node (lf 121506572230797) (lf 1080977173353726030) (lf 121506572230797) (lf 121506572230797)) (node (lf 1663051) (lf 116562057658446) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 6375915588) (lf 7315742795) (lf 7315742795)) (node (lf 3522871) (lf 909818391173873702) (lf 3522871) (lf 3522871)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 9003074058645175894072) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 9298086833846011674640) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 64327672045651) (lf 105015709261880) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104933028053) (lf 9002677717688710758412) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 11745222795) (lf 1135014318682636312) (lf 11745222795) (lf 11745222795)) (node (lf 62126769446959) (lf 7084333436405832597532) (lf 62126769446959) (lf 62126769446959)) (node (lf 6510321755) (lf 990873288258060308) (lf 6510321755) (lf 6510321755)) (node (lf 16980549869) (lf 747678907372978196) (lf 16980549869) (lf 16980549869))) (node (node (lf 1253401) (lf 14630469667) (lf 1253401) (lf 1253401)) (node (lf 32439015923739) (lf 116559910174766) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 105015306240048) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 801730898994544676) (lf 3490065) (lf 3490065))) (node (node (lf 221207) (lf 1135026965952036954) (lf 221207) (lf 221207)) (node (lf 5033730061) (lf 136354072559706) (lf 5033730061) (lf 5033730061)) (node (lf 16175177963) (lf 129749620613188) (lf 16175177963) (lf 16175177963)) (node (lf 3293509) (lf 990885382684442666) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1187975) (lf 3473791) (lf 120953259130948) (lf 1187975)) (node (lf 31339370061861) (lf 7822176175558769311768) (lf 31339370061861) (lf 31339370061861)) (node (lf 14832803989) (lf 122604942131212) (lf 14832803989) (lf 14832803989)) (node (lf 16712130791) (lf 828739301008605196) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805715085) (lf 981891931620196380) (lf 10805715085) (lf 10805715085)) (node (lf 133603213598867) (lf 8265069172313467502620) (lf 133603213598867) (lf 133603213598867)) (node (lf 6241820701) (lf 860288694903832612) (lf 6241820701) (lf 6241820701)) (node (lf 2105567) (lf 1098959680723877908) (lf 2105567) (lf 2105567))) (node (node (lf 1253525) (lf 981891933365026870) (lf 1253525) (lf 1253525)) (node (lf 2072733) (lf 9150512897748741242926) (lf 2072733) (lf 2072733)) (node (lf 7047258149) (lf 129755190755376) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 945846087204864036) (lf 3359007) (lf 3359007))) (node (node (lf 1826967) (lf 9150269686876188377104) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 8855365002464456196160) (lf 1695823) (lf 1695823)) (node (lf 16175194319) (lf 134155384815686) (lf 16175194319) (lf 16175194319)) (node (lf 3244369) (lf 1062950674377408560) (lf 3244369) (lf 3244369)))) (node (node (node (lf 5033517067) (lf 878301992559493136) (lf 990902974870585418) (lf 5033517067)) (node (lf 11745452171) (lf 119856968712216) (lf 11745452171) (lf 11745452171)) (node (lf 15101255833) (lf 990896930777956364) (lf 15101255833) (lf 15101255833)) (node (lf 17249018101) (lf 909804095509397516) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161436819) (lf 1008898686447255592) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 116559507521576) (lf 135802102669479) (lf 135802102669479)) (node (lf 1135030266232520860) (lf 105014367158308) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067553) (lf 909808493958610964) (lf 8658067553) (lf 8658067553))) (node (node (lf 14698111123) (lf 954870336271843392) (lf 14698111123) (lf 14698111123)) (node (lf 12953526433) (lf 105565599039546) (lf 12953526433) (lf 12953526433)) (node (lf 7449927719) (lf 1062972119552196658) (lf 7449927719) (lf 7449927719)) (node (lf 3195179) (lf 1062940778772693030) (lf 3195179) (lf 3195179))) (node (node (lf 10805813393) (lf 7822203192758487072784) (lf 10805813393) (lf 10805813393)) (node (lf 5436465169) (lf 8855392031758801862734) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 14966128720) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3318163) (lf 115454224498736) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1335431) (lf 3375473) (lf 1062950674377506872) (lf 1335431)) (node (lf 1315106069458231330) (lf 7600923328666862616592) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 120410819158163) (lf 9298167937122211463254) (lf 120410819158163) (lf 120410819158163)) (node (lf 16309182643) (lf 129749620686943) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 878304192119652376) (lf 9003002015344788996178) (lf 702640716170477700)) (node (lf 91277957943850287122169870) (lf 8855446045267516456984) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510733439131) (lf 105013293121556) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558125) (lf 9002956940865608237068) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1677910023) (lf 12215148598) (lf 1677910023) (lf 1677910023)) (node (lf 136902151184567) (lf 8855392010868080934952) (lf 136902151184567) (lf 136902151184567)) (node (lf 17248821409) (lf 1062972118746890278) (lf 17248821409) (lf 17248821409)) (node (lf 3187075) (lf 747687703466000420) (lf 3187075) (lf 3187075))) (node (node (lf 10805813389) (lf 1008922875703066708) (lf 10805813389) (lf 10805813389)) (node (lf 120410416439435) (lf 138552290541646) (lf 120410416439435) (lf 120410416439435)) (node (lf 16040960235) (lf 122609103093828) (lf 16040960235) (lf 16040960235)) (node (lf 3522875) (lf 1062940778772955174) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1220741) (lf 3539321) (lf 945866977925742660) (lf 1220741)) (node (lf 6715398561535624495238) (lf 8265105194513416765456) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 64327135158293) (lf 115461539487826) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135043461982863588) (lf 738667309266403340) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892968591) (lf 10940022812) (lf 13892968591) (lf 13892968591)) (node (lf 62125695639569) (lf 105563585773596) (lf 62125695639569) (lf 62125695639569)) (node (lf 68725718605909) (lf 1062930883168428052) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056891) (lf 765693303735009300) (lf 1056891) (lf 1056891))) (node (node (lf 1261025489527685140) (lf 15033983072) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11585104751532957843482) (lf 131953073193006) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990887) (lf 12818350128) (lf 1990887) (lf 1990887)) (node (lf 3326229) (lf 8707691955289546227748) (lf 3326229) (lf 3326229))) (node (node (lf 778263) (lf 1135030262339436640) (lf 778263) (lf 778263)) (node (lf 6241787973) (lf 136355548954736) (lf 6241787973) (lf 6241787973)) (node (lf 16980484325) (lf 134155384815684) (lf 16980484325) (lf 16980484325)) (node (lf 3227975) (lf 9003001993354556440618) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1187973) (lf 1335363) (lf 134148204068932) (lf 1187973)) (node (lf 101716168335525) (lf 7084333434206809341976) (lf 101716168335525) (lf 101716168335525)) (node (lf 1761367) (lf 1004403881369075724) (lf 1761367) (lf 1761367)) (node (lf 16577880247) (lf 945832893065068556) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 1135014318951071772) (lf 5570207763) (lf 5570207763)) (node (lf 1089973376418857106) (lf 8265123215508996046876) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 139103322218715) (lf 122606552907812) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056415) (lf 8707691946493453205524) (lf 2056415) (lf 2056415))) (node (node (lf 1515673) (lf 1116999922186387510) (lf 1515673) (lf 1515673)) (node (lf 516155) (lf 9150566940944269787182) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 105015306387506) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 1098968476817162276) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 8264843985735028801552) (lf 1318945) (lf 1318945)) (node (lf 43435743043599) (lf 9298113881832055013440) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040911055) (lf 122609103339594) (lf 16040911055) (lf 16040911055)) (node (lf 3293523) (lf 5369266224) (lf 3293523) (lf 3293523)))) (node (node (node (lf 13624254603) (lf 927831143100301328) (lf 8117513259410799607882) (lf 13624254603)) (node (lf 11476967565) (lf 138548666662936) (lf 11476967565) (lf 11476967565)) (node (lf 1843413) (lf 76972794044428) (lf 1843413) (lf 1843413)) (node (lf 2056315) (lf 1062926485121695756) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 1135014319756378152) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 131952670539816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794719) (lf 1098968476817285156) (lf 794719) (lf 794719)) (node (lf 8658034753) (lf 990873288056635412) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237069845) (lf 1080969474624847936) (lf 51129237069845) (lf 51129237069845)) (node (lf 565315) (lf 119859250413626) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 122607895085112) (lf 16577781927) (lf 16577781927)) (node (lf 3506479) (lf 828753596270444582) (lf 3506479) (lf 3506479))) (node (node (lf 15100813465) (lf 9150368766067990708240) (lf 15100813465) (lf 15100813465)) (node (lf 7584096337) (lf 8265123242996786741326) (lf 7584096337) (lf 7584096337)) (node (lf 140753663541484) (lf 134155384815696) (lf 140753663541484) (lf 140753663541484)) (node (lf 3473761) (lf 134148203872304) (lf 3473761) (lf 3473761)))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 1098999263142838320) (lf 90119)) (node (lf 1335331) (lf 116557896908816) (lf 1335331) (lf 1335331)) (node (lf 1728595) (lf 8265105231896812109908) (lf 1728595) (lf 1728595)) (node (lf 7852679251) (lf 1098993770618060882) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624500363) (lf 1008895936393117712) (lf 9003074068540780544074) (lf 13624500363)) (node (lf 1351821) (lf 8043645190834743672856) (lf 1351821) (lf 1351821)) (node (lf 2040033) (lf 1098955282677751820) (lf 2040033) (lf 2040033)) (node (lf 8255266907) (lf 909804095912099852) (lf 8255266907) (lf 8255266907))) (node (node (lf 117108525670547) (lf 878301994572759086) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558553) (lf 8264961092519480180776) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827035) (lf 860288695038050342) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 945837292588253204) (lf 17249050865) (lf 17249050865))) (node (node (lf 10478164982626875817996) (lf 954876381639639118) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1728707) (lf 113262583201856) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 122607895183416) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195187) (lf 945847186716393510) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1335443) (lf 3539313) (lf 990893079265935416) (lf 1335443)) (node (lf 15369314469) (lf 8855301925681393827856) (lf 15369314469) (lf 15369314469)) (node (lf 8929206034056162730178) (lf 9150666047623862812768) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 68727597867109) (lf 1099008066416705644) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301723147) (lf 963859940656201752) (lf 9003074078436385194076) (lf 5301723147)) (node (lf 1071961176664260750) (lf 7084306414808068325404) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9224371956933029675210) (lf 909832138022010900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14020088513050675347548) (lf 738671705970737172) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282175639) (lf 13087801408) (lf 12282175639) (lf 12282175639)) (node (lf 136902151184537) (lf 8855446054063609479208) (lf 136902151184537) (lf 136902151184537)) (node (lf 876647) (lf 105014769532970) (lf 876647) (lf 876647)) (node (lf 3350935) (lf 90164517273636) (lf 3350935) (lf 3350935))) (node (node (lf 14832345237) (lf 1008923975214694486) (lf 14832345237) (lf 14832345237)) (node (lf 8634058124478159274122) (lf 138552693194836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250187) (lf 122609640030276) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 828755793683021866) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2617368583) (lf 3416479) (lf 115454224498756) (lf 2617368583)) (node (lf 1384489) (lf 9298275985030361579536) (lf 1384489) (lf 1384489)) (node (lf 14832804051) (lf 1004384090159480844) (lf 14832804051) (lf 14832804051)) (node (lf 2023543) (lf 747674507178983436) (lf 2023543) (lf 2023543))) (node (node (lf 44533509398541) (lf 864780749122306076) (lf 44533509398541) (lf 44533509398541)) (node (lf 1466419) (lf 131951865233436) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 860278799299035172) (lf 6510321749) (lf 6510321749)) (node (lf 1007711) (lf 81368424251412) (lf 1007711) (lf 1007711))) (node (node (lf 10268893333) (lf 16912769148) (lf 10268893333) (lf 10268893333)) (node (lf 1581243) (lf 9150422825756193669166) (lf 1581243) (lf 1581243)) (node (lf 1990851) (lf 12818448432) (lf 1990851) (lf 1990851)) (node (lf 3326235) (lf 1062939679261229092) (lf 3326235) (lf 3326235))) (node (node (lf 1564833) (lf 6420151563962208682000) (lf 1564833) (lf 1564833)) (node (lf 7315529741) (lf 8855301946572114755638) (lf 7315529741) (lf 7315529741)) (node (lf 7584210991) (lf 122609640030278) (lf 7584210991) (lf 7584210991)) (node (lf 3457357) (lf 1062947375842476080) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1384593) (lf 878287698908119056) (lf 120952453726278) (lf 1384593)) (node (lf 1400875) (lf 9150368770466037219352) (lf 1400875) (lf 1400875)) (node (lf 14430134423) (lf 76972189859852) (lf 14430134423) (lf 14430134423)) (node (lf 66528306077753) (lf 828739301813977100) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10403094675) (lf 13087604776) (lf 10403094675) (lf 10403094675)) (node (lf 65424633258023) (lf 7822203205952626606120) (lf 65424633258023) (lf 65424633258023)) (node (lf 139103322218709) (lf 105014366961700) (lf 139103322218709) (lf 139103322218709)) (node (lf 1958111) (lf 945837291111743508) (lf 1958111) (lf 1958111))) (node (node (lf 3959644171) (lf 963877535123947578) (lf 3959644171) (lf 3959644171)) (node (lf 1564855) (lf 105565330604086) (lf 1564855) (lf 1564855)) (node (lf 16443547813) (lf 105015306485810) (lf 16443547813) (lf 16443547813)) (node (lf 3326245) (lf 765703199339659302) (lf 3326245) (lf 3326245))) (node (node (lf 2214797329) (lf 7600815242275805528080) (lf 2214797329) (lf 2214797329)) (node (lf 130856783569098) (lf 8855446067257749012544) (lf 130856783569098) (lf 130856783569098)) (node (lf 62129856913457) (lf 115461539381328) (lf 62129856913457) (lf 62129856913457)) (node (lf 3539287) (lf 134148203774000) (lf 3539287) (lf 3539287))))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 9003001997752602951730) (lf 1106053)) (node (lf 417827) (lf 131951059927056) (lf 417827) (lf 417827)) (node (lf 102158438020456222141603906) (lf 8265123246295321624660) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 1062970471157170268) (lf 16577896691) (lf 16577896691))) (node (node (lf 1946296333) (lf 1135014318145765392) (lf 120953259130960) (lf 1946296333)) (node (lf 129753781928076) (lf 9298023787849274884120) (lf 129753781928076) (lf 129753781928076)) (node (lf 1794139) (lf 860280997248581652) (lf 1794139) (lf 1794139)) (node (lf 16980599003) (lf 8707773006888699510796) (lf 16980599003) (lf 16980599003))) (node (node (lf 7822122132367603810436) (lf 927848737299611694) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524279136281) (lf 8855301938875533361192) (lf 66524279136281) (lf 66524279136281)) (node (lf 12987084341976450695248) (lf 105014501097510) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249018081) (lf 9003001981259928535060) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361557) (lf 1008919577168183374) (lf 10537361557) (lf 10537361557)) (node (lf 12027736550504854511682) (lf 131954281152576) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860044840) (lf 1062954527768805432) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3359031) (lf 91264834388006) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1409392645) (lf 3342709) (lf 9002956965054864048184) (lf 1409392645)) (node (lf 30239724199943) (lf 8265069165716397735952) (lf 30239724199943) (lf 30239724199943)) (node (lf 8929206034056095482002) (lf 105014367084580) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028083) (lf 666609715228344332) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9731956871) (lf 1080953530968047640) (lf 9731956871) (lf 9731956871)) (node (lf 26941189333009) (lf 8264898035527627112476) (lf 26941189333009) (lf 26941189333009)) (node (lf 9224371956382669815962) (lf 945860935041040404) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304224719069) (lf 8707601874500905631764) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642887) (lf 14228676692) (lf 14429642887) (lf 14429642887)) (node (lf 1116994424628641944) (lf 102266258800686) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 106994141370981130044981282) (lf 1062954526829281322) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 90166933192740) (lf 3375377) (lf 3375377))) (node (node (lf 270359) (lf 1008926174237950042) (lf 270359) (lf 270359)) (node (lf 5436432397) (lf 138552827412566) (lf 5436432397) (lf 5436432397)) (node (lf 8389501035) (lf 6980100164) (lf 8389501035) (lf 8389501035)) (node (lf 3178821) (lf 828755794488393770) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1237127) (lf 3359103) (lf 134148203872324) (lf 1237127)) (node (lf 31339370061863) (lf 92369177608216) (lf 31339370061863) (lf 31339370061863)) (node (lf 121510330785941) (lf 860280996711710732) (lf 121510330785941) (lf 121510330785941)) (node (lf 7986798647) (lf 747674509326467084) (lf 7986798647) (lf 7986798647))) (node (node (lf 10035389090458612408334) (lf 954870333855924252) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 102816619585683) (lf 8265006121918684200988) (lf 102816619585683) (lf 102816619585683)) (node (lf 6510321693) (lf 122606552743972) (lf 6510321693) (lf 6510321693)) (node (lf 2105595) (lf 990873288056373268) (lf 2105595) (lf 2105595))) (node (node (lf 10805780629) (lf 927848737836482614) (lf 10805780629) (lf 10805780629)) (node (lf 1581213) (lf 8855301942174068244526) (lf 1581213) (lf 1581213)) (node (lf 7315726437) (lf 120959097602096) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 8117477209723059650596) (lf 3473693) (lf 3473693))) (node (node (lf 1564827) (lf 8043465042451602014224) (lf 1564827) (lf 1564827)) (node (lf 7315628045) (lf 8855446061760190873654) (lf 7315628045) (lf 7315628045)) (node (lf 7449731119) (lf 129749620613190) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 945857082320945200) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2885787659) (lf 10939924496) (lf 1098999263142838342) (lf 2885787659)) (node (lf 10994736874783047434250) (lf 105563317338136) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 16711868629) (lf 76972189941772) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259417144) (lf 828739304229896204) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14161207443) (lf 878307491728326696) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 102265856147496) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232520916) (lf 1004418176631062564) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105473) (lf 1098959680724041748) (lf 2105473) (lf 2105473))) (node (node (lf 10537361547) (lf 1135014320964337722) (lf 10537361547) (lf 10537361547)) (node (lf 11806492703664705568800) (lf 131953610063926) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7047274567) (lf 990896933328093234) (lf 7047274567) (lf 7047274567)) (node (lf 3309863) (lf 91264163119142) (lf 3309863) (lf 3309863))) (node (node (lf 6509830161) (lf 95667175669776) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998050958) (lf 9298276011418640646208) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129454063665) (lf 122610311200848) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473755) (lf 945866977925742640) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 945857082321043512) (lf 1597573)) (node (lf 1466531) (lf 8264961079325340647440) (lf 1466531) (lf 1466531)) (node (lf 102158438020456222074355730) (lf 9150566962934502342742) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 1098999263142862940) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 10939990040) (lf 134148204068944) (lf 10537246859)) (node (lf 26941189316623) (lf 7896161310237346398232) (lf 26941189316623) (lf 26941189316623)) (node (lf 104576584825608357357895706) (lf 860285395295158292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 76972793921548) (lf 16846119099) (lf 16846119099))) (node (node (lf 954848893111279748) (lf 1008913530592428078) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 66524279021593) (lf 8855364989270316662824) (lf 66524279021593) (lf 66524279021593)) (node (lf 12987084341976450596896) (lf 1004423674323501094) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 17248821441) (lf 6789149506826970382372) (lf 17248821441) (lf 17248821441))) (node (node (lf 88521223348365) (lf 1135020368882270286) (lf 88521223348365) (lf 88521223348365)) (node (lf 6107553867) (lf 123159127523406) (lf 6107553867) (lf 6107553867)) (node (lf 7315742763) (lf 14965850180) (lf 7315742763) (lf 7315742763)) (node (lf 3359035) (lf 8707773021182350671910) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630683653) (lf 3424633) (lf 5369282628) (lf 4630683653)) (node (lf 88859811120682653817520134) (lf 7896161305839299887120) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132995624981) (lf 12818571332) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641205973) (lf 6125057699778824273932) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 13892706443) (lf 756694358065217564) (lf 13892706443) (lf 13892706443)) (node (lf 62125695688721) (lf 8855220867485170778140) (lf 62125695688721) (lf 62125695688721)) (node (lf 68725987057755) (lf 1004423673115541524) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549853) (lf 7748380189865518874644) (lf 16980549853) (lf 16980549853))) (node (node (lf 31337759301653) (lf 14631067738) (lf 31337759301653) (lf 31337759301653)) (node (lf 67623924949035) (lf 117659421818926) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 122607492284464) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 828752495953510436) (lf 3522833) (lf 3522833))) (node (node (lf 221199) (lf 1080987066810892384) (lf 221199) (lf 221199)) (node (lf 7315628107) (lf 131956428636256) (lf 7315628107) (lf 7315628107)) (node (lf 16980484331) (lf 129757338239044) (lf 16980484331) (lf 16980484331)) (node (lf 3342661) (lf 990885382684540970) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1253511) (lf 3506559) (lf 1062970465587003460) (lf 1253511)) (node (lf 57727649128485) (lf 8264898033328603856920) (lf 57727649128485) (lf 57727649128485)) (node (lf 16443416725) (lf 860285394758287372) (lf 16443416725) (lf 16443416725)) (node (lf 16712130775) (lf 76970377740300) (lf 16712130775) (lf 16712130775))) (node (node (lf 87970662170764) (lf 1008895937198424092) (lf 87970662170764) (lf 87970662170764)) (node (lf 837769598262853778) (lf 9298113862040845713436) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 68725718556701) (lf 1004403882979688484) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105535) (lf 828743699860488212) (lf 2105535) (lf 2105535))) (node (node (lf 12416393365) (lf 1008913531129298998) (lf 12416393365) (lf 12416393365)) (node (lf 138551351525532) (lf 8855392014166615818286) (lf 138551351525532) (lf 138551351525532)) (node (lf 7852630117) (lf 129757338239024) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 990882084149657636) (lf 3440927) (lf 3440927))) (node (node (lf 1564815) (lf 9297843639466133225488) (lf 1564815) (lf 1564815)) (node (lf 44535523139655) (lf 9150512907644345892928) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194287) (lf 111057050402890) (lf 16175194287) (lf 16175194287)) (node (lf 3162451) (lf 1098979471933243440) (lf 3162451) (lf 3162451)))) (node (node (node (lf 9597722763) (lf 878304191582781456) (lf 111057654382666) (lf 9597722763)) (node (lf 15772016811) (lf 123155503644696) (lf 15772016811) (lf 15772016811)) (node (lf 2040023) (lf 990868890211549196) (lf 2040023) (lf 2040023)) (node (lf 16712114361) (lf 76971183210508) (lf 16712114361) (lf 16712114361))) (node (node (lf 1220629) (lf 1080956280485314600) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 117659019165736) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135028616763703452) (lf 1062954526426628132) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067521) (lf 7748542319452104507412) (lf 8658067521) (lf 8658067521))) (node (node (lf 14698111115) (lf 963877535526600768) (lf 14698111115) (lf 14698111115)) (node (lf 17248559289) (lf 113262180548666) (lf 17248559289) (lf 17248559289)) (node (lf 7986798663) (lf 1098983324385181746) (lf 7986798663) (lf 7986798663)) (node (lf 3326251) (lf 1098969576328527910) (lf 3326251) (lf 3326251))) (node (node (lf 12953329821) (lf 7895990169053459496976) (lf 12953329821) (lf 12953329821)) (node (lf 62128917192783) (lf 8043744299713359953998) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541484) (lf 129755190755408) (lf 140753663541484) (lf 140753663541484)) (node (lf 3375457) (lf 120952453726256) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1597575) (lf 3408241) (lf 1098979471933341752) (lf 1597575)) (node (lf 10773348921001831055364) (lf 7822284257551779889168) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 133604958691475) (lf 9298276023513268551766) (lf 133604958691475) (lf 133604958691475)) (node (lf 9224480056519836713138) (lf 129757338239080) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1171471) (lf 864780748853870616) (lf 1062964968028962898) (lf 1171471)) (node (lf 91277957943850287122137102) (lf 9150593950447406153752) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 138003542139083) (lf 81370236354580) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 8707854071681992327180) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 13087719478) (lf 3691192343) (lf 3691192343)) (node (lf 101717107875993) (lf 9150539916047970631720) (lf 101717107875993) (lf 101717107875993)) (node (lf 1153045214564941984) (lf 1099000915765919782) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 747687705076613156) (lf 3219847) (lf 3219847))) (node (node (lf 121506840682637) (lf 1008922877850550356) (lf 121506840682637) (lf 121506840682637)) (node (lf 1053962173398212802) (lf 119860995244116) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846266603) (lf 6375997508) (lf 16846266603) (lf 16846266603)) (node (lf 3350935) (lf 9002956955159259398182) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1351813) (lf 3187075) (lf 990902974870536260) (lf 1351813)) (node (lf 8486322024707362447522) (lf 8855401004873196158992) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 64327672045637) (lf 129755190755423) (lf 64327672045637) (lf 64327672045637)) (node (lf 1135043461982863572) (lf 7453223273088327909388) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 7600842263877932630150) (lf 10469531676) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 62126769446929) (lf 113260167282716) (lf 62126769446929) (lf 62126769446929)) (node (lf 51133398294557) (lf 1062972117538930708) (lf 51133398294557) (lf 51133398294557)) (node (lf 1056879) (lf 765693305077186580) (lf 1056879) (lf 1056879))) (node (node (lf 10330428900450345598996) (lf 16107462768) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12550824107) (lf 136351119769646) (lf 12550824107) (lf 12550824107)) (node (lf 1892547) (lf 6375899184) (lf 1892547) (lf 1892547)) (node (lf 3375385) (lf 909817289648930852) (lf 3375385) (lf 3375385))) (node (node (lf 86441664369572614215221262) (lf 1135030264486920288) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315529797) (lf 138554572243056) (lf 7315529797) (lf 7315529797)) (node (lf 1135039063399416036) (lf 122609103093830) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3260743) (lf 9003074050948594499626) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1253509) (lf 107215269134371) (lf 1099008059235991620) (lf 1253509)) (node (lf 11342766245) (lf 7600842268271616311320) (lf 11342766245) (lf 11342766245)) (node (lf 47834326425623) (lf 105012756250636) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 990868890009862156) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422740499) (lf 783718705078321192) (lf 3422740499) (lf 3422740499)) (node (lf 8929061901273685835922) (lf 9298140883638609985564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709890977949) (lf 105014366879780) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056383) (lf 9002839851673342902292) (lf 2056383) (lf 2056383))) (node (node (lf 1269787) (lf 1135014320695902262) (lf 1269787) (lf 1269787)) (node (lf 516151) (lf 8855446057362144362542) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 97862910771250) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 8707854084876131860516) (lf 3195173) (lf 3195173))) (node (node (lf 2214830105) (lf 9150287701274697891856) (lf 2214830105) (lf 2214830105)) (node (lf 100948774286038799349235726) (lf 8043744292016778559552) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040911023) (lf 1062960569982378058) (lf 16040911023) (lf 16040911023)) (node (lf 3342675) (lf 115454224400432) (lf 3342675) (lf 3342675)))) (node (node (node (lf 11476787339) (lf 927848735286345744) (lf 9002956974950468698186) (lf 11476787339)) (node (lf 15906201765) (lf 7084369463003828371480) (lf 15906201765) (lf 15906201765)) (node (lf 16711950549) (lf 122604942589964) (lf 16711950549) (lf 16711950549)) (node (lf 8389615723) (lf 1098955282677530636) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182728842672787832836) (lf 11677319203) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653869361651826838) (lf 136350717116456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778331) (lf 1099000915631702052) (lf 778331) (lf 778331)) (node (lf 8657969249) (lf 81370840432660) (lf 8657969249) (lf 8657969249))) (node (node (lf 51129505521685) (lf 1080971125838446656) (lf 51129505521685) (lf 51129505521685)) (node (lf 581699) (lf 123157785346106) (lf 581699) (lf 581699)) (node (lf 135255904018598) (lf 105015709057080) (lf 135255904018598) (lf 135255904018598)) (node (lf 3178801) (lf 828753597881057318) (lf 3178801) (lf 3178801))) (node (node (lf 12953329809) (lf 100065222246416) (lf 12953329809) (lf 12953329809)) (node (lf 6510223377) (lf 8855446074954330406990) (lf 6510223377) (lf 6510223377)) (node (lf 17181843694) (lf 115461539561554) (lf 17181843694) (lf 17181843694)) (node (lf 3490145) (lf 990907372917112880) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p27856 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6a217c387085d10a61c38428847b084c11e44698a1211a217cc36705f10bf61b382fc8c8b02d432242df842e0b7a16cc21705b10b7610b82dc84f3085413c43a3870a0e8a1d2c385074910b61c3842c895f141c25744ab8a0e12aa254c507095112b628384ac8a3f141428f514d870e45328c9c5672225435e1b390d6a323175c2ff518f868e2e0a8c6c0f714f62b2408881df08fa11b45dc8bad09fa1bd426881210a26462e09f91898ff61d0e41c8742854f08f4121857b054d461e15782bd167e2ef42eb82a6a30b0aec1568bbd21c22cfa3a5c347069e2e0c564816103be1d2c5d2847d08da2ee45d684fd0dea1344090851323071fec8c0c8390e86050a3a5c1df01fa135c0c2874b108e1d040a2517f869e2b228bad175090a12245d28bb922fb13245e4517b806e0e3288fc103223e0e328bcc4570c7d45de29e863c8f2320e43c851758572019450851738c560e343da882c9d77036c5414eb79d6e3aea8b8c455022145be39d882ca2db15f433d516b82ee045a05cc0b9016a00aa1c6c37d071945a629f801f0481458e27e87030a253e1e38184cb01fa294c884916288570e1c2154eb7a2d23adc2228f86a2d310f421c8eb2a2cf132c5e4516586d202c4859516383c645860b08184a0a310f4828515f82ee02b40ed47e38df614048ae84090fd21fac42888470fee1f8c28981af08c11d4e3d68752979307c45e4515d82d21a2420484948a2f13f428b515b8ba617442a54b0386ce049c17c4a7f8ff620de41c883694a713f40f284cb0a25294653f8b0314a60c245284b03862a0c3c5814a7f862e0c341898a7e91df456c448831511dd456e18b831311413e7e3c287ae9f1b3c3c82c843b21392a0e1be80370202447c1c6442b8c3a10aa52cca8314b13aee75d8f9f08763e32705ccc51c1610ec6de50039fce3b5421d9002885703d421548f991f2260418888b2979313f4381851321da0dc2588c03f00a201aa584c59700de14bc137880d0eef1e7c3bb4a8395060c441838b0895072c441858bc894b32a0c52c830515194566075842ca2af005c00f806aa2ab00f40879153803601aa8a8c5090a0a12328a7c051048545362838509084d452e2be857b0dd90b2e10782ca96a30adc5a85149870e03ac2155147870e10aa742ce851d220f5c74d5145a07241141eb904ea287028c14f514183ea026c06b42a986d20aa289fc5530b1944ee15285db8bbe176c2a54271841a01bc13843798e2e0de240fcbbd176a207c5e05139a27244ec73c83b31d3d44ee89c913b076239f289ec21104ba0bf4122513b876e44e67478e8b079239d289bc3c507820ebc81f5135a26a44dc5b3831516e144de183830f172144d653d8a6b061229ba899c045021944c61b286110c2a0d12897c3b9076a415a896c20d00ea09c23dac7f50f6944ae2b3863ca253037401a843d21a21ce4080473b8fea1cea893c3170c5544962b186b50c79448e35b912188a618fa88fc7b70e7b1e7c39e481f8de61a042d884c10d4a17d44228847103d447605880d6a2371bdc1b7511989fa1bfc2018514a22f1dcc3ae511580ea09ba3c2c83f0f09444e1088045045127ce15882bb13e54446888855f0ab6417a888cf470aae3d22317c54b0c5e16fa887c0f5085d0ba61af82e8a1d30d6c874510d805642e416982fca21701f41d0477990a21de2884c7f90d1b211c3a5468b8d1a1a2c2a5424184260902883c07d074544167fd83b31fd9440e1b18711063a0de2880d101209a43e481d5101a2020ed41d98e98a20341e41e68e86a1ff169c1d1839f00461a442a550fd86c60de287dc163092d43e61dd83b31ced43de2e3822d053d0fbe28580bd07dd43d603e83a4a1e743cc82683cb1d3143ce1e483cf1ced43c674a9091079a4122877c4fd03e243a428a90ed8f521ffe40087fea1d70d7c18290e983e20dca873c20306f1439622280db020508862aa8220a1c715e40258392a1c3175c2fe50df84121d7411050dd8fc2214439f50db84ae087a86cc69f088618b240cc8311031435e330813105f943560a7814703b5186e30d869705b9434e21e80dd020543462af8222a19f07940df85130eaa21443fb47398ec6206c39c50cd8242192c0a1866f21971d14400883aa193115c08850c7838a070c15486e105fd42ce2eb82a8822f1a3c2554111822e004c0884601870a42ca2fdc5fb0da61802859c5a9010e0e8a3e0c0e701ca076a3dcc369054d0fbe2f083ee8ee3085c85943eb8a160faa393c7270ee11c763fa87c0800b1c743dc4001800a00042b882348f8f208c3e34773907e1dca3edc3b71fc11c8639087da902315bc1c847bb8b1a1c7e38f88108f131c843c447878e3e1eea3b5c76b10821e1a862c8410ed50a8e1b482a2a1871dac42087748ed320fc3b450c18ae2163285fc0eb0896045285ec1eb09fa0ffc28a80d121771ff4399c8230e6504be095812f005542e60968129005542de347817109551cae05182b3019d0dc61ad83708e53171c1fe86ff09fe028c0f785150fee1ff439587290fd21ccc4108497019a0eec2fa50b580a6016c01546458dae1b4c13a82a68c7f191429a863ea16703a430a82da843f082410f50b1842614f41688244921b42bc4bf887b056e2432857d0af12320acc44650af856a0afc43549fd856a0afc4fe50ad80820452855c1f106dd) (q (ReplayFast.packedGroup 6 0xdc21b6cac9238a2ee42678ac9238a2ee43a58aff06da476450851dba212061a8ecd1cb03ca0ffc8e0d1d52381475e05891b486db01941b651d58e060dc48768514a17b02941f0436d959247145dc84cf15fe1d2c56491c5177229ec1b68a11239607941ff808f217a0344381873117221a341a4818702c22e0a8dec161030d461638191bc86db47145dc8ac9099e0db48c28f2d1fee0a1c72fcfe10782397a8c2c74b15fe47248c285bb17790db653d874b15fe1ae48c2836d03fe2e4419883111e4a3f547e68287078e474e1df8e56a3a3061c884851486db1d2c56491c5177229ec57f86b9230a079425891c706a20d345c8833117060db47ea8fcd02c21ea41e38751030d46168c291c0a38b12248e251cf8f56209a8e2cac9238a473623e84d51749472e15c91c0a3930aec8e051c786060c4487e8b908e9f29ec564851f08fa2e9407e86c31422077c26e8bb5011e058c0c3874d0e9e1d0c39980c9037604f28e2c74b159229ec3618a1115fe470c1018b9106620c4415c851b1fa1470e53d8ac90d86147c5088ac903be13745da808f02c6061c34687a3237e47061a88b90a37f0c4415c836c8d87077c100851f08fa11c426e8ba5175a2ed407e812102c610240c2874d0e921f943f484610d8612528dec3110f5946ee3ff8824a3730aec15c82ad177a284459f91b7816209cc8dac5d70f7146ce2f087b8a363173c14f51af8ff220ac34687f70f2e0d1c5c181610d060cf40c386a504ce022c2d5828ea35b0ed47a051ab8d4a469e41587f8a2bf42ec067437986c60de23a5cbc115fe1d2c5c891a722bd46a63d487ff22c5469e3a58b9115fe46945dc8bc10dee07a4188836f0f521ffc2669162a34b2f0437b81e906220dbc3d2874308e22eb48d1c121028546763da8756a2eb1ddc3ac515fa2ea29ea897c3ff14211d2e3a58bc122be467489751a1900e1fda897caff159244bc87e81dd038a080c0ff81fb1772284437a84d1232e1ff4399803f162208a42b2827b0bf60a8c5de8b3f0806028c067519f8e4a1fda8cec1f721f9466e026804f03b546663918756a31f07ec87e5187837e202239bc0cd0bea1cdc413515f95fe1d2c89790fd038a080c0ff8bb914223cac1fc840317362ef48aec5d507d9450e0db8186a27b0064035513b8aba45ca897c36321fa07140ff8a11055e0af48c38b3f177a0a0c870474b97822bfc3a58b9122ea0cc2894c5d50bfd446e01f8228a22b1bd4886c4d1232d1d2e5e0815d0e9543fe21c8ec68e970c0c3a58a7aa1f702d415150f98bae0a9287bc33d21e31e7440150ef81ea187416e50eb8d06463a873c6a30aae1a92872c55d21bd2c261068b08a1b744f412050d986ce4432317c5630c5d433e27e90ce8e5312d439442a784260a9a3f1c64b0fc543461b4913a8a271bec28950c78aae4362855c2b121ed29661ad90ee94a343cc87849f38a0e457a47cc4ff22b923be1dd912e90b323bc47c485786c2450a42aca5114b1214e15e89f290a30d6c88d484f841244a2423c59b2229211627f90fa9083071c863483f8e26439a408c37f102120e601a90d08443082411048318e0643aa411c3ad21f120061c290fe8feb00dc87247f18aaa436a10dc20904350dce1ad8372853b0d8414e426d841a09b2137c20d04dd1cae0f6872a8a2b13f428a438f86fe0e3a1c9c37f07250bae1af82ea846f082c11b4233841608ca11ac20b04690a7e1b0829e85430d84150421d84120872111c20904450b3610782cc8f5b0d6c855436f86b60dba1b6c35b06d9104e1c1841287230dfc1c8440f8706103a20bc383082d10461c18410892f13fc24b43e18a060f82249c4ff09251d563d687548f571eb43d5479d8f5a1e723cac7ad0f291cde3d68736837f20040df475190021d423e4c8010f911f4640087d08f3f20043f8473590021cd23a2c8010e8905ae3cf816a801b1e7c00647678f3e1d9a3c6c79f0f191c8e3fa87228fbb1fd43ee4821904620823e7c8230f9d1f9641c87e49057211c42247eb908e1faa403c851100d1c9642887248fd321443f447e190a21f823e5c8510f951e5e42887968f1f21443c7481b903620aa3eac8310fa91e0e41887828e5b20c4396478190821e023adc83f0eb51c6e41f871a8faf20fc3eb46cd90aa1b32406c8590d99202e42986cc9013215c3664807909e1b32297c8090a5d2016403852e8eb720142974759901a14ba3abc80b0a5d06fe3ac81be8eab1d6c0df47478eae06fa392c755037d05ae3a3816a801b1c9400647238e46003238dc71b00190ce61ae833886770d7419d433d86ba0cf224ac4ff09291186280846088c7140423143df8a060f7a1f1c50307c510561c18414a32f13f4289450f89fa143a288c4fd0a2145ae283916aa2c707c48b141178a0e045a588c25f16210de61018378a29f084c8a75159870e456288cc1ef223143a638190e8a25b166c896519583fe4472885c3852215443e30e910ea1eb0e1487a461b842e186a883c385220d438e1bf90e2a1670da485950b789ca42da152c36905490aae1b482aa8453084411444a78a0e129a1d3c385074d0e861c283a0873f0e141cf43e98a160fa21f3c50b07cd0fb628583ec85f70d9c17d42ff86ce0bfa180c3670601109e1c38426868b0d941a242438426090a11fc213047d0916109824485af085c16b42db842e) (ReplayFast.packedGroup 6 0x3ac2e384ab1fea0f842488bb4a1d70afc8ef50bd977a04f45dc83fd06aa2f045dc8bbd099a43ac5c881f1217a47e450850eb8b62133437f90eaa3f32e440f886ff019225144a191d50a2a0ad44018b3f0f5621440318baca307460c28b51cb82c2061c34687f90a212b2610f874d8ece1eda397c7790e5d04f63a6813d0d8716ec2fd43398d120e5c24b413d8e9a2b2409e833917721c243614bad8162016c181913504720a8c15482750dc21cc685c82fe86732ef41fe813d177a1d341a68b8306a22b2426783388be302ac1f1433997221c040b081e3019214548ea87f710060ad43cb87ab167e1eb4058830300c644d411c82a30552099c3708339058e0bea09ecbbd15921d341a68b8302c20d445c881e314220afc2f887a50f521d0c3a887310e12472c28f81fd08fa11c453d8ba5175a03f4090813ca39712c48e54731977a2b243a683511722284415f8bb908061cc28fbc697095d0c8e0fd832321f91d3606480670e9947d62dc854a8133026404a802a8e9b2b245e0874d1772134437a81e514220ffc04785150ff21ff43468733030e06dc06551f3824a118a8e6c16109a207943fc868d2397023c0c350bd88060afc8ea464f824e0bf22e1c7850eb60b2c32785c3100d2bfe2e290bc8e9b472c3898ac91782136457f80c9128a250c3a68b9106ae1bdc0f191cd1422023c8f89191167d47c615980a323c947ae020809ca3cb0dc43a580cca39b1c4c10085fb0b720a0c14680d700a6016c056802b05aa2dc68ad85fe85ab1a4c0b982d506891d360648363107e0d1c181832306322e0c53d8b7102c2077c08f91cd1422023c0c3874d0e8604fc07e91e4a39b03241b1883f064629ec18c8b71023e077c1a38b8302c20d7418182030e264734045828d030e17f487087490baa2cfc5cd850301561c928e6c0d7013e02cc0a18b9b0e7e140c39251cb95fe2f045648bbd0de616c48e686d30e2e2e441ab91f1167e09cc8f587b9142202f415f8b9b0b8a472a8f8c5c7056a472a8f5c0b104e61ee28e6cbbd178216c457f8ac9239a2e441b68a11011e0afc72d828d1ff547362d886f309b2032410190fd068e0c0c1918319170629ec5b8868303be047c35291811091472e2f891cf0be9471e2d886f309b2058c34083970d4a47b424b51c38e9a46e63a1813ea34b1a948b0c75310992bfe06480d1177a1c4c1b68a110e830fd48948b9a86db019c06440d18802019c50840c98e8247ac8b080d10e821c1c1b680c917722bfc0f284cf234a2e4438191d50a2a095440187ab0f5946961a88741a34a03245dc8741172207c45e08aff099a47548dc91c306ad46be0b48496a34b469406491af1771470e15682b9167e28448dfc0b1228146be1ff83f1142246ae5cd80b3228146960648bb90e822f04564835709a203245dc8b9115fe46e45e44741869e03245dc8bc122c22b240f28740a31b0144120516181922ee489780d101922ee41f88b9b228717548f3474fa35614523a0c0d10e2a0db410c86f509a246ba064c0d10e261d043a78aff17220d24064474fa3861d0657f9143069e2f0406887130e820db457f820321fa0c0c564851f09621224238847d231a29ec5d68ba5024203f48b08eca8e83034438991a506921d045c891a501a21c4c57f80c99592078c3618a112396023c3a781fd14f646fc8e687a90e6a1d44064474f95924734244874ea38703443898aff06a6080c56491cd0912470a8d2caff0e82450e5c891a5091229ea064d14301911d061a78ac901a21c4c101851f09620db457f848908fa11c453d9171174a2eb409080fd22c2077c8e3813f0e821a340c583c11d8d45860ef8255027e1d041a3868d22c22e0a8f7c171095947a62e283e0a08f10f482351c982c613148bfc681092d03460688bbd15fe47a45dc83fd22fe472439891eb86aa2b228bfcbbd17720ff43778bc10e3216c426690eba1d614540f2917ea1d71fe441590eb0d4947a606886ef177a2bfc384871717822e442d882bb23d228440f684010f4f0dc43d187a7105620842fa86c50d4a134c8f251e995fe2ef406886ef0da61c2438b91eb23de2ef457f8b9105762f048f4848908fa29ec1988ba50622134c81351e9977a137c40f85c523d147be5de80d10da60fcc8f451ed8f3e212a8f5cb9105762f042d88ac909b217c43d187a71056208435286c50bea10041f98a1123d32e6c8f3c0b307d9479623e8ba4a3c703f40c251afa35e14528eec33d04ce1ee22f8c1e323c103465de836d15fe03445dc86ff07fa17c45e091c90e622b241a98b9103e247668e291c18f521ffc28b473183ca133c8e045f187fa1bfc2d884cd0a1e1fe43fe882b10421a9436285f504ae17c2068cbbd23b247740688ac9069313ac0fc851e81a31b0c50881e1011e100406887310e661a343d391e117220d245c191cd2379478638083708d8712248e686c314f5477657f91dd091229ec8d291df869e2e428eecbbd178216c437991d9159213642448a7b03be4774508808f0802034439887351056209435286c50be94776564848914f62ef48ec820108fa147c8b88ba501fa2ef45e085b11d963b4c1f9828d173602cc06b51d986da2bfc12a8257057a472415d82b114222f045c88b3f091216c41a7847d14f64654564918d174a0a3407e8f108e971cd43d4436d8e960d541b651c58e06))) (q (q (ReplayFast.packedGroup 6 0x209c110472982d21a24394528f8a0602ac0df527b81b649ea391c7230ec94a362d090f4a517006404e52898e9a088a943c56f071d4a0e24c90f4a4cb17ac2d9516f888a0e32893c6130c75346e1b283671a3303d430e82de9a1716842df4d0186120c1c680478b8c12036c68582cb0f161e1439d8829224e0402685c30b061a3406080916f0c55331e68092831a361ba436b836906c6331c68c85f90bd6341e5c782b31679331e9418cc71a0e340468d92650dd21b5c1b383631a3217e42f58b6f171e283c183806314f1331e6858cc704c64992942c61505b14a0e6858289198d1cb63968760a4eb0d9c1b181571a1f19dc1964d0ba4ea49941238d191a1600e4110875f0e3e342c932836706c6343c940c069065949fe359863e9a1f346493282470cca49e4687527d8302040a93dc1010e72088293cc56f227d49de0758112a4eb08641329264a4e7206c3b1527186ca0d9c16c82d724df14d40098228a4d3499c1955265a4d20d9c1b4836316ce2bb49328b2ca4d30d9c1b1926902ba0ca2934c3631a0e49b42459268a4db49b4182830b14dd49b6527830715e149ae36b86e50cf549a61b3836301920cac6838309061a2bc2933c6d706ce1b941b1867b02ae0ca2932c2ad1a01498e01f8567045149861b3836924bf014411e52198b8e486292ec35d0d06201a8f2c70103da0afc8f2525b842a084c1524423884611a292cc409072e12ec83e52578e1a17e292aca0307fe2e32352c6830d491ca615b8728a4a7023c0f08186a4a31c4c927c2010a3d493631986390bb5250e0558942a4971b4437085f8a493192c0908462a42707bc05292130a2d491e0bc86970955483637a920c815f02b4057802a8e971d2c1b9524582c21a0c19d520184064802921c6f5096e1452920c4b5072e0fc483a4ba583de0fe45d2523f8ca204941755237864a48da91ec4d1030d48ee090864b08c148e61409194a46f1c4487e5235a46a096c12a8f60a46b3cc412c90088f2b145c9188795100548ce0f281630972476e8ed9196a4530c3c91450f782c207943a0868321ed48c6187811f0c9a0baa917c13108d148b60f58142a457192c3365229823e4892079d13911de40fc1e6908081df03cc07781daa44f04849124adf899a133c25a8ade95af133426784c715ad489637d918383d6460a911c367063220fa910d22114860fc4519522187fe0fd4600521f89be147a903c0bb22b947162f080bd07d9470e0929206a37307c48e24c27984e290c1fe8a44984f0ffc2008c2697370784379808f1735467e85d80cc830713f4090919f0a2d030e0b0835d03c2470c0c180c323721d1a90ec5630c7948262f09208a4370a8c0e98300a4330adc2fa47938e8a1e4a90bd1c30315485604791a48c371b6430d82fca4270f84908c7cf0ff9483e07482d6a41b465c8d386a28e9f1bd43a7520b870e0e142545209817a0aa2903c65105d1481600d810ca3fb47f40a1520382ea076a900c7170a3d47fe36786d3095a07341f551b3863243f436886d3236545868b08186a34b058434191a5030d47f63a18746a3f7055c08851f9a2c21a8a8efc35d0f2e1c9419d8119058e0bf28eac1cd095946ae11c82a505461b848d551b384720aa48d5c1d305fd462605e91b2a25f0a14870413d83f204f2882c153007a43ae8cd806aa17b469c8cb50b38f4a0dca508c1e501fa28445294bc183e247525ded1051fb92ee63f587f8976b0dc40c38bad8ea21ea25d2c0a501991d363a6838c973716c439b4b918e0e16ec8704b838fc21fdc28b416f82da05bc0154b3f823e050a3e6c7eb0f9929ee28b8a11a31205124a2c3971287173c1f0429d8b9e0a72413c58d104b1c7c3af47378146171c39b481f8dee0dc23e9c1e1239a1d023d3c7f70a211d0626886f50a290db60b08683067904f6389851e81930db402d8a11019204f45dc87130e810d2637b8108827b44bc06440d18e2a17fa064ca1100b604f4064871303f21f4c5c8851f069212c426f81a709d2448c5e08bb501a22e92084c3710d4a20ac3d140d18d021bdc0f6805b027a0d2c5c1816901a20acc59f85d721c216ac14186a50f72212c05e879f06722e6a068cecb06e23ff421e87a90f3e1252064c13d14222ee406887d317220d545e0834b17061a0c02d82b3167e1c0c0f780c9099a1e9a082c109020a00aa3d3c5150ff2200c41587ab0d4a1eb42d583030bae17e43688069226a04ee11c82ff03a642ca068c13b01a22f0209dc355027903463e98b9103de13348ea405b81922ef4068813d217a07e42828bbd019225144a187a71422016c3e98b910e020ad459f83550696026c1b480b117822e0c03185b10d0629ec5d681e910a21e943d1874310561a9425884c1176a05c40ed81ab023203dc09d405b827a42f402d87c98e120d2202dcbbd0fa62e4438087a7142204f485e81f9178216c487591ab103e17d40b88825104e1f243d591e103d229ec28f86cf090212b402d8ba5072a022c26983d2a3572ef43d38a11027a17148d550eb8f4e284409e90bd03f22ef40d484df103e171c88e8b3e8f4f2ef409e90eb027a0d5485e8bbd17821bcc2d887d3172207b43d347d3869e04f202dcbbd0192016c3e980630f5629ec0f491e080b704f485e81f9177a03244a2894300b6035c7fb8053013e073405880ad016600ac0d58b3f1736) (ReplayFast.packedGroup 6 0x15742ab8cd918be0a2c6d94dff9b464ae42ac928519f632141458e229b470b1c6d185610abe49ea6d1cda3256e381c68d823d257a37fc96082491aa54b0621d8cc6a57f004c010809ca57b346c6579285198210e46498039047a0924948528586ca0d9c9424da3a56e317c6d18c9ca577092469e4da39b460a046924da3847a34f412480351a36368c10f875d0fae1dcc06e820b0dd2075c14988471b324ae421e8607082a123c1f6910aa5730b1c93d52b786ca0d9c90752b5846209ac3ad52b385260b02703c36506ce483c70352b1887218aa954c6670c55381e9588d1b06ca0d9c7038caf255210e49428cc0a55300e41c687b70ece1fc4649474d849a1d341104e07a56200e411e824d04421d943da916f007208f412682211a360d941b392a9250a381a958cd1b1b460e0c62f823d0ae20934163820b06ca0d9c1b482d7241e0b6493d80d9004232743018541006a10f413c82211a4a1d743eb875b082a165c2cd848f1b664a346cc52af9a4a4ab61498d3ca55715bc2f4858aa54f15bc952c5ef0b154a8e2b7858aa53f17fc06b85ef018e28c2700c2b7057e2972663c039252108f66638e01047949b62249146a4d31c743ab4ebb8b3645d48964e0184be498211ec23d1c0215542a98cd89c0336b42b08cf4847b08f46634df78dd21b5c2ff4dd38a7616fa6e5c5e50d6a37162b1863b0a8216fa6c2c1212456358e865813e9a4f0afc15b8b4899cf158c359863a99471264213423d847a328c66c8d271ac6122c11e8ca319b2349c6b18677047a328c66c8d271ac633d437486d706ce0d8c66a848724c2019c6668ce70bfe17bc92a8a79060e2dba6bfd26d15d9358e1b383631ac644d41968cd49ac7158c66c929f19a204d46b18c8b1ae7115c35a863e9ac7036c5418431087619043098cec9a4f33d494f8cd106ce0d8c67d8df70192199c66a832d026a055c6e68c8a99471b5c3728d731b0a372c6c98dd31a4e4a7c6b1836706c603243338d7f065a055c09a8dcd194536166e28d851c4237dc70092a70072087c3b287b5071a11140aa8cb89c030d9c1b19135065a36326fbc6d70dca349e693867a9b9b111475d4d859a4e36122d7c0390b5e087a6c2c56f0dae1b9433d803924c2091c10f875f0e3e162c6e68d390bde36126e6c36706c601a489a4dc58dae1b946d68db91a4e35ec33d8d8f8cce03226b9c23d06ce0da46b980351b1e364c6d6856f24c201441238245043e14ec29e875f0e3e1ad42b18dc49b1f35cc11e8d8f1b9600d42b1836706d24a8c9308051048e091410f853b0a7a1d7c38f86b51b8b16fc31e85e50cca16226c7cdc5006a158c1b3836924c201441238245043e14f43b287b5071a10c422086430d6638326b9c23d0ac637346c78d73194537362b18cb91ae71ad46b94d8f9b1e371695380390ac60d9c1b4821f0eca1d7c3da871f071a49e421886650c8214f49504d8f993a1ad42b18d7386ce0da402882450a7a115c3214d718b7e352e2a0863c9a87184c0758451228d349e13092609a430d9c1b19268847b348411e8dad19b236cc6c9856f24c209841238d3d1af617ac2d6c667043a20942c4423d9a4208f43048d4b0b5a337c6e683b3254a350c2cb929d1a4d16b66a585ad19ee00e49308261048e363c10f86670b5f1d7c38f92788b5b352c2d686210dd21b5c372836906c6498413085f9199a335433d85eb0cce2d845f68067056629122d6d2a70b5908f669085af19ea35c401c8d1b047a37fc12392aa8b5f0df46b98cdf1ac6373410480391a3608f46e282470c0e10e410f875d0ec6206c31692a30b5e1d6a6b9cd731a3608f41238df719ee380401c92ab88724a463a6821e9bef08f41238d1b0ade0df41b2836706d216b4676860708720144122853b0a7a0b7c01080e904f2322c6658037041a165c6f8d19d071908f61b2836706d208f411f801b252116b601c82090ade0df410f90e50eca1d7c3da871f071a49e42c586250b5a1d6a690cd211bee37c2954c43b0e9935ce1b383691aba35cc6b14df786ce0da46fb927b253e35ce6688d730072014411e8247043e091c2b7875f0e3e162c2f58d34a53f0d941b3836905b20b5c29e801b048949ee1b283671b724a146ae4df786ca0d9c6b192851ba537c61b283671c424a146b84d219a4236b46a5ce1b077e37c2690c36706d24a7c9518d211b7236cc930826100a2091c69e8d7b048a17ac298853d043a1d743af87850e3e162433286410862112422b8da3193a1834071803524f60c3c1654d21a54600e46909261048e3554110875f0e3e162c2f78df69a4300e495183b31a864a746a5859724c234842f58247252a088a6a5c3b31a864a943068d4a9a8700e49519261048e350a6a5cd4b254f091c9304d4b80724a8c1b3836900a2091429d821f0ebe1c7c2c585eb1a960f241e68d4f2506314a952c03906fa4a8c10787590ece49841238220a5470d9c1b4856b25430144122529f86ce0da466c8cdf19f633dc93080510ade091c66682450bd614f42c5880f253e0ecc671529f86fa083c94e8ccb0b2e1d6c3068ced06ce0da41e483cd19e23124226849900fa10b41d2801b0a76091294ec36506d24a6e2d4808704f1350e10f875f1a861c7c94cc5eb0b154a5e3b38220a52b20942c552938b2e1d6a889c25d2225437e38d90dea52314f416f48278aaa)) (q (ReplayFast.packedGroup 6 0x1aa2084c6f70d02042241ece2b1d920ed4763460b8c161a0c166483383f60c9c87e47dd84260844132479989fa1324314851314fe19b23b6c0ef24d91d8e02582348e9b17bc3f8825725291a7634784a68b8716841d14575841220e21acc53b04810cde2d483a485cf153c9558825043d056e09a848c829b056c0a681da85cb13bc0b884f8858705c4257429985da090a136c661245d09a611a82c30f061db2117c22f18ad08c6124821e845f158401c823d24ea316c63282e3049615e4025821f046e43143af4071886601c20b3c36506c6069c6684101808e04040b3822e830f0dbc14c866c82cf158401c8431251104061178431008e0b5c11e836506ce0d8c6ae8c5f193a00d406d823105c60b941738d7b04da0a346d982230eca1cec081810102f604d40b38db906ae18d41964167806a0b5c6ae80db18be0a0469282230eca1cec081810103be1d843c1876310361d743c28597186e08f4105835906d20d8c30482cd0c5a431c19a83370d3a09a40c38d3d02ce242c3a482490b860b02136c55b051a36ca118c23d257600d406d823d046215d2117c04705ae08f41178d5d18be3274140803501b63494136874d255a15d23b5c55f0c12087c16587850eb91d3695d823c8aeb15d43ae821f0a4a1484165876b046515d63b487850fb909b60238c5f0502349416b8d5d006a30dc11e820b06ca0d641b3836906c60b8c1738d7b04da1d346dc867712062cbc598863f0656032419b82c90d6a091c37e8db30cda156c2cb8833043e201c3ae85750eb51d3611e82811a4a082c14688391b6634f43ae859704921dcc3b4826f000e08d42bc8d9284db08f462f823185024aba117c04705ae08f401c856104da315c62180db045e1d3462d422f845e11042228c75190a1adc3bb422f85ae315c1178c4f01b6158401c837d047a0d941b3836916d22de459a82c9045a087c3ae8767046108be06d8799047a0d941b3836916d22de41178b348f33036c2b080390882111463a8c850f32316c40cc67722451e6611e874d85c6092c10f875d0ed21e141658529046e012c632426d8e9a09b464b8441088a35bc66f8d7684db1d343cc826d1032110465c48198e9a1e641368cb91c1a111466f8e2084db08f4126857104da2064659883d19be330241ec56100720df411e820b0c1210e410f8caf0eba1d6c2c9859b2506329a40cc23d0ae209342b08039087e10cc6608caf0c26206464d82e3043e1d743b4883d0465206633b9125079232ea136c23d049a158401c836706c6036c2208445043e1d743b287690e7609b40bd81a901fe385409a8d0f047a15c46c582e3199608ca136c23d049a158401c821f0ec220643ae87690ee61d9c1be826c973f078c5da426d847a15c4105828d173e388c6ac859705261d6413682c904652e7e1b2836319be0d5c7078d4f0d36165c93247998502323c22084451a56337c699474d8502158401c823d173e323c3a682811a46036c2b08039047a0a341118d2f0eba1d943b187850fae1cec40d810307660f241df8d291a561e646498d328f33182416582cd0c5a18ac17182e706da1a7433788370f312e7e5cf8d35047a0da41498b3484d30b2c16682e3066a061c5d68850845f09a42b0803906fa082c116822f21bd33b62b0803925112e7e2b0803906fa2e7a645c0e319152e7e1118b9f0eb9338e3b3822299bf0d941b181a919a31adc1ab4ccb8526353a649c1a90d6e13dc24784991bce03746b38c8b8c1a1052617d28f10112e7e11e820b06ca0d9c1b48b6916f22cd416492b4846308f4105836506d208c411787590e36164c0368278907b0a4c64947778cee18fa14cc7ab10790a5e3c6875882cf08f41ac82970532461a023c2d7008e3362038c491173d011e6688d1b19aa011c676860d1892338c1b2836319be322c0b3823d18920a046658ccd05260a3467b8559185e1a6c3bb8cfb00e218b266fc28d06ca0d8c0d1835724ea1b7c36b86bb105b11548fd404798921b7c1b286d706c6011c6458041034603ac1ab8115051a114422786ba808f312467180468eef0d941b18776808f0d941b1804719f61dde3bb816786ae06a414681668eef1adc35a816799e20f2467b40478c12157401b837d189230bc11e820b051a0a0467b8ccb199a165c1498071218e011c66f8758808f036c11e83590e7a1ddc3c6800d0206040413682cb02c2077c08f804680e3165c01b80db06fa08f41ac8829105a20bc3b987850e760034137826d0596040c0808167023e077c1e480478e4a1d240c3400d841601c4023800c99c7368c676843106ca0d8c6718cf103520d5c35b8cfb088a322c07590ac9b4710ec21c8c8b24ea33ea68dcc4919a208f4171836706d20a0459692711995338e2208c8b0082338a680c5330a8218ea671c1a3217d1c9e39387b68fbb08cc29482ca85af368c6ff8d0105ae31223abc4f708fa13d216bcd1b19da33641b2836706d20b5c90782d901b2008464586030a8209e4665828d19ee165c3ee837d047a082c3ab8cdf8af2337a3eec43b0fba105424783b321ea338a938c293199934069428d01050e3212680c36506ce0b5c16c854106d2008413c860301b24adc6ff823d24e249ec1438c5f189e314c1498445006e0d9c1b48363165a3404598527b850e310a938d271050e098c62d4e078ed208d26ffcda31bfe) (ReplayFast.packedGroup 6 0x15b62c9859518a2344a2b5c33f054d10be6cb842f18d20ed41e68dbf189e3742217c5070a16442c2178dbe8a5b15543a6452b84be498a022cd350ade14ac0228431088a10ec6ea8c8f1b8d011629580370a4201142b78571071a1ebc3c285290ad6344464682e105da359406d82ca8a5715bc02285210a52205c1428ce119ee2d6c01c8dc71baa10e48b9838d0b022b22231c5050a0e29dc53a84b90346292209cc1a509e101166488caf0ade360429085291b8e01146b78c99193604e46ea866722e634d209ccc910ade01146b78d811a6a32bc2b78dc71936326406e8c390ada1484294852b0a5a13ec1c68a830f5e1edc09c81370fae1cf420a84130206118c0b187e70eaa029c6504ca784b2087a650c5050a162e545cb8453097234ba64dc43b1a69326601b8d34992b097c8a74c9183aa1b8c17e85710ade34442b586e703b2014412287b91996359c69a842f8752370a022c1550ade03dc0228ce104e231a4648842f1b7234d4283850b0766442c6b34c9181ee0114670856f1b02148429486d50a0a14243718dd50cf6199c24684311a6a00e48b94c8d84c2453a63ac28502ae0a140748c750082068c0864c7584e237725adc67716b5114614282711bba114424581a3219111466b98284885f182c21784510cca155469a8d4104ae30962c6890b902a1d9c10e4451885e199414282710c16141c485928d184a095c12c8cdf1aa2141c946867708a2141c6c48d8308ae01c2612c0390aaa087c3af871f0b1a359c66f83b11a5d2d6e0ab8b5a885f10bc1424b5b88ae4542217c457085d11462288c74850b205c138860b188e32346128cbf050a1554650803916b61edc3b387f119292d6e283928d19520e341d88431193632da142c271188e309465f860b102e32846468039198a2d6c283928d19521554142838d076210c45da8cb6850b141c9468ca9070215541048d6f0f5e0a143ad4c598aaa095c95242858b360a146484c518a0e142c03e83a6984b09c46238ca10a0e142c1d9910b1951205e143881696b7142428386070c1232c46328c98808b011440b81a50a0a141c27884550089205e0228271188e115465346dd834e47ea34fc00521c518d60aa8d0e8b6708342a79292808b09c430586dd0daa0a246f380450d361aec8c9827b050e091c1a6835518a2320c62a8d290b2e153c2f58c590b66205c3b4863518ba1a7c12f8c4c8d3f15c414982e3046518d60ab8634808b379c1448271184a0114143860b0dce076436a85050a0e31e4641869f1912159c13d91130f7231442fc8c55189a0a4c2f58b5b096e2d7a022c60b0dce07640ea86d50dc6011417f828718f2320c62e8c4d0d3e32243b8827b18b21ee462885f918aa0b8c14985eb168901166fa91790ace115c321853d0c2a122c02286eb0dce07640ea86e30226006c86d827b0f7137d66fa8287191137d6707869f1c09309614482710c161b9c36a85f91bfe30946fa8e0f850e31e2612c5071c1e30926facdff1bea383e2f58e05850e320a6fac5051be937fe1438c549beb12d46144de784e20a1c6234ddd9216318a645c449191d09c66458c4f04e134c62268c8e84e334c41384dc98ea62032698c3cd078e3682652c4550cca10be0aa915084e3182c13885531b6d09c63058c8b197e10bc7028ccb1a6236e4283850b073e164c6db803304e21ebc1c683cb087232947094271841a09c26dcc56f1ba135d6010810c84e30e0c3b9875b04e2183430383331aea34a47134db181d204326d1c0310fe1329622c8e269917368c6528ca71915368e64584551949362e01e9153022513ce30682e3059511660d385050a0e11642794d7b889e31d2670c56f19c135de0f8870323520dca652cca9194a32b41eb8cad0116182c37381d90daa0724285929f192935be2b78ca49acf15bc6df4d5d8e7e050a69ac56f1b2d34ce12b8d409a5f15bc6e44c8b991634bc1da8daa9a5f0ee46454d2ba37617d2645cddb07963672248c491191534a630a8d2381d20b7268dc263223532ee283850b221531fe28285070d6613d23f6c04b0af20e42305cdb118fe37741d48df4892b29fc33742cd8a0e434c316817b19750036304873d0aba0df43fa80db0c5a18ac0ef81630c160b3416584c5092a047c3f687f30f221e743aa9231001a0db23a3c5050a1213ec283850b182a2ff4092923b014e1f943a34d0f88aa454267dc317219933de2258c7499e3141428381a909e1326e282850719353346359845319a1337e35985050a0e1164277442f8a12141c28583a1073e00842a0842e99a3141428384ee9997141c28580870b520e9a279c6b709e5330635b84f499771a6c27a4a9587fa2a52054c6bf0a29029e05380a90e3532ce2e280a5230d32be284850718c918d608886dd03aa1b54371828922661aec07485670c6a0d44889830106590a76055829c994f141c28281a709e131fe283850b2216313c63f83cd1c3d327614982349217242c63f4c9b8d6613ba63ac5090a0e31d264bc43918e5324e2188445087632246398c8f8c26453263ac0eb085131961c3910e98b7159488d490b92160a24625825718a9242e62d855312161edc3b38289043e312a62dc0390512312a485cc4f121631e45da843108aa0e3401b8c46989f141c2858c438b420e7a5dac5050a0e1ae4277490b87620f2c63649038dea)))) (q (q (q (ReplayFast.packedGroup 6 0xd4173400d801a14ac0058d3319b9002e005818100b6010c09c800b0aa605fc01b80dd071a1edc39e8767043e056a0c0c271050a11446418459079231e2021c00d0a56010c12c81390016154c6258271005e05fc06e838d0f6e1cf40adc1030a0a141c0bd8cc10301010e0e8867702b6091c021815d0661010e006815b048e074433b825d22462d6c14280370aa605fc1c687b70e7a1ebc09c80dd00160a6418d80430392095c62a927d1aa10726123800d085e0dfc02281d90392141c2858c4b19a633cc107860d07721d6c67280510b26035c1d3801100d5010e12e86eb0dce07640ea86e30086003c13d83510f7244ac29e90da853319dc123815d065d0606625818119e5097630a82ed05b60b6400d852e83a30034166815b04ae34ea0adc00b0aa6056c01c81d118ba09c40bf838d0f6e1d9c6d18d3a83a3056c01c855316b60a140bf929082b7002c006815b0a56312a0adc00d059a01142a98271005e05fc1c687b10e3e162c005800d00b603dc28281c903a2142c130874708a633ac67981ab03022aa41fb8aae8273002c2a98c8b001a31cc138802f02fe0e343db87670272368c6a641398a5633ba005c42f001604e401b855302fe0e343d8871f19160034022815b0a5633bc62c8dea82b7322c6a641398aa614142848817050a33dc5ad845719de362412c815a801710bc005805b02720a142288b5b19f2364412c825c8273016c0058393053204e467c429980b60a642058cd119e5102e283928d0762339214cc507251a002c02d8393006e154c0bf838d0f6e1cf43d787d701ba003412b8259020605ec63f8d451aa234ec24882991a6d0e4e1468553006e05fc1c687b70ece087c67c425d8aa61414284828508a2115c67c815b8b5e19940aa848c8273095c6ab405b8a560032021c5670271002e006800b00b6159c021813984ba08a202dc00b16b60a1401b855302fe0e343d8871f0f6e1d9c39e80dd0cee022c2d586e70daa17e42828507020604e402d858517662edc37d9232827301140ad400b801a002c1c9825904b604e21c9c00d1a76095c166c52b19ad04e62958cce801710bc2a980450016205c0bf8037071a1ec438f858b255617ac6a4400b885e154c022800b02720a1401b838d0f6e1ec43b3871f02b7162c2f5821f199d04e62a98cc702b60f2409c415b8aa60e343d8871f255633aa005c42f02fe10cc142800b027300e46798155034a4322005c4330862154c1bf80450a0e056c09c8005059a1d6c0058393081224d2166c5090a0e102c2068ba882731414283875d043e04e4679415b8aa6164c2ca8c5119ca376c65285ae801b10bc1bf804503aa1b8c0068271102e0a146268cc919ee08242aa8d1502b60b345ad8d0905fe09643b88d050c1a34343c48451043e34743ae856d0eb50b3668f84391a19056e006828504e2313440b8cc919ee34542aa8209085e0dfc02284631a3e056c3038135059a34343c49173071a19943d78d0f0fae1d6c68b85930ada314468e8d1318ea124468242cd88c6347c006881719921554166842e88c700341428817199215545ad8d0904b234343c4929082b700341428271189a205c6648555085e347c0ad82cd9a12096433385af1a19056e0ab8a7302ae11542318d16801b05fc3fa8d0d0aa62a0c0068d1f02b605fc2178d0d0f12154c1c687b10e3e0754371813522a2199433b92791a120bfc1858b68801b056c0bf8d0d0f12154c1c687b31036003468a87f50c0e2a0c31581350e99056e0bf8d0d0f12154c1c687b310361edc39e800d1a2a056c68b84531a3e181c28282cc82b73434283850b0762344c627910b1a3a0f3c626400d9a1a14243fa817f085e0dfc28285530f120034647914d1a3e180c8b98a830cca056a006c38d0f66206c3db873d0f5e1e142848507070e443c682820f080e1fd461884fb088e112468b8d1f0c1200323fac5090a0e037406d8d1518ca34123c4c0370072205c664456b841220e488b88468533014413082ed053214f416c852f85da1bac0ec856a82ff10c42978c8f02fe00d42aa842f008a1414284850b0f1210ec3a38d8904b2087c2d7875f0cca1c7c246858b00d237ac3f3c3fd07e62c523c4c4310a5e323c0bf80350aaa01140ea86e31a1a369c21b8dab0e8e35f412c821f0ebe1c7c3fa86650fce0bf42c58da10c2a17a43c447f58ebe1c7c2aa80450b191f9e02880450a0a142424680690b16368412185e90a7a1e266738db68e8f1414284867702ba1232297c17f006a10c428485070a5e34346de843d1b4e0e1c8878429229a358406c853d0e8e32341708d330ed51d1e6de86d50dc619ec6c78d7c8a5f05fc2aa8209086203dc217837f008a141428485070a1611142208e0b1c32347c1c3910f085245346bc80d90042006c29e86030a820e9c6f2852f05960b8412182470b5e1994034848c8a5f1e242978595176a389a0bfc17f0e8e1f9c66e844519fd1f9e21880f70a12141c3f38a75088a382c3fa8d1e94eb10c428485071a1a369c3fac25d085249bc8a647e78862075428486e30a0e1fd468687e71b4d1fd621880f703aa14243718507088a382c68f87e7870e443c8a682fd0a7a32523a3c17f0862323c677852b1a2905fe21d843d19ba34342958dbc82fb00841d3400d8fea45cc541862d059605f40bf800d09a21d1a3a6c66522a1) (ReplayFast.packedGroup 6 0x453e37e836ea2671124255512b81d6043a892c5b1214d44661c98c8c883b10742574e45870a391488bc0b307d11076256841d09f1444e0b08944a21f0d2c6914a4b83e207940f58a4aa213169413c4b7d82c605845be45e38a62178a86fcef51e020ecc77250dd924e032418a8898959f2a240ef8ace8ad3089c2b450db842a08441474bd597aa0ff41f98bd28bc714cc2f14e458a7e3912863c6e90db61b9c36990c6a1b3168c1d150d38c2a44aa867c6e90dce433603c807703b5432e0ae90fc93cf0ffc1f889e6a18f452c12250c381d6043216ac029004e0b548ad50bd92f60fc44b950bb8042043a85bc629158142b618a84cf0f113c2e0e18f0a9b730c547a14bb389fa2ecc21744b98972058c8674d35861e2cb24a2c4d11a6a25125d4c0fd09aa2ea241ace071b7220d278fc6f103be03f43148f1e8837138c20d50ab89a2433a7dcc8a1061e253224acd730c9612527dac2150426085c90d47938f2648fa7c7c22d247d1e4e3c9922c9e9f07bc1fc85169c17140c19c86891c1506d60ef81b506dd3d0e07e81e909ae21440dac7a50f521d0c3a881b49e3f047c3268d629e3b0584392412d85fa0bec09682409e17074c06b4ec98db61b8475dc2d11c4f389c1804e458a86178a713c1cb06891e660f587989c4703f46b14e1f8082043270cc213042e0bea70ac1df232e1fec3fc87430d1a06d60da813e9c1f1a0c42186a29c171fac40542d98bba0b62703c6f10c5219b2098c1311c0e09b220dc41b0a55379e41b8de70c4248aa703c61d06013816020810e9bff085c1c3861d0a95210618c91b3047221026f3c651024a1b6c37087e50f22379a529c1eb01fa462c5294df5842a084c5c14de788c2470c20382c70c3d375637a8dd49bbb1a0c31486a29bab133428747cd86721f3441f4dd181fa2aca6b7c1eb023e35ba626cc4d1091371e3148af49b7f18a459a4dbda17a1a926d3c447095d36466c88da69b7320ac6794da79eb209247cd4d9184ae094478e4cf38de218a46794d8f85263ed24eec4e523dd276e4ee83f113b5358e6b1866c9b13058434191de9b03193492e4d7d87ea2cca6bcc3ff07ea2d4a6b9c6fb0a2d35be8c585109acf04c41804d65895a12bc22384f8920742f44814c4d906e31326b0c4cf011e3a526abcac701fa2e8a6a8c11f2301352611c82649a770c7433d4d35a212465a699ce970cce3a6a41dc6d30dc20c9433d4745823e1be4914922d0bde1d1441d866e9a5f1bd4264919681971ccc0654d1fa1ba050a634c31518d1347633392249a2f0c243374d1581ee116a174c11f05d1344e25684a702ea451a688c6fb1a1f07ac3ca4d0d899e4742684c2390659341626e84ac99ff15bc4134cf78f8204ca679c4d30d5133be381918299c303c40ed4cdfa196050a66bc143219619b2669c80f0ed206b2668c3530c7d333e22a8c548ec700e410f43419c0e1d720d7d0bb019506b62bc8762831703c41a041898f021d7c10f4145831206b40c54141828a06bc0a041b5836a0612665c47d0c7d33265cc8a0f07f22eda662c25b049e3c7a660c0c913920c3c4ff4cbf81922dbc1878a78996f2c5c1f88b2699632da47a383c11c893286268878897ab2f9c1f88bd4993705e41a24b9b97363d4c7a383b11ebd32665ed8c391825325e180832e86830d0416e4c95a12e17ac84c4c8f8bd64132646cc8f1919324677584631e25323e2f785ed1e21323678085eb1dfd322e37d81eb0a2d31fe1f88c688e4f1c9c423476f823e460a11ad0c304691c763b7871d21c531d633b856890531224243832c814f029c4144c738de247348864c6983d2306a62ac1a7022131468c58516989b19343364c3983e2306a618c7c102191e268b190ed0f11306e38191c10f112ed60ff90fc97671a248d04ba983be485a337c64d0cdd2e6e5cd8f43076e3cfa5cdc3b307923d3a53fca7f0a2d2e0e05882a296d30efc1e38e3c96b73d041e68e40962b04848c140db81b6016a3b6cc8b0ed92b261c08eba94f707ac53d418383d6060a39bc2b70e6d2aa62a390d894eb1544954422f85ae08ba3ccc6f10f3129661fc92128b5f154c2d7494583ca48f249ac401173522a60f691f0885f079421742cd83de0b32453c035043d211e2a9917a907f02ac4a2433982d20ce2289c4fd0a2520e61b090aa8cb71c5487e44238cb6108a419c1f9243d207e0f1881e8e8307943a047f5841a211a3d6c363107d1e2638187ac8ee3141c85b475b9f720a4c7cd474d8382073406b47478ade15c47c746eb80de165c13746e389320e92315c4b322c515b601e815502250ba632682e88a5f137c09e43e38a2a48441f1452b82e212aa25fc6e10db6187c8ad44918396070c0d543df814a0fe41ef4463887e111478544598ae208d2117c22f18bd114628580b303b510be25c9196881b229c454854a881713f42808c1a87272af45c480fd14dd0b9e20484bf1e090b662ec854a859b0adc0518403233e446214cc70314b10a1630a863a84bb141c90141d98e2220ca0eac20101ad07460af81cd23b907260f191bc8303325c631415b8df648aa02dc6090595003637d81eb170648ea005c00b001a36dc02d84508273185431e405b8016016c66e8035008a36842968d40801b002c6d0800b0a0e142c006827118c60eb48858d9c80874a5c40a400d8016016c66e842f001a)) (q (ReplayFast.packedGroup 6 0xb441a281c102f20a8233fc2c50cdf2e4c1598b40867717ec3a242e9872e3a1a162c0c900e61d1403382c5058e280c5e3835710e621bc0ef88510f4a36e437885d30ba2152c41b87e5140e11ac5048de723760b444ff42c7a3261d12162c06714250a8623e8a8c830711f427b416b94662d541598bd681c32d8c523407380e629dc0398ac50e8a271403980e1177617545a980c903ce2e5c28186f10da61b8459d836102d60c6487e834703862dfc17e81610d060b1c877833b0f3606fc090826d175505ae2e08b6d023e0d1c8a840e180e6019c5064073938a01cc0658a7d07fe29243a091cd068e29b2065c067139101ce4e282a10192032c1ff87450baa060c0f58d730fee1bec27e85c115662afc1b080a314b2038455c830f00e5038636985c10dc20c6487e834703862aec17e925d21de192c1368ac280e722fc45d81eb1ae61fec41b87910fee1bec27e8ab91b02193408f8d0f05d219bc19988070cda1c942b8860901c21a0433f862700e605ac3ac418383d635cc3fb87970df61b4c3a286db0b821b8416280a514b20e549148795063243f41a381c10386474417e8361058e43bc922826d095e2dec5be81828f2b47341a38b64858b17548e6834716ed032e15083ff1596032415089c50e8a1bec36985d50dc22e745a080a506c2032c181830f21fa2dcc1a381c3170a0bf40b090ef030609b45d740cb83d6023c06542a1938a019c0648a1313b21d142f2836b048e0b143bf80050ee607ac27e85d500ce1b8450c87f705420c0c66089ef140a0d1c0558d8914010a862ea89ef140a0fc405581eb0df628643fb87cb0ef2134427e85c10dc238041f0922721c61e5415089ff225a0c646c449dba1de09b24e2c0670e8a17544e289db2425277e025823693b7019c3a285d5138a03244ed8abd0e8a175436d8067138a170406489db17261bec5258a19170e470c52c8395072e2e2c0bc8d6493b70ffc8d449c5941a2f1c52589db139627144eb89cd10a21ea43ff83f10e81276e501870306de1ea43ff89df18d228d450c89da9443048466f922a8e8b1d141a78a6500ce28843a2c0670da61b843a28b4b063243f41bc834706a207740e182fd058e2d845478ab3056e2b1a547c0c9151e2efc5db8c7317012a3e15b8b4116a22a3c5974b6193b203245008a13141a2a3e92290f114312a2e26b91e294331bc4886474580ce2d2c1a383510e8a03245b08a1916de0adc5964a1995162b1c59e8b81177e0584547874914312a2e15b8ab3056e0c3c5a08f1f056e2cd4545847d16a12a2e2018a8a8e8b27244ff8745141d29062d886a48e8b03246608a410e8a11f45064a8f8f1e1e5c918829306d92a2e0f78d730fee13f48ee8b6f158e2cf45c0835f023e028c78e49f1951627c2534ca6905662a3a90dc4c10f9947be26f91eea42f222448b82b312f5484e5c6920f85662cea8ddd23b2456101c31084be96a702940518b52a2f300ec04e420397de080a608c4d90986135460850cf8de2469250ac4bb1c15080e03386d304060c8c50a91ba8407080c1a78a650406019c510c34f1441431e19690c69a4f349c8bc8bda8407019c50a90cf241e080c5a8520f94ca433a8bcc2b316ad433e8bc8067142a2834101c3790632080c01d8471219d480e50f8a3b056a27d28f8c59d0b7d360655c8d81157528d61f88a34a3bf07bc6b951a9a352306a8e8cab30fa62cba8e1cabd239a2dd250acbef0da628541918a652385306e0f78c1aa387285403386d30646288250ac0c90116019c3698b4b069e474487e834706a2077450a91c281971bec28b92250ffa06ec06551d196964744181831916c203241ff91dd24522dba8eec2b70e8a2cb28e8cb4b00ce03244e491d107fa283a8e8c319245227fa8e5c5bd0a9545e60338a20a18f099402890c6968720ac3504a8b96860afc5455113a2f200aa4efc50d1452291c4ef81f10e0621443d487ff244214525f7c28d0bf506be0d7851496c72d8c1598bee942b1bec50a8bbf1702444c5634a15856e100c5598b2f142a2d028e1c6fb13b228048898a12a377122451f44958df612528d9d2bf1c3d46a618a82b314b5468607a842c978f0324501831513912d0e5a18bc6975b2eb48a74a1989b2494a50ac4d1239527c650a89f114312d0e15b8b429c031bd41f14d0789d204f25f6c1c10a3d2f8e45082b311292d8653c8b59856e296a5a8cb3b056e2eda5a5c067168b29945104a8d89ee147a545c2b3168927c615a89f0944328844f74a659a0e0afc15b8b30948b2724520c9ff13b2281c78f8a128ad70a4c2b541458ea20512510ca0f056a280a4fbca41144227da51fca45147d290652082b705662f8a522ca45057e2992520cb4b057e2d6251fd1a91481288651082b5147d299e54682b314cd29165f382b316bd27f652289fd17da0acc5b049fd93fa2d42522d1a11489274e4e98e0113960ad44e34a65856e2d324e9ca8b13a60acc53251a993f20ad451251a193fa28a2867d2bf1486027409990cea33f0054011809c9487003c94549df9486291c26889dea32716e42fd518b9f720c2444d495d93020c1c4ae5187809609a26dec4d11b7946062b185bea2f31ba437380ed19c145465628b3b17762e5c5b6915116fd45ce8198e6f079a406a884c2fd04c20c02041c083221145460ef836102c21a0c3268503185d) (ReplayFast.packedGroup 6 0xacc5874b4b9a4e480a572cb4b16a209641298f1493c32b9415f82b513c12b9657282b713c92d8e49382bf12812d8692d802b017201441544b5f849209547bf42ab84260aaa523c1ed148d1ce60f6837081ff1ce407f4b5d8c26109a5abcfdd1fee11047654a6594ca3f8480384451d9d2d2e7e98b4b1e49178e0f885e28a2712c42894ab1853a250c3e8877c8017002c3054aa38e1a17fa391c723043506de0db83e0917f2a8c55882b5154d22ee45f88ba96ab11146764b53849e096c7cd4935856e24d23f1c4b30fc5286e2b08a1a938b06944e247e58b561f924eec68f1a0904c633081308be3173c2f8441b8d22106a211c68f13b904ae095842296a33dcc1258f2e969709347b54abda2022af41df83c7075a39d25a3cb4716960efc1e38e66969739ac1e69014968f40ac80e83c11ce12aee2f083851576436259cc3ad20252cce1e583bd1cd52b3e1de83ab1fb52b2e4d589b30812268255fc5a3073d2af655e83af0782410a55ece7d07523a3a55dc0230bb529866c88a6094e329c45ea4a8d9e5633b47ee4a7194e2299a4aec95d151909060288240953f0ec47434a8f9c820ea471f4a8da14210ec7894a83a23a09024aec439088a25741268f0692bb10e42228eac8be725742f9900294ff39841268e4694e30aec4ca83f1137129a61e283cb1fb9299e3f38cb694cb299476a843f1d8d299622184411fcd298e15682bb16ad29867958ff9049a3dc252fc313153d15ee68985c30042451c8b5423f8af608fa20ec41d06e522fe45f82ad05762d7a52ec59b22ea1fd22d2c6ff0b4922ee45d8b0c8cff19fc1b94a4d84da12320dac0fd036910768e7841c948f478433fd1cf0cfd29168b585c2946b1ba437380ef228d28ce5738b0b056a2c72515c55d1ec528a676b8edf08723b6a511c0dd08762a0a50dc5590aa63d824ebc3a9077e3d4a4eac5550ab6158482d49cf87523e5a120c57b048127367ad83b31e99272e1268039104d271e303913a8417082c222843b205d082e80f843d202d01d6025820b00ea46624e2c041089e44aa4aed003087a11147ef48ef8c0e18b245fcbe705622d3245dcb27056a2ba2459c8f111ea23b48b388b68bb3176487a9116913f085c8894893806e111489d48638c3a46823f2c55922211eb61d683bf1fb50cee19d8a4b159d0a863a282a08f2b3c1421c8ee886e71c041b947599cc2199c7324745a3160c547dc467f8e0217d22f9d0ff1d99178e8e090e88b4b34ac288452f83e2108638191d8883b1c042f9433b949607a40f18a4c8407130410142c782ea1072162c579230d0a864ae88b28307178c8f8407380d201ca0b5c5630271056e1da902081c31bec53f815a8107283450989d91942280a03fc6e90dce169413c808300fe076a061c1ef0185032e31484c9241901ce15080730e8a060c1aa834f0baa038429780cb17262e1c1fa816b166103ce89c80f311de0f3c1e5904282d72dd490d8b8a81c30a84039874503060d542ea85d105660cec683852f073e18fc0708b411b7e2ccc6be8b39072e41ea070c0730e8a060c09e84b10a5e16ac15082b306aa0d3c2ea806701c205ac5ae80cb04062d1a150c0730e8a060c1aa834f0baa019c1508a2b143a28a4378833b0b5604f4683852f0962287c51186290d021a84425879f0672032c50d42a180e61d140c183550baa019c19d85ab027a14bc258834b142628145058a0104071bdc19c91ed0d49060e039834f0e8a17542e985d10db60cec2dd85b904060a845348a6703062f8c37882c7113e2974544854b03de0ffc26685150fee1f2c41f8943150e0e5416242c7869e060c0528a670de22f8c36d85c1056607b44498a631af2152c26685150fee1f2c1f08395072e0b1453042a1840601cc1a792130542080c0f38745067616ec2d58073069e175436d85c107fe032437d8d730fee1fe43e5882b01962e4c5c38b3116ea2964266883f0d060e545c586a102e212b431484e317110a861018073069e484c10187450baa0acc6bc82a10191080e3a2833b0b7216ec039834f0baa174c2e880670db6080c4eb89cb13a221944e389d5139a218c26686f103e20fc42a585150fee1f2c4a1883f072a273c162c2c30836108424642a1862a306a101c073069e1d142ea8067178e28345028c7f1405032e1a5807380e61b0c3a240c3811e3432039c7450baa170403980c301960a8491183470192296c1b08a49040629f2150ca5b056629ba101c6f114e229ac536850309b2193434181611b92494a0c1ca5f05662a12065c0cb018701cc3a2818324461eb418180c30192080c37885fb08fa16ac90090b709621aa46268ab884072b2c061c7450baa060c03982030192030c37881e70f5a0c0c1a392230bf611c423e85ab240212c415086291e3e03f46c28b6a854348545bc40c38f5a0c0c1a39223173a2e145b98503023e11f406180fd174d080e3a2807303061eb4181922300ce032423e8a448307019c0c189d9157a0acc55941838e8a175410180c9058a19fc1508183170e023c26c83f51a66448474a41838e8a0cec16382a1019219fc37882c503be01cc2ea85d30ba2080c36d85ab170e249c492854b011e13641fa8e6b1d2a46941968b7505a2060c1418344830705e40c142a1858a01cc3a282b3232617ec1ab82830512431c48089050ba6174436d86d30a96))) (q (q (ReplayFast.packedGroup 6 0x2f3220cc4fd081613fc08b86d10da6083c309850107363052205c1170d9e1b4c1078613081612ac0e683ec8817045c10786af0cea4482202c08f173d0e6e43183ec822f083c1cd845309e6045c27e8ba0873713fc27984fd080a0e6c08b846d181d10163de839b080a07341f28c3f0db211942554405880a1b6c1f64405986613ec107839b080a30b4279811709fa1d84205899c880b184c25581cb039e10145c5440b8736106425581cb080a0fb21cdc4f3022e083c28084fd1352269c603839b183a18cc31c82d907da13f428084f3022e301c107839b183a13fc60a840b0d1e0734899439b89e6102c89484fd0a0230642008a3d0d3613fc60a820f222e0e6c8c08c328817083c279811709fa140460384ff182a1384271840b15b2307425886210d8e06e436086a310961d4492991431479102e279850109fa045c60384ff182a138460e820f0962269c4d486210d8e1b0460c85b108021a8451e8849016620dc365839b00ce2c8c20e840b0c6218dc5be82d91a162a2a20ec6c90d82140427e85850cd610741818bb517c113ce1078a9b08a611c454d84b1022e083c31086c90d8e13fc3608501180a137460684f3181216c420086a1146e21242448487106e2a5c605866d062e019c58c44f3841e17542fb8501022e11c427f8c051536137427d8adb0c22184c3078b8b039e12bc24384f315152b6e2ea85f7090e18ea279c20f0c7613ec6e285d5171630dc27983c101ee30ac1458100953711c492781171536140423e8a369537045c280840108fa306c6044a9989fe14045ef83151531285e1848849106e381a4e8c3c7078236d22c3c6110c2614aa08bc587022e1994218863f041d161e10786b70d6a30ca08bc587022e140427e8baa822f161c08b820e8fab47e49294117891213fc2808487182e2a6c4198adb09aa03f43ea84dd0a3e32d40e08d43022d1f562808adb1536188436381b903661b0426b8c1e8b0f1f542c345f78ac617da3eac471186a1f5461f84650faa30d461f86570cc21b640eb84fb041e2e2c05981cd086212ac6738479041e188436481b3037a1b0427e85f7184e2f3c2008a17187a27425e7cbcf187a2a7261fc1d703a613ec3768469094a0f9a3eac6e1186a074c234820f0c260e1c1f280b308e2175427e8c6b0fa930d623b8c350b0e30b4218820f07d20fb461f85390a92190261fc20f187e101430984990ec230ca61fc68f041e072c23386b7095530d6218820f08ee18fa619cc3318692c9e4f58401164d30f61878cd6951713ec6198a8b0dda127c61acd2b1b512a2e61b83bf187d1b2e1f58c6718d617548f886ca89af135c8fc8a8a98670ef41e18db4985b17741f644f38c26185430184ff0a0208f461e8c33185a038c20b92750fbe30d43c684f28ec30e142b1876098d7083c2b18c670d97377c1d48db4883b1b2c0d983130839319e1d683bf1b3531160ba802a883b0aec20e4bed87ce0fa4370886383a611a23eac2d9136e100444347bf8d1e12ba3dec3e707d21b6c8ea472182f247da34ac70909ba2fb44ee46918d221a542a545938a0213f4281848717f1161e27f84fd08e22ec2250c085074910163708468841f083c20283bf078231f41468e1c889f0054013810e887b004485d44059b5e083e22783bf041e0f0c6d4420f889e0efc6ca844f0bd20eb425083bf0aa2140c27e837f0ade341c3df87bd000a1e1c39087d5101e10142c383c70182083c6d28d9b18c201f421e420f8aa2111c6cd8c6109324a0c4318d130b26357c312820f10091d862d0854a889f1d841e08761188a128422784391a1a1f643c38d071b9d113e22783a91bbd113e1de83951c06384468784990a82113c6938cbc988b12841e083bd051a0ea463585a118ee311463884391a1a319c3ec4c4589321b8c00880210102021461584fb088e344c214844508ce31140ed81511985319e63387871a0d31ae14683c118d51d866da828d18c234fc3b0828919b5327e07481128ec3140c27e85ef1b46031c3b0443d8352343404e843d0082327a695c3bf1c21349e22284471a2713fc28084fd180a11c4607444f889e4562687ce111902377c9418e029a1b13fc2808607081d33f603e802a9987066c8954c8781d615b24e2c155138912862508cc309fe14046dd803707820ef41df83a9190e385c7128de30b424a0c70480dd0876104439087b3071a15841458cfc9a0f140c28092869883096445344a19b7612841e08c86894300f462084fb077a0efc1d48e171c4a378c0d2928d0b4201f488384a1013a02cc06a90d50f82387a3b0c4050faa1d82682c60d059508c62b0823099f7446c298918c94bb083452e4cdf8ac635c265bc4dd240131fe2da91f498e7079c67d4c4d8bae2a8a19bc087066d306e38985d50a3e07141f64be78e2a46425f1c949125e2f5e31480c8816b180405a83a2975f186430b86ec8f07170c30080b5816a1ee2038ce911d4239fc0388e9c8583368c12b87610f060b020c4c18905812e762d590e09717184430786ec88ff18f423f8642970b02ac8d84aeba3ae1c4c8978aea96fb1954329854a96f716dc8e54b778502475a5bac239235609fc132474b83da1d2a100c2010e2e43f23a5c74b019d0dce15f837296d71c445da4b518dfe07bc2018516961f0c548744425884a12ba575c0b103a927864f08aeb13da) (ReplayFast.packedGroup 6 0x70c8814b5b96d22d6a5fcc1ff22052fde10589f490c71c544314bf386362c0a5f8c15d15252f868278f030876423254ace1b079a31ea3a7c4d103ca1d3a549ca93198a2a524fdcbe1049227ea5f0ce5104ae38da252c4a508b523b65f08af091bf23dc46f82b511d92f8657e82b515c52f7e2ce859f0dd92f6e57889e305662b8a5e7c5311ba509be5e7826e97a7158c309864284df2e3c1378a0e979f2f3c50182bd15e12f3e15d82bf13c52f3636890fc830f158c30981869797355c53c409382de07d40ed80d7012642e2517c3fd08020fcc5174bb997723d1c1d48f5297730efc1d68f3e97632d2482d4b5fa41243645af4bab8a66352a5c5c6510242347c8f94b6f876640825afc6010549286e5b78a79060e2e3a4ead09f077e42222f6c9d514363d1c2a78f448b2f2edc1ff8a0e88b311642f78c8e88b3412c2f6905a84df0ae457e40c7a02a031c73340078526165c22c800704dd2d3e1e38e4a8c6f18dc7518637169e3a5a5a4c3bf16912d3e31b83bf1cf52c6601e8b1896930eb48204b238cb20c0258cc15302252b6e24c84f494c7298c5a482b117b527d64fa82af055a287a4facb49057227d256cc2c709e92b5656a8f1904a23d1256ac25704923e22569cad304ae09247ca4ad39ea2094478d4a9d87ea2f4a13bc54104ed27ee1288e4290a7214c4fd82af055a289a4fdc9fb05722d3a54dc0b3015a0e8a54cd029078239ba54bce3b07823ce254aca931e2e094479d4a9384ae2d7a548c2511ef92a2e04b843c9483175c0394a3d8da21b842ff4a3784aa28ae2b08cc693a31acc8c047818242347c9244775861a2d9a375c401243119863308d6684ef09dc86845898f724632119c2510bd615c42a786eb05261dd4862871f0f0208cc2c4830925650d661d289d106b128a62d3849f0749274619b9189074110b624c842c8e6f07840478736934f0c1c15a867e9207276c86b46eb85261baa431c1fb21951fd6218811114c9125e29a85be83630e5c34481690672125c3f781b10f9e0f823f8c35f023e1d523edc7db153a0fcc54947db87e22a523dec6f702c613145cf4761896a0e5c24b47418cba1b1a24bc5151772125a396c3b30fb51c3e1fc874081870ffc06147078de62902365c715176908fe11f85fe8937126c213420b841628a231cc6391d4a39fc1df8e9a8d933f9c73283c11ff91b1e19882fe8d83161c55e46af878a0f0c73e46ad81c63412335c66b235a3d32335c3af07823cfa31cc63907820f3484c4639a0be0f1c82746378c6e0f041e690948c6f416c1e3904a8c671b8412082fe8c6316841d24473855a11ca117c22f189118ae67b81da82b7056c7338e6b075239a20adc15b202a0ebc809415b8782056a279c3bf09e518462c990da8c1f15842aa901a8ab315642a9855d215117de2a98a2a84470f041e68f5a812300c4111872d0121164e2a285390b7d161e2a185370b7d0aae10a82aa8af70da438985d70dd9149e1b3812919c2148e32c82fc800334f42938523000236cc37486d706d236b42fc85eb1679149e1408c5f06d20d9494d8d9900020eec6d9400180020a3462f40019a7a08f46d682510506148c69285271b321fd43ba8773051243143ae8cd900021fc2293cd3d047a36b4128929d1a4a148c1448cd900620d040258d928a4708f41498d2489e729441e083bd1d3d12f6090922c88e70c141168f6a883b36ac20e85070a16442c6f783a91bb510766d58c79076a376c1e68c4f1c25106637a8902882b181c20a434180de0d042918521046b08d41374341843e0d043ae85270ee609ba1a0c341043d0dce26881e524190a165a890ed06e5083e259862b177223e20dec4bd11f106e60e190fc836707948ed41178a0606cc08b84ff037a14042388bf6836706f423e841d037a083c0d987c90c7d06ce20c81bd022e083c0d987090d1e147c0e084ab0c2630cc238857a836706f408b820f0c421b1c28181b903661b042808284883b06f408b84730b2510660de8117041e18843638503037206cc360850109b6137c26e828588e212245fd8ad317e2135c54841bd822e140c27e850117f211dc28084fd0a06045c5fc828515aa107410786c9036606f43608c0109e62fcc20c86210c2a11e454985871c4513ce08b850309fa14042368bf882ef05dc62244e5807633f220cc50109fa140c5fc846d08ee1902142c50309fa045c27f8bfd09e6139460184e3096210742808bf9041e188436486c70d8211dc23c863b18020a1454985410c22184c161910708321a8442488370cda161e181830f21ae2f2a20cc3c7083113ce10781170a0613fc27e8bfd0b0e05c420e8991131e30cc279853b0d6a460431e8585a2b62a8a279c6910ec212b220ecc6b041e158c2998117220e1074107856313a110766408419877e3182205d1610d45061e38687070c75045e10781170cea061c20584531866158c356863c8817083c08b8675030e102c383863b0ac617ea205c20f022e19d420586af22410e6e1cd848c8817102c08b820f23fe30cc2b186ad1a15102e27f84fd1762102c08b87090cca332c107440b822e102c27f850109fa30543878c16881711c408b820f09fe13f433a8c20830f045c36986d1041e188430a861308161064387871707361b4436484ff03661b042808bdf182e061c28084ff17be0c0c54c83090c9e)) (q (ReplayFast.packedGroup 6 0x105e28084ff082d1f3605287c71256238448247c7814602ac43982a912550d0601883408f8b15e44ef479b83de1c0c1ff85170ffa1ccc3cd47bf80e6033a3d3c95f04da26b23cdc3ff00d21cac2fd85bb123622d42eb8aa318d2270a3a7c3f112551c3e5498ae486bf0d7c1b08906826f151c29b85430a7e0e1c08c813708d21032211c4b50f990aa61c2911684cf0e141c387be837f0e14601408d91c202340df86bf03f625cc46489850a06099c4bf85c50de60aa44b1868309b216c438383f310861d3c92e897b0846301a154c6bf011a06fc0fd898504ce25fc470897311920e141c38721238e25e2133c1bf011a1afc0fd88c915d625ec8eb8267130a0aa487b91b712c50aa60df808d0d7e07ec57588e1217907ee0ff801f0a7e07ec91b9103048648e45c141fb8192151c29b863d002e00a40fd810d068e0e1c46089491246226434186f102c2077c154845b232a022c5bb89410b6212c48d242a983be25245f184d7125d07ee2a38029068e0b74058801f0a7e07ec031824305521b4c0ae8bb48d7f0d44493431b89ba0f420dfd1bf011b06fc174808c85eb0bd412142e9869e23020dfc08d05d221cc35f8347037e0c6c48f854700520b74470838704da21045b481e11256248c49988e70192140c052835d02c2048418b91fc863706fc1a3887311c2248c08f835f03c212c40b0892b0a060294392874924a506fe43988e1037e029449541bf868e21cc25881bf1132151c01482dd123e07ee0fd831b024e2f3417e45cb8636049c30d41bf91c2172c1a381bf02c2248a2e5c4fd0a02140c4c888a308ea262a0dfc34703c223843d38803113207640df81250f8e1f14495870f127906fe1af8725037e1d243cd8923129221341af88e105220dec34191bd06da4914164892b01921bc432686a521ce20342e58b088f4f0d7c170834703c2151c00f85370a8614fc1c3879d0eaa046409287a704861f1c3e7889d081a0db423482670fdf1b8415247cf88f224ca3e3c8b508f226b23e2c12508ea24ca3d3c899070e0c8c368846912651afe1a8808c8d3b255c13689a88d2b0e5c4c445c990ea09b444144cb899612cc433817111090ba6046834f05d1145628a89bb0dfe270228ac6f90df626e2249c385132e26d492089be891f0ecc83a42e9811a009400b809d05d10f862a385370c850f6e1fc840313290f4e461826d11a10ba6079835105d10f461c283870d390ba65f38586835f0ffc1fa899081530e5c49c408d811a175c0d7408d91c225cc43d8385070e0fd404689630e4225e41cb83d101520ba21e8c08d12c6009400b834b01390ba61c28e8683a304f404e40a9811e3032046c08d12f621ec470897307ea02a41748984815302a4046897b10f623844b981af004a005c1c28683027a232404e81e1011e13642b98e8b0e920e5c3cb81d1241625e2054c08d12f621ec4708973035e0f444c28c0b01510f4643d83f505d102a6258835d11c225cc0528503070a0e1c34180a9119205842b987490f2e1fa43928339023225e40e884af0db211a44bb8121114102a634184b10e2623844b983f5014a3024274897912ea0e5c19c87ef0fd21f1c3e7884307c21afc5ce83d0811b21ec470897307ea151c29b8385070e07bc34a84b1011a25e4390896301520f4c4c286f50d0614543fc868d1056124c1ed848f130215cc46484e312ea18ec31486a1076640e22b9c08f2379123e0d788e112e61a54258887b07ea07bc1e989850dea14543fc882b070e0e1404689790e42123c4b144938d2a12c443d88e112e60fd40f783d3130a1bd428a87f910561fdc1c38385011a25e43908963035e140c92e84231302123e3868b9d0d49108e1c3864d0c962534136897687a72e440d740a98d2a12c443d81ef11c225cc1fa80a501521afc1f087cb0f4d02a643d88e112e60fd434a84b1014a07bc054842307a616ac0468979035e14543fc868d070e0e143908963096246f446482c30d9e4382211c8e112e621ec05283f503de1a5425880a9011a25e41c283870116023c464842309c60b0c4c289750cfa1bd428a87f910560f442d58abc87a30e141c383d10d420f7e21c9072811b1a54258887b03de1434470897307ea06bc052885f06f6123c1cb8c0f0b5602a41e983d1011a16ec4c284ef0dea490c34084310fee1fe43e587e910560f7c1f084930d4215cc2e486070aba37c2054c7c50f8e1f2c3fe80a907c1303e47089730d2a12c443d81ef07ea06bc0528c150a2a303c3fb4c158dde4382607c8e112e60e5c3e587e907c20ce43628963108a30361a588c88d2b23844b9887b07ea009400b8385248225e40b888c9013a35820d7c97f10f623844b985c507f602941c2869512f607bc37f8c0d181e26142c384cd157a022c0d74c0f91c225cc1c38771069a25e44b184b50361303637f887b03de0fec05288c9099e301604781ae8d2b21ec4b9897f07f60ba443d897312fe0fec4c285870b62009400b8385157a41e4826809d072e0ec4602897885d321ec0128017070a1f2434a88c9013a25e404782e89817079c450c4891141302626f8170980f121c4c04c0589be4242470c5e1070a02f41f5486990d20ae4156886a90d321a415988e0980717541f3417182e2482a600c4d3097626d2079c38501e52ff61c3811f02422fee4a8826d13312da618e865905fa) (ReplayFast.packedGroup 6 0x2af2055c2990962018c3e4893906ba032405588d907a606fc46685cf07d6382a055c0cd053212c4031893902d213fc1ae80c906a2249c37e81e3080a06fc150836f13160ce42e780ab0fe6382c3aa87530f56191c0c2914f091204da1b7c6fd02d21a2427f835d0c9623e43f9879f0f561e744048371052a0cf2150c92703c6032437e8169070e09b423a82a106de1ea43a8879f030a0ce407e88a2880b249c37e816906ba0e142029117132a173c705864b08e226aa202c927111a243420240cd853212c449c868909fe0d74064800d134203340df898906721e7c5c889110b9e20241f5c6fd0d7d0a6625880630f9224e4064800d070a1be414c80cd07d617042e283e713110336064800d070e03321f5c68909fe0d740128017070a20244038e0b0f3e20744c491af11c2445c4888881013a208c375429981921be425880630f9224e434484ff06ba0e141c3829907a60b344048e0b0f3e233447c8bed11a10b361c285c10b8a0f9c466429985321afa0ddce7703763a4a14cc0630f92009400b838505320ad604e81b085330e1488b81e3096224e40648299011607243a4868d0fd21e8c19c88f9229e0c244a64299870a06c635c8abc80c71b0c03140cd8c9619345fd406380c60324006838703620a6447080cd134226e44d98919111a1f8c27e816901460ffc0f789ab23be09b4401895b0fe211e445840cd83620a64470851506ba032400682b509fe1a24166869d133e245c42f88890d9a202c25d80a3056e100439988210fd617d48d788f9077626a4066847903ce22b2166c1690d1213fc470851506ba03240068385096a0ff428788030ffe0b3440485c10b8e0fac488886b013e1f8c0f788c912261fc423c8894859b192c32688c90e52172215ac00d133626c448a8885098e0ff428780a3056e07bc8af41b18a2a003415a808d09da17141f981b1133626c448a8885098e0adc0f78a59059a16940458822856b145400684b30362266c4d889b3110a131c1f8850f03e20afc52c87fd0b4a1ccc24a40638a2a00341548299097a0ad404684b30362266c4d889b311aa3e1c8b388ab0576018c47942b58a2a003427685c50362266c4d8891511aa0d4449382b522cd13b64dc89b31232108e1f88422897b0aa414c84bd09da144e2e285cf123113b628a800d0362266c4d889b3122a131c1a98927056a2f22270c3870c96193445044bd811a0aa414c85150192003425981b1133626c426383f10a1e200c3d584bd161e019445544bd9366023415d806711e506c625e84b507e206c225ec35d0192003434e8a15133d12ce36285c5137226cc0f883f102d21d8214cc51506ba03240068989132226544c684fd0fc60ff42598689129a143c32687fb0ffe202441b85c7121e02341848d170bce0a6225cc385070e12bc17284a6892b0eec5d2442f9e0610e4772435b888a3a240d28ef6837710e474d413f870a0e1c92c40a7a136415c21c90a6801b0324242846d001a0d6c4d5847d027e150c29f85370a8e10340f584bd014e26941c283fd191648a43fe873303762534470911707d20f9c4419157013e1efa0ddc3fd19161fdc3e59241072e47a422990770376347483d435b88fa04fc2a1853f001a14dc2a3840d03d612f405389a510c21bec218837b070a06fc4c584b524820fc41cb919709da418481d87f711a211543f4884520ee3bd434386850aa6211c2b7919c827f253c006c485001903ee1c2889c801b003444c40e18df610ba006c1210a2612f4053835b1182003449c887308fa24f437d87cd0971029e27083d0801b144c00b8029021a2304325812103be1d3c23e893d001a1bec42d835b097a1a6c218837b055224ac461813f0f4e038424a80fb01f213843038551127218b405384b891870c0c86e88518e162ed23a7c975070a0ffc3a788728a2712f444c851310a21f2449e88c307fe21ca461c7c9127a0e143a7d1170e9d214625e84ed12ea1e9e09083870df607ac0708c510c423452289c35321b913a68b48c96827f0e1c37d81eb1ac604fc310874308b61fec28944bd897a252226dc3870c961e9a25ec48512e603243c686f106b6151c29b863d070e2264428808d124e241426d893d097a0c3c48f826d126604843e3895f127212e417444db91320d6c0148017070e11ac499850102420d3c08688c108b6077c27484db125624e40b188c289d30e140df911709d21b0225ec89901921bc449e81eb08da24cc09087c712be24e425b91970ff61d0c25e495f86b60e141c3872112be248c4608161215525ce1c283870d061a04491872112711e361c3864b0c9a1e32428c0c9062a07a423e893d12e6200c3d5885092eb11f449e4973a2c612dc650893912be23024b1c317019124261c28387100e497434089090e4224524afc4e302e1253e23689a88d3b0e1c325864d0d3906de3e8879f07e60e5c0db917e8d830e14360494d870e253c136898a8b930e1c2e447a78c9a1e9a464c387120e09b448943d3870e192c32683d29187173c61748a1934a09b44aa47f996861fe2274c025002e13a404e489d81660faa43dc28f068e09e242fc5c50b8e264447089168b7f06fc2df484d8e4213d2417c08f111d1cde2008736901b171c4ca435b86b60d8404689048f1b247c13689328ec715843b146ad8aba1824356878d105e4ac23e7c65905f5))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd3431d8c01035f0e1c8038fff08723f820c2c4f102d31224087414581560e141c381a5127210247ef8fef076a397208ac385200a1cb47f840fb8c5216c480640a78156018c064800d0a8e14dc1c28387014e192c32680cb0e42138407d863b0b0e136c31485b1210e051482f40fb8192029c031864b0c9a0d34065c38712ce09b44a540c380c6030a053c063014e030e1a68922814f030c06486f9015600342a38537070a0e1c31d858701961c8460084ef01f626fc1fe850f0ff620dc05385eb17c619a2053c387014d03ee31491248197151c29b800d0c76032437c80ab00c60e144b6896f099a18a42d8908720be429c03884ef0cfa12e2061c0c30b0e032c49382bf0576151c29b800d0c7602ac064838501f618a42d8908720be0ea484c40fb911e019c47e40cb8156018c06483790606032c1a3896e819716c441a40c3869a1afc03182bf057621dc03388ea80c7018c05540758d4a469c8b14071899a0ea41d987f91ba9018e0d985470a6e0034031863b06660324014801f004a150c1bd853f070a0e1c31484d300e20b7c06180cb011a09e412280fb00e9032e065869d0de2032c6ee8a1712ad03ee00680c300c613e40d980c9069e249c065893c8187032403180c3036601c44608c090a8e14dc006863b022a03ec1a7892680eb420c84e905920de403c7de8fa10c1a038c1c4838b0af2166c03a411589a618a43788683070a0e1c325864d09c2254c0b481af228a2fb44a640fb89a618a4378836b1bba212441b8e0706121d144aa847501f6254a038c1b309a6032431485470a6e0034031863b0052005c1c38071030a05c408a8f8c830b06d4038838704da06cc26980c90de21a0c061835d037a30244688501030a201c2e08519059a17fc46c41bd80e20e1c13681b309a6032431486f1001a018c01484b9091a049c2e58927019637744d48849106e48ac181861a836b01c41c3826d03660324061800d00520e141e98c0905861a7406589270b9612320d7c385028a45fc3f4884320f60efc35041458a6e150c1cb83b3075225342df909880e30e1c0d984d3019218a42a38537001a018c31d8385028a420c82c83b5076601c414690a6828b0e1c13681b30192151c29b800d00c618ec27b814503521b020a2c1bf028a24e20c2c6290de2383a0a2c4d30c521bc407d898b06721fa44218ddc81f7134c3418385070e10240de905320fe1fa41d988430d4103ce187879881c3144c406890e81971a0c0f880ca819b12c40b88c008187030c341806302f6003407984f7027e151c29b863b0192009400b80e11336033407d8145013a06d492887511342212c3834145870a1b0474581bf0d2903ee045808f0d82494444040cd818603243788161001a267c0f28dbd128a16ac04580cc81c31bc41c283870c52420c84e90590d460ed421d81451095030e031817b001a03cc27b813f06ba032426d89b50d1206144df86fb01c22ecc3fb85c10fd20ce44cb80fb0185061600689a3136a05ec0148017070e122408788b501fa0b9c0afc471135903ce0798683036504fe26c84d5134503ce07980c9001a0e141c38185027e1b6437084af094e12c40af81af0e9906161c283870d9e1464253413f81e60e141c3813f241612bc36d815f0962018c064800d030a06be04581af03661bc40da875110961a8c3838629134106d606486f100c600340e4892704022f8c18186a3109220dc3c6866c8367018c4a441af851a17f20c2c5ff0d81057e0bd85470a6e0034031863b0192009400b8385013a1b040df815f1102223c43f86291d0a45141da83c120f5057e03186c1037e023c25881610a8e14dc00680630c7603241c28abd0b56494c3a8884b02be268c37886a482bf0e1455e85ab070e33cc4cb83f51d0a3a4c21c8e76827f03cc0e0851f004a005c0bd813f013a072c0e081cf01e6141c0b085470a6e0034031863b066600a41c284b109461bb455e86c10b5615ec0af89270cb62f8c16e86c914821224274415f81921bf40f1815f173e0d24417415f948221a209fc1cd01e604fc14681d4827f073c0798507027e128c37684b102f6018c06484890bf61b040458e45011a07ec03381e3039221645d6413f8382147c079c17b00c600341c384f90972482c36c867d039611a406180650919030e012801702f6027406685ab02c2018c064800d0186267c4df888909aa1bc431487d48187058437d81e5018636f444740cd801a018c0bd84f901e5018e09f806307a212c4133815f06360324066808b06a2249c37e81b31279033606680630e9a099a09fc063070e1dc446040cd80c60e1c3b880cd118104de0d7888907e221fa066c0630636032406686fb12790336031826702be0c6c49e80c310e502ae006892e80c724e40318709001a009400b83850f9202ac28f924f038a07f404e83e9019a233c466886709760e5c1fa9074819b480400684c3019a22044c4808f07ea3a52066c927098603242a385370a8614fc15080cd081a04fc45140cd8dfa0c540da40ab819a0a6425880630f9224e434484ff06ba03240068385070e02ac470808d06d61bf409b88d9132a0a841cb833913562b2c3cf864b20c641cc1ec8808826f02ac03187c9004a005c1c28aeb056902ae14c84b100c61f2449c83850156246445c81bf121e0ce43f9875306a2249c0e4808b0b76) (ReplayFast.packedGroup 6 0x4dc2658880803f00344a08c4d003e0dac00b894100ce0034243848300c6485c55185fb037e1b6c2dd84b909de124c26687888053003438684830a8e14dc55185fb0dc216ec321867a803f00344a08017022a007c29f808d124e09141928265051217ea00bc11500c6003447381af0152005c4ad888d014e03841548487135622c44dc812503d6050c39f87430f1e1fec91f822d123202341b5870314e2145a00bc00d0e1a007c29f824300c600a400b8385014e030c09f914322ca03842fd848301e6249c0d98bb50cee0a240898ad314c2057c4a888a5133226240f583d7171503ce006870d0bfe170400f853f048645941af8063055a03cc48389171226047c91684fd0e061944361873f1212246a09fc00d0e1a04fc8c88868827f003449381d922ad02a60d788e7003e045429f824300c605c40538185011a249c0d980a910ea0384441886b10ca04941168792815300343868029002e0e1c5da813f090619dc08980a88367030c006888912ae04fc006870d0052005c1c38bb5090e245c2418677045a267c0898eb6830b029c00f853f048600340c2914322ca038424381b512ae245c11681b2836b018c0f890e90f4a1d0c3c881b512a6468c44d41b580c6151c29b85430a7e06d42068f8f112906d60318b3e8367018c006838713222e143bd87430f2248fc4d4847b0cae11a4456811903d2050a0b8c11512b6239c031800d014e038424389ab116226e43288125245a1cfc3a1878f0f4a05c417541af81820616070915682e308b448c8831011905a6031813a827f1c341938bb4822b003408a8677001a0454190801701c2121c29b8229063a249c03180290906044c09f88e702be22944d08bfd133e07a46268703245a24443a182ad2165057e1c385f3028b3adc56a825112b904fe0068115064245a4626894082771c0c2f14137837e07b403187030f3603ec6bb84c9131104564a0800d0cb2003406585470a6e120c2fd85bb0c8503ce44882ad1129018e031889901c3122c00640cb8e1a19ea031c063060600345b58927062202ae03388e6814f11dc0064063801a120c03181350606455c05380ab0cb2032c07089270e220d441f0867a81c30034243848306d607a485792170e1a06fc55185fb0cf61b6c2d585bb0c4212e42778493099a1062055c91f001a121c241806306060c1c493871121fa0d3c1a881dd118224f44918873125e25248e68d2e814f04d400684830052005c1c380a7124e0d4408983e1015317cc49740a780c603cc00683030a8e00a41c28307123e02a411580a707d2074c16e8522815300342a380290155029e0068487090611dc053887710d6220c444888110fe459c5c2820f10ce1df444281710ffe12c48b140a7826a455c0068487090602a448b89910b9e04dc05340a983d21c0c07d89890152243c07083db014d03ee05283f922be3d3a079c13522ae018c181808d060e032c48f40cf9e5616bc7ee40cb801a151c014823901570b743e740a9a2fa1e6a053c72b0e5e215a031c063060e247c0318311014e239c0338872814f029c031831103d20c0c05480ab001a19641b588e7027625045b1870107f6033c2438733127a1ff47a740ab8152018c006890501561c0c06540cd818624f2055c00d019a1ff405540cd8e66030c49e83f90e55030e243800c81573d3c06540a9814e018c18180a9120a24ac00680ab03a601c411582b3001a030c3be87ff037e25045a880cb890e24f2061c385053e17041f340ab870a0fa2054c8e11255029e0318307123e018c18880a70606239c13991aa814f1f1c48240718cb20bfa031c347124d009632680f2801b018c064800d0a8e00a429b8017070a0e1c05580a700e206fc061863b027e00943908c0912de2594314914507520454244843b021e3be2012c0ab014e01c42a38537001a030c31d80cb027e00940648385070e13dc05480cd0782051483f80fb1d2105161c2838708720d6a066c385070e40f48228629136a10240af4025804a005c1c29137019a494409e83a9013a39e209fc00d0156030c06585470a6e18ec0538071037e018c0648385070e04fc39084ef0926033431483a920b104fe4b683f112c903ee21d81a51df103361c28387207e41f421c908280e301c4055800d0a8e14dc07d8641019903ee1c2838707be40ea066c38520f501c60558063019200342a380290a6e005c1c2838700e20334390831b181218ec4b78629209e423421d81691e05033603880a7037e02ac064800d0a8e14dc09f863b028a18a40668025002e03ec92881d081f70e1c27b81a517c1033607d80cc828b26d41cb8996827f018c05381bf069a25ac1cb896480e3030c0648063070e0e14054872112da1bec055800d0a8e14dc31d84b912de19f43148071209d02a605381bf015224aa08ac385070e41fc1d4908c814f029c4a040fb876a413a066c3870375032e09f84d3019a2372053c0ab00c6029c0d980fb01960f444b584bb022a1ad40d740fb8366029c0558063019200342a385370c76161c07d896e819712c40d980a70156018c06483870d6e17cc0da818506a613ac0a2892712da032c1848d76830b00340148017030906d60068029002e0e1c3b88155021d06ce053834d03660e1c1c28721015600342a385370c7613dc2f981a50d8106ce1c383850e4202ac00685470a6e)) (q (ReplayFast.packedGroup 6 0x21bc0d980fa830b078426c8572821313143de8185021106ce1fa892881f706f40d980fb10de078e0d782b70b8e251c49285b1148d06f60d980fb069e17948cf861083670d440d981bd06aa232a0dec1af10de028c07d82b70366171c1aa88c70e02291c8f287390f521f441dd8afe836721bc0de835101f606cc49241bd81f6251c49a81ae836706bc15b80a30b8e291c0c291e481f706cc07d833310de24ec0de831b03c60d1c49041e392e225841a681e2863706bc15984cf178106f60d788c5063602341a388db118e06f41598bc0866721bc07d847b06660d441a488bc86670ccc07d835701f605e449f447b836624ea1a4c7d3128d03ee1a78349036603ec443852f10f103ee07d847b0a5e0d544de447b86aa260a07dc93b03de1bd423d80fb12e111ee0d791b90f521cd43954349835e0d3c43782b3124906ce49f8349004600540d9829d8b76027486d41b3869206ca0f1c1af0b9e140c45e81e1128e0d841ab89250666023415986f7103e24dc3d487a10f461a0426281090f3e1f443bc880710561a8c2ab91c90be20a742bb860503c506ce45e8947004e0054244810d112e06cc24380c908fa24b431480fd1e050d26437834f124a0d544a381af056607b42a2802307461bdc45487390f521e8c3e8882b1252022c1a590db0b5606bc4a186f7107e0ee4352834912d219f48f7447582de06aa05dc0bb005510962af825914ea49cc10e4421a4d20e4220cc6e10da619ea206c2090e45102638e87c4880b1644290858e801b00342c24093801a024a201c00d16f509de006827687f7003427243f9801a1a420bbc00d02ed0fae0068b7087c300345b0416f801a05ba1efc00d16f90f6e006873087b3003463f43d3801a227a16cc00d05b10f4600684be872f003492640af801a02ba082c00d02090e2e00685da8133003404c4387801a456a1c2c00d21a10dee006862e86e30034345436f801a42e2097c00d025d0d7e00690b480570034015435b801a152a0dbc4c10b8a16c43798681036e212c3504353824233ba19cc2111e4e0c9c1088f33063a10c4109870f088a10fc75386dd1e590c7610882130e1e009c00a835301223a9c0a9810d034e068c7968e3907963c9a048c3270422084c3878247004e007400a833906b60c741268153201601ac086855f018205ec0d180911cc10d6e19c821104261c3c1238027003a00547b98eb10aaa054c035810d018205ec0d18e47012301bc04843538422084c0d78353045a3c546768f6c86a70844193821706be0d4c7978f231e660d6c793435f842e084c7b98f691eee3db41adc0db1f3e211a1a9c24d19da3f8a193c21104261c3c0ae83268673084c10a8fab049a3d9a193c323048e19dc1a883308647152429c86770c790c76753824d1da10c6e1a6835511890bee36d85fe80eb1bdc03a42eb842e084c59141fd83ca07f20dfc1bf11bd08c62aa8ca683bb00e411841738a92077209fc173027d0ba630c849a85cf15842fb42df8aaa3102166c25f19f50ad6282857a82eb05d42124117822e32aa155c1171b3d0aa608b8df28543045c6f6429f822e35a214cc11719d10a1608b8c6e84e7045c6fc4267822e375a121c1171bd1083e08b8dfa841b045c6e040b9801a0a440d780b884030c2c6a841fd8dea36f20fdc03921c907c62ec91e683d7184c3b641e3841a2b220eec65d155107460ef8a18839b24fc1fe893a8393057403541bf835e0ab4158897c837b06fc26881bc837f234c25b88d6837b13144d741b9886228aa0dac21704262fca0c2c08b030906c636981c521f906be48081af037237d40da81b107f206f444541b9920206e46fa886e837306e4471890124b61b847da891d120206bc0df892524b6085410982a3038a1b4c1919237112e48a406441bf835e07bc0dc8901037e06f447b925b0dc23ed44ac8c39060e01a445741b18362084c10a90f9132506fe15f8420835f06bc49d41bd8426085487c41b99202084c10a90f9120206c46fa81b9037a06d444583f9132506f6109821114c106ee3a58924837324046fa81af0422084c4db8a61036b06bc48081b1037206d444341b9835e24040d8840307f6263a0dac3f710f906ce2a4853908fd06c605e85e1055506be10a821312020a8c92d81c50da643e46fa85490a722aec0d7919f0a3e06c42738610836324046fa8213042a43e492d86d3054607142a48539157606bc28f919f0362137430841b18a7224046fa8213042a43e492d86d3054607142a48abb035e147c8cf81b109ed06be36987c90a3e164c0d48abc830b16ac86d41798b76467c86d417185f60be436881b8811b05e404641698d521af4353415f83ca286209fc2cf068904de2f090d8822b00dc2ae878a81ff19c433a86ec81e7069403e91ea81c32e842018a06819b15d401a80fe81873fd47fe8ecb109e3caa055c6550afd02a60548acf1fe20ea47f040a99fda3fdc1d88fdc814f1754551408d842e085434b834480c7079426783ff180900a642989e0802f12bc254868f09f10036006848700c6249c06681f1005202ac0668063124e005c15d83fd02d1018e0068487127a0034241892f001a122c44c80170dfe029c03189330242294c1744029802e018c43982851279007e2ae838c802f250400f8017001a121c241893d011a249c1928028811b019c0318d770962) (ReplayFast.packedGroup 6 0x49045f244db88820cca265c333088a3e321adc59f0d260d6a21ac00f0869132650189c9060e27fa262c7fb0f22032453e923116e512fe38985fe897b42643339094897703bc8a344b99c5e38d421c8e32896f068428d82048967197c32e835a894f169c07d44a58a82198a251c0210265126e1fe8a0c892b03bc22d44938d561ac407d447f8ce619e407d447b87be19ea239cd331cd5117e3008abc85eb15f417a443f89ea13e41fc8da6802f005c278443580360f8220ec19f032a037a081c009020503860708ba2882b04cc06f441383fe035a206c14b02b2037a0a7c3f9029d102e0648d3514b5073e0bb84aa838f073c0e381aa83af071c0eb80d687bb012c20642b9855e0ae459843d793f20ab451243a78abe229a1c1c37f07063faa0a7c5a7074d051e07d86bb06ca0d5a082c041028e053c0c08105013a06340a143cf9cae3f741d78fda87772ef43d68ff307523f92093c367024e037a082c01503020104082809c872315448b74373889a2d721a6c55121810d262ae917a867b00840894335807a0a2a199c333066a3c2421f8ee6866b10cc21a8eee86671e5478740bd817a4572184c6591a750b263418372853b0e8c1d085a709550a6e57680c906122bc2005c00b21d50236005808c81ff002c07f428b801630c2138c00b17bd024e005809283b7002c315414d801605320ecc00b0a4d060600590cc82ff002c5d740ef801603ba0b1c00b2209050e005919a8247002c8a5410980161f0207dc00b0dd9037e00581da80930584341840a808b14f430b830122124632005c12304e2048c07d80df083a012414e8c471af6060464486350cca182c40b800b008a272c625404982c6182c0a180fb00920ccc0058039008a14b465d817f01be1074652810882ff03ec0918049075232a20a1c123102e050a0b1c04901f6141c28581631906310c1d48c6c82c703ec1df8048824703ec3058553008a00dc02483bf07820ea4091838d0f621c7c0b18de118da0a2c0a18c591a89058e07d804907820efc6278cbb1905048e02480fb07520f04091817f088a324c1298cbb059207646f2412381f600dc02480df083a14142838123077e182c2a983c1071a0ea46498431088a13bc65d8de10d663792091c7b10e3e048a0a1c04901f60ea41df85070a1633e46218ce48247048c02480fb0a0a142c033860b008a154c517858a8247012407d85050a161f9c30580450aa6162a024c0fb01be107402486650906050c6f58d311af632bc6fe81231959050e02486650c1601146e180fb028637f40ec800b1b0e094c2d7913f19d6204c40b87b50876211a0a1c0490cca03ec21c8607112644ec40b803919d5012607d860b0aa6370c61d80df083a141428484fb0c6a32b401b829b026a12342188453088e0e346fe8deb0f5e1edc3d9860701ba00143eb873d1036104c20a810314ea23bc22f816303be050c39f87e90e4a472402483dd10210cce07d824d14550b266c18cbb18b903ee07d8d971b420b246ce83d70a0a142c6a08333066a2ffa199cda11b2e0b246ce83d701f60ccc1d78c631a82142c1ff83fd1462019c58b828b0c16095c66e43358bde182a199cda1059236741d68db6859336846278cbb1b6e0f1c631429d88620a72091c12311250a7606f8cf108390a6e06f841d144637ac6988caf1bfa08b46b542078ebe1c7c95141098a12141c6ad82070c12181c084422d8aba37320afd1cd02bd081e6a0913b1ab5078e39387c483b3037c40c841c8377003c90241b5834e20b20c2c4550ad905e601e80691b61059601e810c8213042469b41238c06181c304914d1ad904266328d4c81bf037c08483ab0762368206fcc4f01bd04266ce83bd1bb103ee37386d50bfd037e283850b2216037c6db83cf18c5037e1e483cb1905033632a86530dc20f6492b40a7893e1292051d19307d5023601d90ea80b70c0c3658854803b0acc15c8ae8802b05e4123801d002a016c046891d036a01aa046c86f00b60d3c45e8347124206ec4a3808d0e920612046c05b068e248410b8179042606bc43782af045a3da416482151ece09ac681834f117a05840f081bb128e217405180fb07aa0d8410387790e4a215c08f81230b9a225c19381d91eee032431388050f0e0e447b7405b8376251c0bc81af10de0abc051824701f6084c49281ed0dee1ce43d08779011a0d5c490817b00b60b8423988390656029c49f405b8f2e06ec4a38179035e21bc1578247042e00741098015123a1984498850100b6033414d925d0c8e0c04093806a819b06ec4a3868302f206bc43782af048e00741088215002a3c8419e824b02ca3e9c191806b02a63eb409a80cd1d79016e1098217123a198449885010ef2251c42e81af01460d842a48539040e08547b38f6910ae09ac19a85cd0e4a046406f82eb019218f47bb860900b6189c14b408d811a0d2c49b8109117906ee0dd8355117906ee0bd8023002a21bc0f1829d127d05e643781bb128e05e449f81e386a224941aa8333117905e61aa8178837706ec0d7886f05660adc49f8349124906ee43788e301f6078c2ea81af014603442ff87dd0dde1c4c18181bb07fe24ea0f1c1e3080224fa0f1c69b127e078c0d789351179078e1a781e2869303ec38a912886671c040d78401011e22a218dc661065906f627183a4836726741f8898681f7))) (q (q (ReplayFast.packedGroup 6 0x139451e82b50b6a175c05a805b02b615cc26e8855030e09544f38526830f20f40548521079e2d540c38ffc8a13004489e44cb89960efc5b744cba0460ea481544958996125226dc715231d04ce59a82af140d03064fa8b0b13d20acc573405b8d8617ec1468133097e019c2e88489090e075454d84db0182016c0ad44db826617ec25f85d103aa2a6c785874d15d6174c033918d0b720a2c51e8489090e49443198301066237fc1a784af0ead04ce2fd828d0266136c32c870d0a12019c2ff8f0b0a960c0226dcbef09b5172e1e48ff68a6f0bf470c836e89bb14dc2e544db89b613742dc85b502661424302821302ba2c0a302c15d0a29137626d81330a12492c0ae864e89b7142403381331e1628f417e83010a96034419843ab867e41d474a83b520910cfe1d584dc84f30a3c19f8278886f10dc26d90528be317c473191d31cb517c62f885f79fba0f347fd45f1878e0f047f243c5878a3f32265c4cb077a0f0c80e433f867e0a3a288cb1f16160c5452a45098bf60a348a180650b7204cc10b85b50966142428880cb0c2a0032288c28323ae142436585b500ce0a2c28845378a6e0c4418b8be88b972c34594831514ad169654b8f368b1f3ce451590148a230a24288858f0aee17222c7c5c90b1e08fc25882c50b220fc43c48b868b232e341568b3a8a231d341a5914121de2a6c25785108b1f3ce47e6858784ae40a2288c15b0aee108a284c1330a122fe42dc85bb042e003416882d300ba0d5c05791408a1b298413485208a1304cc17782ed0b72085c2da84b300ce1b1c38a841307d601742c345079c320f6a276cb8712862cc2265d02b202a0f2481343c59faa0efc7e4423f8aae08fc1e28e668267019c3618132892b40c480c83bf204d03c607880de882b105452a444fa0923bf42229092849708f4125824f19990f4e6aa83cd18a50c16188830515010b6e2fb823c85ab15cc12a852083af2b7c2c7413397de075c09985fb01821b2c14d85b905061c340608a3d05161d342ff80cb068a0b5489882da826704cc62d85fa826704cc0eb834b018246dc92f870f0d9601942e441338182075c8db925f0e1e075c1a580c10d96019424184f90266164411f41d78bf60a3406086cb03ae0a6c2fd80c10d960d5c2da80c122822a6c0ad4323a0522a447e643079f9a0b167e483c11ca908fe2ab901883af17ec146870d0182120c626823f147a0a2c2ff874d0cf6175402a805d18b62f4c38781d709f212ac2114133860e04ca0ebc5b90c8615240eb8f0b03ea0f4c21140c18d860302134ca6115a60ea456a40c18bf60a3403380c102ba121c19740c180ca019c06041339656295c58d8b0d1e862aba060c32f0e1a04cc2f280c10bf6120c626828b0e9a08fc2da8329069e104c62d828309f22a6c2568ac50152304426e90671f6e3e6453082c4842b29bc6b78b66836705dc01584f5092904ce03386c3026506be7c684cb20a20cca099c15d065e11dc38685ff0baa17ec2d58c4d047e0a2c2868133042a008c1088027042e15240d790d9051a1d341a285a50a0e0c8c53084830af606cc227914709f22b7c28485f282671c342ff85d500aa01742e986e90bf616e42da8c4d047e0a2c2f8850d0606120c1ec86770b4a13e413481ff068e346c14680d702660f4c54d8adf09da137626e85ca89db298421144dda26e13b2134c50d09f2174c1ec85d5051617940608a4b0c0a137404a83f10a2209a47fb4511899a131c5ee426987e21444908826889bb0fc428690d902ea137492086f5150e1dbc5e2460597b22f445428acd0dea28422d2c34f065109a684790671d2a3e64824874700960ed4128894304d10f4e4f9817482671ba40e9813305f6009c1e942c585260b12091c22b047a084c386823f0bf60a2c51e85a5024619ec30a812c8bfb20943b145f79a72092466a45f5810a0e820c3c453030e29322f8c36b06510c4e18980c88bc71a3c07d45dba48e10ac25145d9847a048a2e7c4a305aa10a22e6c0850055172e82491371cf102260e5808906dd12d625a84cf155917265528af1149e03248568afa8b0b13342c2422f845e04022e2c36706de00ac06f80f1060105d601585c302e917060bb84a08ae719ac2b98e3c8b7f0ea474645b1863a23c22d2c70d147a00342b1867a860f295c5868307160d1056585830716090eae1e283ab077a39d20a1c1430829164626784c71555163e59284c3155d161e16980ae8b0b1364557442395de2bcc57d8ae308462be22bec0371c5115de2bb80c88af712b42578447228d15de18b831314dd15ce3358a8e8aaf2ccc81383c11cd9152e2eb824087a70f4c01580ef07a1151e0ae870e8a8b29fc71c45439f9a3f2c1d48fc88a7f3e744e78f8a8a6f297c544452781922bc457d8c69149d0a6e14d80c906261dd2290c3cf07820ea472c451b8aa6153c7f24519947a0bf228ac4b30c9d144e82790471dc9143e25983008a1713a409f45099d6e132c6c7450791d223ec47a81fd116d141637d86f1185113f66e88a5a89f715742b087e51ec913b61d48e8a89d745b433d86590489128e34b8c9a85f70064251428b8d9e0bea086c32508f502fe145810d037602fa184c711061102fe01080be89d31b641a1830089cf12cc07d4435803210d2272c5d7052206bc1b4870d07be03ea270ce41145639da26ecbeb17b2) (ReplayFast.packedGroup 6 0x3400b802d00c6017416a8abd0a42316c2b9825702320de45da88510d9e164c1a780af15b20b1c0c34119801a005c16a8521157a316c2b9802d04ae018c02a830302360464243847d08e2480435c834f07dd04661a885210ae6095c08c83ab04120e6208cc5210ae6095c55e8283069e20646678119037204b21f7cb01149e032457b8aa50de2371c25642d58b0a003400b8063222e0fbc181837905aa299a1f7c00d002e00b4031911700aa2af40ad811b04d22bf41f98af2823707fc8ca836305ea2a0c8c68493179d018e1f7811b0b0a005c006802d060606c42ec837915f6278c57e8af30dfe02941a7806282c72c040fe8aa482370fbc0068017005a046c243847d08e215f42c2920106d6058a0f3d07b076a3a6a0b1c2bd01920a4455e85730a421ae40c4825702c6278c5278af716021be40f38dc71441046e08d858598b62af208dc00d005a046c1dcd1c50579046e1f7800d005a15cc08d852087332cac1a785848413131c515811d9cee0ee481d411b84ae1554104821d13c62bec57e8af3149e23943ae86ff0bce29ec8c18a59006a046c08e83990e350fbe006802d057a0fbc2c8c59108020fcc5024591941e0fd45cc41f7964e0ffc1fe89ec83630fa40d883e6824728bc66440b186c605940fb8122802f2af4058800d005a316c2c8826f0e9a3c2c2ec826f0aee11dc24184870aee0c0c57d8af51afe23b42638523237e0eac21580168bb3096c12a8f588b2302c42bb8487001a00b41379117062102c655e815b001a00b40df8331065219cc24183670bb200f46c5856d02223c2c02a80e9012616440584607971e0ab459e45d998b600b42ec860686a72bdc57d8a4f06a62bc2303c3310cca15cc0c48521029e181681b8e83076a4182290d04b0a4241da2ecc331090e0034016826f222e2f5453382bb176e0fc45cc459183ea19cc19483011506124a058c301016216421fbcb9517420fdc5d145d19fba3cac7fe8b551d9515de2bb8a4f15e2172618a80c88b232f3c8c645878b0e3ce215ec2bd15fa278c15b8ae2857b164415782bd1679164650782b113dd01fe1f483e7238a07140e9807e8afb11f46c5430d861a29aa0c4c0390311118e648846308824292273c36709cd15ae8e2845e8a4f3f8c73083c11ff114861da8e968a232b544fd83c114c1143654d8412886b200407d430b861610d415d88be889f131c2274505833e393c1da8f9289cb1be439b411589ca3f8c8058ed1022a3f12272c2531ed23db475881151eed13768f383118fb62f541888a66887f298c5194415806615f20c4c031006a38ba0a7c56f031102ae23f80ab23ce053a185c43f15a102be057841285b3187c16c4305882a0c145e1830b14e5135e7e48ec508763f3a0dfc3db037d0f86284801307c200a225aca1f1aee28e2126c24d1fc512b60ef8a20892f395c0178ec6887f22fc1568ab6886b22fc1588ab4872341742219054849b3db41268f26854f4984028925f01620a9a17fc4b30a0d063e2a084968027004c8a9418984ae209a0b1c55504ae0622091c123031e058a0f4c1e905fd0e1601b8390808b18740224115888a045213bc53304ed0b6e1ed83848497092c16d44238df2141219cc1e522290246048833887b737d400a43cf80c20164033801500550e2611585d88703077c26b42ff8b8e269a160c4311795075e1c08a5c83833b147e48f2516aa3f5a0cfcf851f060ebc725400d8bf60a340064195833e065404640bd8b72016c00a83d9070e15fa006c00d00b61c342ff85fb0b72120c28485d521b2152c2dd8487017a0d3c88d811989f214341d58ad70b0a2caa05ec5fb0512016c006870d0bfe17ec2dc85b50516139428485d521b200b42a5850d17b500362fd828900b6142405e80d10baa17ec86c854b0b720d3c00685bb05060462091c16501ce058a08cc05b002a1c541f5832f026203442ea836b147a0c0c286802d0ae60704900847d103245c40eb82c10602046452789e302462a92160c05b0bca187475b82c10a260e2401c81dd03121d7c3ad871f0e8e162a160c9e307ea2bca0ebcb13163e2c845158dc7228907062f2848d086228ac0e08fb3209639dc7c28293058107062ea805b13ce2bea096cfb320763b94827856b1f09048e0478ba8817b0cc4006402d8a420f3c7f683b51cb500362fd828900b60a2c51e85fb0b7216ec2848015017a00b438684870196003424181230bfe185438785d521b21f3c096834f21fa13e41a381c1095a108a0c3c1d7075504b63878d7f02b500b602d828b0bf616e42dd8509002a00b438a834f01a20de487e85d50ba6152c86c81c10e1e2bec21f84ad096a0eaa016c02d030e00b40ad8855017a016c51e85fb0b7216d428480150e2611f425f83eb0ba6152c096870f07b637fc30a8511007a2f6c2f9418782b6016c26e8577178e0ffc293402d80b614242fd85c3240e01ac016915d03a628f42f281870e1e0bfc42a85a50c1e087c3af871f086a14f654c901a886b162c95185711ef5061e02d85090bf6170c903806b0026175425f915d03a602f492f918d0a3214f40c383070b4a0b741a584352052095c2934435847e12c421a85910b9110d63c49254830f17542ff86ef097e457404f805b05ba0d2c26e8577178e018e0318aa4817b016c2eb843500d600f42ff80d10bf616d405e828b0b72)) (q (ReplayFast.packedGroup 6 0x7541b380d301aa026c19a809500aa016c01d8281051a0a1c048835101da009c09480ef04ba037c13681f10bea03f424684310366188427a812d039a2e6c12b8ced209507365cd825719da2ec2076c35100b602641098539042e15240b8863d0cc20c0c076847d228e051610988e3028a24b2076c0c91262225c49d81cd08462c52048c017012a034c06a805b06ce00ec19881bf01320dbc07682f905fa1b8432f858880bb075400b836700aa0354069809b04460d4404a803b051a024404c836f04ba017407ec47d09ee480202ec36701aa034c077826d00760dbc12e833500ba123422d8bab074a0eea048c8e3112e22f404880fd0639088e198857703ff0a341e241d583aa005c01d806b03eb0d3c52141d5802e00ec0358051002a14241b7801306621d0417c82dd0696290a0dbc1a3066906be01b911e81e304bc23440ed81da03c20c3c03b031a065c00541858e1e28ac792416d801a00a414082a282c728ac7954141835e0ccc2218436825b2bcc5808afd036e2be206dcb8915ea0aec5d140d795de058c57d40b381ae23b2056c0ad019102c618b830c815b2bec527922915d9024e1cc839e80e30a9c5c1405d86ce0dbc12e80df02da13d2011c52b06ad005e00b82d500b9005e0118509002e00340388b1116be0af2043cf4104463902038c50900e2017400b80db049901c602e80170b4214342848017004600341dc85c28047017400b8023082602cc05685c30be1008e2f8802300e23f347ee8e5b0066316c79585611ff23fa412c82310ade1d943af87b50e3e0e342c68a69086219943338ff724fe1b22038c5f10046003402e8fe91fba316c7958561002e168428483a3074a0f5405891c51d9605047b88a610fda1f0c3b388a680bb021c88d8567007e024c2bb83030832017400683e123ce3c2c2998023002e02d41668b5300e235fa049c0872236159c29a853318b601740118017001a2d1c52890f30c7204b454d81d522820cc4241847722e2328c0498c8d08b2061c1c984450f122c6a096c509086a0e8a06bc60705760ac4598409399320b042178efa810f024c043805d004600342ec828f0ad623b2049c0170b42021c2bb8303001a017401185d901261d3478582f515360e8c1cf81d501ae120c23b802103ea35fc32c85230c3610ac25589d109f21c1433d40dba38a07fa049c509086a170a043c00d00ba06fc011801701262d1c19883290ce619e433b8c7506ce0e641378a5115360a3c22f80870ad60fb43718a2904f20b62049c05d0046005c00685a1025a0cc4194866505c219dc1378a9b01ae07d40c28f411eb239047ae8f4b07963d5c4168eab070a1ebc3d887850e3e036c93c80931e690616006802300ba005c2d0812d04de2a6c06b81f503aa0cc433b8665090611dc8fd8189030a412c0a79036830b061484b8b551dfd061612b8352825b40a480a8f390aae095c4e88a2b205a10c422284391db2321c812405d830a008c795812d00ba005c7fc82590be2168454d81d515e214bc57d412d825a061662d85f0825b017400b85f10b422a6c06b81f503aa008c72d8a691fee3f3419482e1066219947ee867722e23ff47658445025a111c2378ff506a61ab453082ed1f85024e1768a6080bb008c7ee805d0aee024c79586651ff209642d78fe8812715dc1818013007e446c588806b0a6a159c2418477009e451c7fe80711fea10e4182405d802614240118e5b002e3f3419885f114d218c47fb8fcd090619dc0c28119090e04b2011c02305a60bac16982c501263c2c011800d00ba02cc8e291e7117618cc1fe8a1a80bb0b4c006805d06210b4e1628023001a2d1c62d85a50a7a17bc12b8afc858b024c0118017001a0b142f8852718b616841698a9b04b207542098a670aee0bd68f385dd0832238c1bd40938046003404982f5086a47141bc81f706a20c2c5a3825b0c6d0c2e62d8bcf231a144217ac023001a0b142f8852718b60b4c12c81f705d70de4243857685a738e41e08f2684833244231839083ff1804147402380460d8c02e82410e9a3c2c0ff84508483008c006805d238a0af4120424d851e16a443d42418046003402e91c50a120c0c00b85f118b618c40a0824d03ee121c38b847d08e232dc41983ee82830d8c02882f5231a09045e7870b0bc5017600b86010126104c056805d1535024e00b86010a120e8c02ec5c30a66446c1474023802e0ca41b383310ce619e41cc8677001a120c2438477004647140a08f0b00aa017454d91e705d6024c2ee824123f60c0421583f7061622ec21f83fd099e06bc16084f909e212e41ce83c1078e00ac77682d308050fde2f885f318b6093458d83fd163905060118331090e120c00b832906ce19cc33c83990cee00342848d8b086a0e9408c80e080470cc42438483002e0ca41b386730cf20e6433b8303001a2f5453387db07460e7c00880190042008c28480ad012615b41fb82bb1aae05043a187a5230a2eda1fbc11907ed09362a283c1049910d68e2802888530d1c94d43998b46129a16ac01708260b5488d853315350b5600b83631e161d340ff8451082602b416a40b38166104a058c01301610b5630085c3051d046608c8a64858f0b4c1804209a1b210d20c3c2bb223104b65d08d771711046e2d185a708fd046624c85f2815f12642144063892e00dc0198e2a802f) (ReplayFast.packedGroup 6 0x4964e989f113ee2d2c32881252346050439f84070fc211820bac5bd0256019c2db801507be0574243867709060034123826304c20c9410986db00b201841c585e105060d5405c802102ea0652109c66509260da45a2830a82570be4095828d02ba003410980730d720932109c15d001a018413083510b7a0a0c1098828825704ac17c426d816e0fec1f4412b82ba0034033812b00e6058e055809082570574006806104c2019c00a86e10b7a0e2c2ef812b091a0e5c1aa826d0d72116c14182da82570184151812b04ea0f3a048c15d001a098413182471fba3dc47f48f2b02c61d8c218875d01221232108c4e105da03241699227042109b62de90c31b6209b217cc067002a0be2186c015257e0fea185c23d0002354c6668d590bfa0d32182c15d0019058e123826302c5019e033830180ca003217cc5b70b7a0d4435586b109ce4a0419542f593fa274c51f922713ed0bce1bb871885db29e45ac89c885d711f4238882906ae04fc8a3872109ee005a16ec44d224d01c60388a3b07ea2fd216cc0ab168a2a3216ac4c3184507f65068a1313b207f450042c786b63aea03fd29b00fd04c62468131065907960a08b4a82bf4824091411f8192057c16c842305aa0d740b082c703c2079453b8b6d17762e5c326811f0d06140c65941e583ca07f426240d7868e035a16dc2db083e02e216ccab91492344456242a385b604ac05cc0b90545075e77f8ee51d823ad47658ef50ae2154c14981d683cb079428b42d596ca29b46888b7e854f3ea45158f20804b13e40db80c905a6057c01284c714ca0adc27e82a6804b03245038a1313fe27240128a0c85a7032459d8ac5176e139450642c793fe27246888a0c858b0d5c08884a3084e17cc0db42bb8c0243ea158cb8d057e2eda153ca5b1ade2cb211fc5d114ca038205dc23f017612d42008c1282af055c64f4279863e0c84134426d88060dc430f42698636123212ece391456395a126c23f1cbe3fda11fca691cae0ef472d423182d62eac287832c84271fbc1094223845608f210bc0810b8508560fa811306de03a4180421385b60a8c0e982c701710846561808f141102ee1ff83fd1aee289a05bc0b7017507fe7a083cb1c8107368248a2b1ead066e5228c42827704ec0e641918336064406f41d5940e2e8c20081d483eb004419e41e783ce413a0f6d04b211210e484b41eb8a0a0f041d48e4c83d341041d78e7a83ab281c5c48b35174607b40ea413b83d204ec263821483d32e345b68b3b14ee07a45db41d985ce157c2aa905c83ab171c33f41cd97122e845d183fd0275057e5db8a0f158e2efc0af8b808303283c5638bbf170207840c041bf8b4212820dbcba7166a2b045d18935140d06ce21d8f54832b18c42788016815702ac2cb4187a02a10e48124185954e023c4f24181811e433a0b6d02d1ce60f0480f41458782422c21d8f00825b06948f5408983a6022208ec08101bd046e0648b8d062a29da084c181013903f6265901d16724052076d1cd0671036e37d91a48163042470240ad847e155c80a40ab8802126a04dc45309f1008e923802281332944043c4f3010d025604a83ff07e2287204aca9d1449021e3579057078e39e200bc33f0756005c08e407187e61004516405d807a066c0c8800a80ab0d1409f85cc80a33d5421c8f5c809f0f042df40279962021a00bc3cb153d0036027800d00ba01c45b5801701aa0a1c02a836301b6014424380d30076120c23b867701360d4414684f918ea025401380ef015605041348af4812b02642a484bb0289013e006805d00e22dac00b80d5050e01541b180db00a2121c069803b090611dc33b804f01360d4414684f918ea02ac1dd4071801a005c02d80ad037e01540288099012a017406980d5007602c40ec8070816319cc2e28328815b0034028805d002e02c405680db24ce34e493183670e1e35fa06dc0d301aa06da056c0b100ba0034243801701a6035402a80510076022c04a848308ee02b410892632236026493584190a66076407791e70be6441c1828542815b0404056867103d6141c3878d7f01fa3f22058c017001a034c06a832906ce06dc02e83290cb20d9c0068487002e034c06a805500a200ec04d80950b8a085c3308483009e0c9c45940ad80b610640e084dd0ba102ae04c809501de046c88385c1074a02ac2ee83f90955013e2a485b1097617ca006c017007601ac0fa800c802717a4769400d801a017424180170076004c027810f030e06941b480010052351c1de8d4e809f005c01d806b1486005c01d806b009a013c0458287020206740c980de80a3017400b803b00a201ac06a80ad220602c2056c05d002e00ec028806b090e034c06a82130132120c05681d9016102b600b803b00a201ac06a80d324c2084c04c8095013619dc05680b185020a9a056c0ef0212016c179825d06b213c40a080db0151024622e869e80bb005c02e832f0122016c06980ed06f22ed414386d301620fb414082a71526299c05640b1802e0cbc05881fe825314c48bb40b1819202c40648aed061e293a07ec4d7030903b6048805d01da01c600b805b050201c405940ed8aee005c02e832f03fd024600b803b0a1202441a7809c8123024400b803b00d60144026816c812315dc02e832f1f9a3f2400b803b1a72142404e8195077a3f4202ec05d002e)))) (q (q (q (ReplayFast.packedGroup 6 0x7cc09a834b069e0c141468283051216ac242815508ea12c4277824b0a2a049c87782c3042e462457d820317b6030a125caf105361e2457d40b5860a0a24387854b04960054141828d0b7216ec2da8159069e0d2c065828b001a017c02b816f03e6122409a848502aa103423a84ef016a145487782c3042e4624163831324aa176406142c797ee070205ac29b24be462405a815a82b3003418285bb09b60d5c244828d05060d94242847902b2052c27c85db058b047400b42bb87ea0ffc5cb42b98b760092156c7130b720faa151c1230b1e048c15142a784ca01641c482448547409c80a8433204909e6242848b0c7d06560ca8a8c827704ec56f8ae109822b72097cd19047637fa06fc2f701bd036e0978a12811f2acc59d8b2f1682023c06d427785722f6a089c9e314060ab44f74083978e020a04acd7905660252015c4550056025c056407580ea2832072c11324ee0392138c1f524ee03c20f5c1eb043b08545d084d31775085626384cd174d08461018b9707ea2832101c3ff00e907fe066870d07d60a2c05341f9951604b20f5c1eb1741032e2dc85b507be032a0f4c1ff1ead013e02781e883db155461240759406284c03a8a0083d72e9c5bc80751711001e12880068323094c0c841e594860c3209dc4cf0275076e1ed827683b30dfc21041d58856173a086c711021906ae25981aa837f099402c83cf04560214040823d01be0bdc0ed40519e823d647ae866700a106f6130857e821700446ba402b8216041c01540e581ca11a20dbc40b197e0adc66041ab81120bf20cfc11d05f618c208ec1bf023a18c2028ce411eaa014401989c68323199c1a641878b1e061c8164183a0963d640f68a2a830308ac13241758aee2dd489a416582360ffc5e34163815609bc2e8415382aa00320a0ced9205a3ce45aa90148277136416a412f9406282c5008203140904ae50980fb977e0afc5c940eb909a0d5a018c031005e00d472040319d5600c471840bb958e2efc26c818080df07641738f490aa23d12012c0bb004a16748c0830504c603ac012806f064a01cc07d80bb00ce0d3c2e8812b08fa02aa095c5d102564804055412b89ee0a340168119036d03ee075802500de0c940398069069e019c088847d02c503ae18280bb00ce00940378261028217841a786db257e04ac075847d15b2005a075c0bb004a47c42a6806f0bc209840958067069e050495f824704c60a448fd813a80df03ac0378067168a0a3412640eb82ba00942f0806f001a0984095828d002d01be05d802523e215942ce9181031e1ba436d806700de121c0ae848308ee003427782e504c203ec0c18b4501d60f940ba80e681d712bc2bd80eb01cd03ee12391f10aca153436d8067052217840a0812b095e03ac0c8828d01f501be0ae80bb004a47c42b2859d2302063c37486d300ce0054006826100b201840a985c102ca060c1f2828300de0c34946841d09c620cc097406f87ca0034130816500e6018412386e900ce12dc06f806f086211f416c40dd9e5228ac7ec406f896e0f9400a8c550ba2018c0978471146a0e0c2f9825d054e0f040378ec71fbe3c9c7b68fd901ba0f72097c48d09de0e740974165a41204aa0a9c28d001a098405d802502a611f422a8165048e47c42b2854d00ce0a4490480fb0321054e006802502a60596039802c82a700341308247017600948f885650a9a0a4462a813b805a03ee2b98189043a1d743b480fb0276067c0f485710a5904ee07d83a903d60f040d68e8081f714140d6860481d30a0c1638356814f054c01e8b1924ee03a430f402580ce00940ae84870cee00341318261064a029c14182a5168a039e05585d0814f00940ae800d06420c941308483090e019c2d5830301ee0a0c1528b45015604ea012c0bb031e2f3c03385ab06060574006824704c609841468283054a039c90e816506c60c641bb8347069e0094218847d08da198c07d82710d32029c1f3802d02460842012c363054a009423892010cc613dc07d82e9093e0f9c2c881e7019206dc3128513088a075a012c0ab0049059605d818f243a039c0ae800d04c20a0c152828d00c20164033801503ca05bc1a581d508fa11b40b2812307ce0fb42d081c5010206f40d541d5831e48742d58303042a11c40fc81ab09be109c13c8b4b03a909e65a285f2842b0cb413c89db091907960ae832d001a0984152806100ce00541ab81e508fa11b40b2812307da074c28580b683cb0d5c0ae832d06ce003413082a500ce085423881e503160bc417782cf06860f3c17580fb0102147406f41e586ae128c162842709ee079210ac36704f20bcc178834301f5039e141828d02ba003405d818f0b56039c887817881cf0574667800d04c20a9403380e7069e4804088843108da02ac0ae800d04c6091c033830304220242073c15d001a0984152806100ce00541968661042a11f4073810702ca048c134c0b707d905960ae806706060bd404840e782ca0d5c07380e509d20d1210ac15d065a333c8fd8269042a0664368851e84273f8c5158f2e832b3b2c7fa843b1fb906462ce91f12302048c2b285d082eb044458c80e50321050603083cf017309d405c412b857604da092c34f09f102ee146812b00ce0574243867709060034190832508ee05d4006826306061ae41aa8111067604942e887f50175) (ReplayFast.packedGroup 6 0x8ac626828b014608f45e982a70c2a14640b981ab16d2072c0fa83950126015425584b10422065403a866f02d2212c3ff87d11baa483c276402d804619dc015c05f00460a0c144802d004a2f3c13284190916120c243805900c200ac018804509d62d1412286d1047e07d464f8536808b0a3414191890f06005a018c419246e1c440e287b909d500ae011802d090e122c1448ccf01ce008c02f802d004a121c24184f9069e122c66784b1051211dc20c818f0cca091c1468283168a46245ba87830f72048c04f80510062132403180fb143615cc01582b1057e031437985e7029e0f8c5c3402d80be008c00a80cb06421c3489484870b6a16e40868483091611dc06685e50cca091c146828305122a8c0ff86e9005a01bc2d580170126176c0f58241080a20543b38045043a0842022c031043e07a2016c28900de0a3425b82e501c215cc0c4821f0ebe1c7c202802b809e1482011c02b0046337a015c02b008a0a2402f828d005a093418386c900d231542e88089019100b6016802b00be0114011828d05060244038816d00d2020a038cb45011e46240384091805a017c022802300d20a2414680830282333c056408f97ae04aa044c6670eb20f047f140639d2e3a0c7208d330ade07b2028c1412292061a016c05f00d201141bc8347069e00ac144805f04ca08ac01182830b561234481802d23122f3c950402b850600ac8c48051051211f4218802305b100ae028802b08961214667847d00c5020e0ba8b4480c70114011805f048e0a3414482a302ea2d1412640518056112c242828900be01141328ccf00460a0c00a834f068e042c0dd8051231206c40c78bcf0c62348c1228061039e1b6429b4051805612141a7810b199e0a342e1801680570a2423e843100460a0c015805123120b62028c02b008a121423e843100460a24091814102ea0b62015c28908fa10c40118283069e0d1c02891890b5602ac0158a8c80a30d1c1a7828900be0114132848508fa10c411580230b56048c546811f108200aa022c023004900b6091811e8057032416981fd017607bc15b8ab3099e023a011c05f147a0184034802b0046333c08880e5027a1232011c5ab0512017c011802b0c7e011414680510696018c25f8713106617545208abf0059018e31f8a3d00d2123448191350282070452085ff010602b403184ee810701a489a848d0c7e018400a820b01e20e6c50386450129018e24c815a80a316ac144805f004600ac31f8045051628f4034805904ca16e4123828d050600541ab8051097e0ab415a847103aa42c41e840518c7e13e4028811b02ca085422781cc80a313e40564045869e0de403180448057017c1448023051628f4132806100d20164123828d002a10c423e846d00a2333c2258457039e018c0418199020e00ac11d83d90c3e06fc00b402b802a44d40154063869e05e4031405188fa10c4011828900be0a2c030806900b209942dc8247051a0a0c00a8051224604a409c8449039e018c04184750922071428c91b50489020e09d81cd02ca02b2031c28b0cb61c5406881c30bae1464153405180be0a24011826500d216d42dc828d00c60d3c1a5805108b6124409785190111014600a805f0512008c031834f08da11f4218828b147a0994115823d00d2091c14684b7088e138c041823b07b2180c30f82f7023a056c0b2805103ce10940c14083a26a067c0ad406388fa017c144802305160184034805904ca16d42dc828d050616ac00a8045040a0d5c041806308b6022411d8dff00aa06aa044d1350159018e1ab846d08fa10c4145806100d201641328247088e13d407581770946037c2ea8269027e44d40e080c714561692022c3470e2a03448948a410ba20aec0fe4023804601a402f40238046017c00a8a3d00c201141388261147a18fc2f28247051a0a2423880bd02620d3c06884f91482299404840458046017c31f828d051201bc130828b147a1794123848d017a12fc05385d5148200b42e88063157e0464109825d01ba4a8c1e088151e4e1d9c10d4023890a02fc196828300be098487c80150b72008c1c38061051a175451e85d301d2106c55f8089008a08c423e8ec901b6005a011c28300be098405f832d051628f400a80231c4e0b440de83d8804702fc1ab84bf065a0d9c145828d028605ac87782ef01b6116c01181990589036e05f83570506017c13090f9065a0d9c51e84310bca091c14682890b56069c27181a1023a300c05e80910c06056404a80da82b301bc0eb80310306079c3a3858b102620543da8767003e15d47a04143817e0d5c02f828300c20cb41458a3d051a005488481d3011205642488143089614aa0acc05f00c20a3405f832d0506005451e91090112074c1ab84e30287457462140bf80be1c54894834f06c603442eb83750512018405f8a4108fa10c42f28247051a0246031821304ba037404883c11e4e1554093c207043d037e115823d042e037c070c217074600840a140b58be6038202fc00d016a1ad4244835100be0a240aa816281af122c00640c3818617642c340c39ff23cac12c8fcc816b003402f83050912055413c8283051216ac5e780b503ee1744137834f01ad02d6387918d2312048c2e885d90281017e2dd800d04f2056400684890b6a16ec2dc8305002a032c14580b5002a003402f805702de)) (q (ReplayFast.packedGroup 6 0x11741d083d5071d04765158fdc82373fe47e68667002d046614382890bee396a08bc067162104562d98ab0822701f400780fc81b73b8c776859501b5014e0f290f50602044c0298176822712ac25486db00fa479c14e407fa38a01fa086ce311dca0f3478040f19db23b5c07883bf1db903c61e0828d1c5900860108b5e80c7166c03140d381a6357200ec01d07ae27aa02ec15500b9038e0ed82fe81b73afc77080631d6503561e483bf1ead020e03080828007000c92e40d380061c9205cc003100d01d676984412009008e03a8ffb0046401203ac0751fba0f0c7f04075877e172a039ce970bd63a62001c0030419019603280da8007000c12182ab00ce005403980d30542003c13980750171034e03383c9001e09ca03ac1a900e5000e1558003087610c403a80d501a501d608b80730076055464f829e8007000c3d7800500e9000e27f850101aa104420780030a4a0e3206ac7d90f0e01d668382a880e70a141558075079a09cc2b1810d0d660ed413380731a15034e30680e3082d01d6089820f050a045403a80d304860aac22289c5022d034e21c82aa80eb0aac08a820f014609cc089828501a60a6406a824301e206a41d982672506150495f807481e30ecc133849903e2442a06ac03901e23432069c113050e0a1205cc3b304ce01f40f280d301aa0c0405c835e822b028c13982a107920aaa089c0a304e60f34155405d80ba455200fc55d003e44ec3d885290f75043614282a107960aaa00ec01d161a0abc5a640a78a9e029c94c40898bd6031a037c06f0111042e0759094821306a4147406f80de0f041e68f9c80df394c1df8e4e8017072c0a5800a8003000403741038002042207fc00108390176000805c81eb000410440ef80020e62074c0010819002e000800a811b000404640dd800203fa068c001029902e600080ee816f03748f540218022008405c40b580b603a201fc247001a00fc2a340558bf6048a01fc001021a040c045803f014e091c0068065002a015408980d1021608a429a818b081a122405b848501ea02d2089c08b00aa040c123800d00ca1224091410d848e498a085c0a7048e003409a81151fae3f24762822d1f81041e23c842a8207091c006806501d104060328100814f091c006815d014d04060158863057903a600785fa814f2a4c053824718b603a4819824f1f4503a607480a70202093c7c483cd1ca104061238a9318b603a4053917281d30a1c54940a7848e00340ae8247001a2fc4053825104b60a1c72440d1848e054a053c247014e316c1238bf10019029e128825b01163e041e68f788117091c1824075888e10b2030c07520f20ec48484047901e001e3b98769000d009666980e880133fe42b78fe8800308f40308103004a34e4129800118a60a1c00440018002040c1e08d46804b011c02d8025020e022c06880a70201011e023800f020f040c1e98000808f022c023410380ce37dc1b483631689018600080610206041c0b383cb1c19041e0818d530dd21b5c0838cf5051217e408582631a41042e1b3836906c636349358b4500ca44d2083c001020601846a9823d04560da41b1821904920f2c70681b504ca033a081c23d0002354c0838cf504920184045822b06ca0da41b181031c42033c132810b06ae0ae454a410b811620640e34103847a00046a9810719ea07743b2873b049232e40308033011608ac1b2836906c611140678a9504ca0a0c15c8d2d06ae0a4c0bd81030681041e000806101160a2454a406198f6011e0688060801308f42b8800105ae041c023810100720884068875d190a315c3b482e30011041e11780d10201041601f81c881f7116457e406b80ce01aa004c76b001208da078c55b19c61f7a075c0eb07660eb482540eb969241da074c553254501d61df807481cf00ec13640e5879a0512070c3bf077a0ea484040df81be3d642a98f4081bf15542b0904a818f00e42aa8257024d010622a80d1025a01040d280c7151501be309806e81bb115421e40db820a03460aa8ccf0346034436f86e90dae1b941b1828d028d03461438155001a49d40c0823c816315544858c58812b035406980b104460252067c02b00b623b2066cbb700b62832065c34f1549031e032815102920422062c445069102fe130800c8087010c62c40bd807a42fa05dc555040e229a056c499066d029e13183048147019c007409f84c20c1204ac2650019024e123800c802f030c00b4091826a0032047d0c908ae3342044cf85169e3e2a042c1890829018e2bc80628107413481d83b7209101d61e4848e80e7016c0074071a1160ecc839406f88ce12ea031c293009608d2030c2870201017e4e68f4080ab0c8c5a98ff904a63dc2028c4fb2221013e04283a2808b48d47ea903304ae3cf2018cfe514563cc2016c1a3236500ae13b811280470ef47f2401ba39a074200bcff9019e3fa2007c01500461ad42db85bd0d620ae423d805f00460ae400786b906a20a34056806902e9003e01180150d621aac144805f057209941c484030b7a1ae42db828d002e003c039824c801f08ac11e838909ce05fc122819b001e006c134402380be008c144802b0ac600b4012918123e209942cf822b047a03fa016c0230916017c011870d2252005406685b50056158c310828d05060a242d5802d04ca121c241805900c2) (ReplayFast.packedGroup 6 0x2fe03381b6817b019c0814015802a039a05bc067030902ce03385908163019c15e40ab80ce0302054c0670265029603384b68143019c079409f80ce09ba04ec01507f5025603381f68127019c5a2409180ce4afa047c06701390226033887080e7019c436406d80ce2802032c0671425018e03389c880b7019c4f1404b80ce27ba021c06713b100560338014807318a41c0401980ca065c0c68062802f001474180171c8239dc0518e9901123a5a00bc005000e00e403482631cd6097c0028019016a028c0398017197e2a841a8817121a611ca01cc0051d2e028c025825b007e027c7354019826a006466780390085006671880190146026200cc0430122098c048805b1d2e010c2b38453048e006433281351cee39ac18781171c9e3a0c0f18409087611747498373091a0b7424e849913b9016e021801904c611ca021c05b1c8200640218e6b0cca001474b8e77146e3a0c2188089018e372c74c405b803211cc021c0430146206404c404b800a17ec0398afc8087010c0254019800a001c064401180220064035404b9d36390473b8b551c61010e05181b5013100e61448098800f120c2438067091602d402d8117000e028c01c815f168900e61a78351050e010a003c0a30916016c08b8067001a016403680b5048e120c01a804b000e0a1c31b4007801a091c03386650bd61014407827b000e0a1c08881a70131001e2f5808f000e3ec401c8ec0811f045c7be80391d69012e3329069212a024c7ce856f101e012c3b48c9d04f63eea02dc48b001a02d41238483006a199402d80a3011e41a484a85af1eb5023e051800d048e019c1e480950bd610145d188150ece1d8c02f8b5b01aa07940fc8109011e02b40d94095801a091c7ac908f021618dc51581f903ca023c084843b015a2752049d06924f24252047ceff1d5616bc778408d877e275c1de80271ebe03cc757405b890e00f603380aa806b122c01a803d050e00d43328fe31fb215bc04981ed1e4d00d605a8067090e00b40918483001a019c05184591746091c8e2805b168a0dac192883b069e06c421490c905823afc7758eed006a3acc08b81e5051d016e8e2800d00ce0fb40e29237168900e600a800d17960d3c50d8b45044a089c11c8038808713e404c4035a566001c3bf402d800a00b401a80a3209602d422c8afd04ae00fc1668f40806b02d401a802d00ce2d140024035848e40dc0028035202a028c1318261209a11647a0904b01be3e14951880f102a001c3b38fb31b460a0473b403580d2091c016903700ce0014825856f068e016c7a080df006a06dc33281ec806b40dc825856f008619941848b69011a34a401a8ee48087412c00280a308b2010c2d68ee5011e413a02dc005059a0a24143827b1f0a41348258e7704663eca016c02d00b6098c182805b80b600b400280a118b60252050d015000a096c8254095816a03ea02dd037052200b4825856f048e001412f8f85035a1da440780a700b500b605080691e8202841238095206e028c03380052096116405d802d1dc9028602d85ab0bf63d042d58005060a405412a80fa812b4714051807a811b40dc67f904a80b7028c826405180a2005a015c0b300b600aa014c0290009022e09191070105021635b8d00800705841ae83170de207843258121234631cc3c08a2101a61cfc2c085830c4602840528797000607642cc836c80ff0d1c03f407b88be0a3a028c401178d00e68d5827501c5009601c8f6500a2045c7d2905f21524264838900d007e17bc1e080251d4a0a4c13e8fbe80a3014481a806900ce42a42449099201a17ec12d81f680af1214083405180ae00e47b2806700d900e6028903502ba00e2028c219201a0954028905f0ec61d7c38f90a921324a9c8384039a0be00e480680bf1f4a42a42b8852d213101de03b835500f62c042698af480f72c04266807988fa2bea03bc07715f62a9426a847d15e901de2678aa480bb115402e400b8386002a030c0e100c101b6131810480c70c04046400188920002029c257016100060e980008087096494a82de801f003c017c06703c9003e033800f005e042c07590850752416a017c043000a010c033917900f201dc03d806d005e091c029826101a2003c01685550e8e02143af871f014e018c83c40858ec6229c06d4053851a03f2021c06722f200bc042811300f201dc123826101a2003c016805300720efc02185710a7d014e04583ad1f16014c776408b9dc6014c7c1408580ce003c1dd406380c641a47c88ef300a715c402940638ade02140318fbb00a63b0a042cf9d1d72014e01a8042805f0c048bc850900ee01e40744017971e172453c4009810a062471e802f1d51001600b815d011600341318f2b023a3f7400b80051d9611145ab88191ff900160338155000a3ff40048017802e0a1c01ec0a30be1002622b811106aa1dda002c1551fba003412381191e5606e401e81551fd200247fc8fdd06fa00341238f2b002e07ec04f8157001e00143b48f711f863fec3f681ad0c120ecc08a4017802e03dc0d180f7002e055400687dd007a02f404a80a900a61684011409582aa115404a80b681ef005c0aa8ccf0499005e06180171d95007e333801e802f3cac7ee876302363ff43ae800501ee005c332811d08622d5c21d8ff50c263fa40048ce7077617c4651849900fa))) (q (q (ReplayFast.packedGroup 5 0xa1c2f683bf00a600bc04e817b01b206bc2188445004a00bc05183550072001c31f405387520efc842906500be15bc02983ba80ab00b40518f5b00be015406a403f81460a1c01f404b84b6001201fc0170ab218dc0868639079a1114062906900961ec4242871f022e00fc95140138116028c0098abd050e017c063810a80273254222801280ab06a401740518932328c057854102f9013e05a8050809702d45d14049816a02fa023c0b50165010e05a8094807b02d404f4039806200147f283a91fe617c40508022806300c405a80690072122404a800480733f94769815d2012011428d803d201a01a49314031801a00e41238fe51da600c403a843b200217c41dd802f015a042201ec0c50f6e1ec43b3871f007a003412383a71e62098c12f8fd503223dd201ec135045a3f1c5118057200100e614385f080570e8c027808101d20042001c0031f92028c07e901b014600b480e8f3704ae0f1c73385eb092a028407880bb2021000e00180a32039000e7e480391f5e000c12f8f79203615c401540039f9200b401c800d00064624244801a807309f413f8b468057011c0534029816a00f200ec0b5005100060e180008037028c02a4013991a004c768400380062b8c01c801d0006006c0158351160100e600180cb019d0076001802b068e2bba00dc00300860adc57e801b10c600e4076801c8073000c02182b715fa006c43181e102f6035c06486f1056601dc05b8481009218a4055401b82c21a0c021800301ae03245278039003601e457a404380b6000e06b802b069e0d441a380b1019204042f28003055e01b4032804300e60224031868302c2258c01c80a9009611f4066404b83be1bc426881d10ff61fdc1648e1504021e5c04686230c4e03e41b692450c920b2c1358296800700ac08080d701920d1c1a8834f15662cbc47f804b1682296c34181610072000c0548b3708d603b459d40398de200e2046c68306c21e5c05c829506d9022e83584451de101ae01d806a8027004c002400f816a034c068809f001e022c1aa808d05e6122436980d301260a0468482a48127034c04980d0811b19e4045c08b000e0342045c08d001e0d5414080d301a206a40ce80a30a3e024c5d591890115023600780970502034c06881930352028c0499189016615a40419107053a2d7c29d80ef0472119404640d3869e003a068c00f0352028c011400f8076003a046c0f5094a441a03ec0b50125003e181800f011e01f4051828700bf2ee402f406780ce0232014c0670051014603380508117019c045405d80ce017200ec0670039002e033800a80ab019c02a404180ce0102060c06702c9) (ReplayFast.packedGroup 4 0x7c31c400b800e000c002801d238a000406480a3002e00b455e83cd005612f42298084800f028c0008098800b0d4400180a3000200341bc8485024a0262001c00300d2000400b802d0146001400383cd20d2002c147807f00f5002e002863701322af41238017005a097c131802100de0d3c5a3837906a201248b88adb01360b8401f8c8d01ca078a001c0010146001455e800304be008403e4003851e15ac03e4001801e000c00a8001007a0012000c003005a0a1c02a8015014600ec1238069145610c400d802f0016020c86f843b00e2029400280bd0002004a00dc00300d20054051828703521254002800700fa352489a4015801e000c051828701860a1c02a802d145610c41a7837906a200bc27c808280170244087400380460164034800b001e000c00d8487004a0054023402581220d3c027401b8016003c001802300b201a400d801501220d3c01a80c08047003400cc4890051002e1df802500320a1c0054019804a0ef41df80a300c241b4851802f0ade00641438f0d1ebe00dc2968022801700ec00580a3006205742448045008500c601d801100d6023c02680fe804b028c14385ed048e0ef41d483bf004a019c3b1875f0e3e00e4018805300820182029c1a3005d00c677992a7006100e678890a301424212012c0a300b2)) (q (ReplayFast.packedGroup 2 0x98413180a3010e18dc03785f1004e15c429681b50011001e0018029000e121c002806900060de402740078002028c5a34005801a0064001c003060a028c0008b4701460004002804b0c6d0016001800700ba001400e91c5014600b400080170066002c24184770916004455e8637145204dc02880dd01ca) (ReplayFast.packedGroup 0 0x40018005000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27856 : (runProg 6 (evenMask 217) (s27856,get4 s27856 0) p27856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5926 := (m.poolC false [39] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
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
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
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
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h26 h38 h68 h86 h88 h90 h94 h100 h102 h108
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u30 := (R u94 Z1500 94)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u100 (R u68 Z1853 68) 100) 108)
  have u98 := (R u108 (R u100 (R u68 Z1859 68) 100) 108)
  have u104 := (R u108 (R u100 (R u68 Z1862 68) 100) 108)
  have u116 := (R u108 (R u100 (R u68 Z1864 68) 100) 108)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3763,(R Z7555 u88 88),(R u1 Z3 1)⟩,⟨(R u79 Z793 79),(R (R Z4814 u26 26) u90 90),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z2046 38),Z5833,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u116 116),Z6666,(R (R (R Z2911 u88 88) u104 104) u116 116),(R (R (R Z2911 u88 88) u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z233 65),Z4024,Z7813,(R u65 Z233 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),Z4984,(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨(R u108 Z2281 108),Z6095,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨(R u63 Z3127 63),(R Z7001 u99 99),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4314 u26 26) u90 90),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1393,(R (R Z5234 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6238 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7156 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z689,Z4548,Z689,Z689⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5529 u26 26) u90 90),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2656,(R Z6460 u99 99),Z2656,Z2656⟩,⟨Z3546,Z7341,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3829,(R Z7660 u104 104),(R u65 Z28 65)⟩,⟨(R Z888 u26 26),Z4853,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2121,Z5864,Z2121,Z2121⟩,⟨Z2965,(R Z6706 u116 116),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z305 15),Z4080,(R Z7841 u116 116),(R u15 Z305 15)⟩,⟨Z1155,Z5054,Z1155,Z1155⟩,⟨Z2330,(R Z6132 u98 98),Z2330,Z2330⟩,⟨Z3198,Z7033,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4374 u26 26) u90 90),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1429,Z5297,Z1429,Z1429⟩,⟨(R u49 Z2509 49),(R Z6294 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3324,(R Z7188 u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u94 Z713 94),Z4664,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R Z1919 u102 102),(R (R Z5568 u26 26) u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2732 113),(R (R Z6544 u98 98) u104 104),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3614,Z7394,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R (R Z7745 u98 98) u116 116),(R u65 Z66 65)⟩,⟨Z966,Z4898,Z966,Z966⟩,⟨Z2154,Z5951,Z2154,Z2154⟩,⟨(R Z3015 u90 90),(R Z6910 u104 104),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z353,(R (R Z4136 u26 26) u90 90),Z353,Z353⟩,⟨(R Z1204 u22 22),(R (R Z5108 u26 26) u90 90),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u38 Z2356 38),Z6166,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3235 63),(R Z7075 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R (R Z589 u4 4) u44 44),(R (R Z4412 u26 26) u90 90),(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u94 Z1479 94),(R (R Z5430 u26 26) u90 90),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2534 113),(R (R Z6364 u88 88) u98 98),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3433,(R (R Z7250 u98 98) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z742 79),Z4724,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u38 Z1937 38),(R (R Z5586 u26 26) u90 90),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2806,(R (R Z6575 u99 99) u104 104),Z2806,Z2806⟩,⟨Z3649,(R Z7489 u88 88),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z183 68) 100),Z3950,(R (R Z7769 u99 99) u104 104),(R u100 (R u68 Z183 68) 100)⟩,⟨(R u68 Z1004 68),Z4961,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2212 u44 44),(R Z6063 u98 98),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3063 127),(R (R Z6956 u88 88) u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z423 1),Z4196,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1341,Z5189,Z1341,Z1341⟩,⟨Z2380,(R Z6200 u99 99),Z2380,Z2380⟩,⟨(R u127 Z3257 127),(R (R Z7128 u98 98) u99 99),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4470,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5506,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R Z6412 u98 98),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,(R Z7290 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z760 15),Z4769,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2001,Z5739,Z2001,Z2001⟩,⟨(R u127 Z2852 127),Z6624,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3716,(R (R Z7527 u88 88) u98 98),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3771,(R (R Z7564 u88 88) u116 116),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4820 u26 26) u90 90),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2084,Z5840,Z2084,Z2084⟩,⟨(R u49 Z2921 49),Z6671,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z244,Z4036,(R (R Z7820 u104 104) u116 116),Z244⟩,⟨(R u94 (R u86 Z1120 86) 94),Z5008,(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z6100,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨(R u63 Z3140 63),Z7010,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z496,Z4324,Z496,Z496⟩,⟨Z1401,Z5245,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6248,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),Z7162,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4624,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u38 Z1729 38),(R (R Z5535 u26 26) u90 90),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2669,Z6472,Z2669,Z2669⟩,⟨Z3559,(R (R Z7359 u98 98) u116 116),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3842,(R (R Z7670 u104 104) u116 116),(R u65 Z32 65)⟩,⟨(R Z914 u90 90),Z4857,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z2131,Z5870,Z2131,Z2131⟩,⟨Z2977,Z6884,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z318 15),Z4100,(R Z7852 u116 116),(R u15 Z318 15)⟩,⟨(R Z1180 u88 88),Z5065,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2343,Z6140,Z2343,Z2343⟩,⟨(R Z3203 u30 30),(R Z7043 u98 98),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4390 u26 26) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1441 u90 90),Z5308,(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u49 Z2515 49),Z6318,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3335,(R (R Z7206 u88 88) u99 99),Z3335,Z3335⟩⟩,⟨⟨(R u94 Z717 94),Z4680,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u38 Z1925 38),(R (R Z5572 u26 26) u90 90),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u113 Z2745 113),(R Z6555 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3618,(R (R Z7401 u88 88) u98 98),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3876,(R (R Z7750 u98 98) u104 104),(R u1 Z101 1)⟩,⟨Z971,(R (R Z4907 u26 26) u90 90),Z971,Z971⟩,⟨(R u108 Z2165 108),Z6034,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3023 63),Z6920,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z374 u4 4),Z4148,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1248,(R (R Z5113 u26 26) u90 90),Z1248,Z1248⟩,⟨Z2360,Z6172,Z2360,Z2360⟩,⟨(R u63 Z3242 63),(R Z7087 u88 88),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4420 u26 26) u90 90),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u94 Z1530 94),Z5457,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2538 113),(R (R Z6376 u88 88) u104 104),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,(R Z7256 u98 98),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4737 u26 26) u90 90),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u38 Z1941 38),Z5606,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z2820 63),(R Z6588 u99 99),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3677,(R (R Z7502 u88 88) u98 98),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z187 68) 100),Z3984,(R (R Z7780 u99 99) u104 104),(R u100 (R u68 Z187 68) 100)⟩,⟨Z1037,Z4965,Z1037,Z1037⟩,⟨(R Z2241 u99 99),(R Z6068 u99 99),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R Z3092 u44 44),Z6974,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4206,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1364,Z5218,Z1364,Z1364⟩,⟨Z2387,(R Z6207 u104 104),Z2387,Z2387⟩,⟨(R u127 Z3261 127),(R Z7133 u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4494,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5514 u26 26) u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6423 u104 104),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3498,(R Z7307 u88 88),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z764 15),Z4777,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R (R Z2025 u99 99) u104 104),Z5748,(R (R Z2025 u99 99) u104 104),(R (R Z2025 u99 99) u104 104)⟩,⟨Z2871,(R Z6631 u104 104),Z2871,Z2871⟩,⟨Z3733,(R (R (R Z7532 u88 88) u99 99) u104 104),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3794,(R (R Z7643 u98 98) u99 99),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z4824 u26 26) u90 90),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2105,Z5846,Z2105,Z2105⟩,⟨(R u113 Z2943 113),Z6695,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z268 u22 22),Z4056,(R Z7828 u104 104),(R Z268 u22 22)⟩,⟨Z1129,Z5030,Z1129,Z1129⟩,⟨Z2300,Z6112,Z2300,Z2300⟩,⟨(R u127 Z3162 127),Z7015,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z508 u90 90),Z4344,(R Z508 u90 90),(R Z508 u90 90)⟩,⟨Z1411,Z5266,Z1411,Z1411⟩,⟨(R Z2476 u44 44),(R Z6260 u99 99),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3297 127),(R Z7170 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z704,Z4636,Z704,Z704⟩,⟨(R Z1788 u36 36),(R (R Z5540 u26 26) u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2673 u36 36),Z6488,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3575,(R Z7368 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,Z7683,(R u1 Z41 1)⟩,⟨Z935,Z4880,Z935,Z935⟩,⟨Z2136,Z5890,Z2136,Z2136⟩,⟨Z2994,(R Z6894 u104 104),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z334 79),Z4112,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1189,Z5070,Z1189,Z1189⟩,⟨Z2348,Z6148,Z2348,Z2348⟩,⟨(R u94 Z3218 94),(R Z7054 u88 88),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4398 u26 26) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1446 u90 90),(R (R Z5420 u26 26) u90 90),(R Z1446 u90 90),(R Z1446 u90 90)⟩,⟨(R u113 Z2525 113),Z6344,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,(R Z7213 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z728 15),Z4696,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u38 Z1929 38),(R (R Z5577 u26 26) u90 90),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 Z2767 38),(R (R Z6560 u98 98) u116 116),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3633,(R Z7427 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3881,(R Z7755 u98 98),(R u68 (R u65 Z117 65) 68)⟩,⟨Z977,Z4924,Z977,Z977⟩,⟨Z2172,Z6044,Z2172,Z2172⟩,⟨(R u63 Z3037 63),(R Z6929 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z379 u4 4),Z4168,(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1274,Z5145,Z1274,Z1274⟩,⟨Z2364,Z6182,Z2364,Z2364⟩,⟨(R u127 Z3249 127),(R (R Z7092 u88 88) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4444,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u94 (R u86 Z1541 86) 94),Z5462,(R u94 (R u86 Z1541 86) 94),(R u94 (R u86 Z1541 86) 94)⟩,⟨(R u49 Z2543 49),(R Z6388 u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,(R Z7269 u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z750 79),Z4747,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1945 38),Z5725,(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u127 Z2834 127),(R Z6596 u99 99),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3686,(R Z7508 u88 88),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z3995 u26 26) u90 90),(R Z7796 u99 99),(R u1 Z206 1)⟩,⟨(R Z1048 u22 22),(R (R Z4971 u26 26) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6079,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨(R u108 Z3100 108),Z6980,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u65 Z449 65),Z4226,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1371,(R (R Z5224 u26 26) u90 90),Z1371,Z1371⟩,⟨(R Z2396 u102 102),Z6218,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3265 63),(R (R Z7138 u99 99) u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4522,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1630 u30 30),(R (R Z5519 u26 26) u90 90),(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u49 Z2598 49),(R Z6438 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3506,(R (R Z7313 u88 88) u104 104),Z3506,Z3506⟩⟩,⟨⟨(R u15 Z768 15),Z4800,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z2032 38),Z5817,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2880,(R (R Z6642 u104 104) u116 116),Z2880,Z2880⟩,⟨Z3739,(R Z7542 u88 88),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3813,(R Z7648 u98 98),(R u65 Z24 65)⟩,⟨Z864,Z4835,Z864,Z864⟩,⟨Z2110,Z5857,Z2110,Z2110⟩,⟨(R u113 Z2955 113),Z6700,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z4068 u26 26) u90 90),(R Z7832 u104 104),(R u86 Z285 86)⟩,⟨Z1136,Z5042,Z1136,Z1136⟩,⟨Z2326,Z6120,Z2326,Z2326⟩,⟨Z3175,(R Z7020 u104 104),Z3175,Z3175⟩⟩,⟨⟨Z512,Z4360,Z512,Z512⟩,⟨Z1425,Z5292,Z1425,Z1425⟩,⟨(R u108 Z2492 108),(R Z6282 u116 116),(R u108 Z2492 108),(R u108 Z2492 108)⟩,⟨Z3316,(R Z7178 u98 98),Z3316,Z3316⟩⟩,⟨⟨(R u94 Z709 94),Z4652,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u38 Z1875 38),(R (R Z5563 u26 26) u90 90),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2713 49),(R Z6538 u98 98),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3593,(R Z7379 u104 104),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3861,(R (R Z7740 u98 98) u99 99),(R u1 Z45 1)⟩,⟨Z948,Z4885,Z948,Z948⟩,⟨Z2144,(R Z5918 u99 99),Z2144,Z2144⟩,⟨Z3008,(R Z6903 u88 88),Z3008,Z3008⟩⟩,⟨⟨(R u79 Z343 79),Z4132,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1199,(R (R Z5102 u26 26) u90 90),Z1199,Z1199⟩,⟨Z2352,(R Z6158 u116 116),Z2352,Z2352⟩,⟨(R u94 Z3223 94),Z7066,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨Z577,(R (R Z4404 u26 26) u90 90),Z577,Z577⟩,⟨(R Z1468 u30 30),(R (R Z5426 u26 26) u90 90),(R Z1468 u30 30),(R Z1468 u30 30)⟩,⟨(R u113 Z2529 113),(R Z6354 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3417,(R Z7231 u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z734 15),Z4712,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1933 38),(R (R Z5582 u26 26) u90 90),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u86 Z2792 86),(R Z6566 u98 98),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3642,(R (R Z7471 u104 104) u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z177 68) 100),Z3886,(R Z7765 u98 98),(R u100 (R u68 Z177 68) 100)⟩,⟨Z985,Z4935,Z985,Z985⟩,⟨Z2181,Z6052,Z2181,Z2181⟩,⟨(R u127 Z3051 127),(R Z6951 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z406,Z4180,Z406,Z406⟩,⟨(R Z1283 u90 90),Z5179,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u38 Z2368 38),(R Z6194 u98 98),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3253 127),(R Z7111 u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u108 (R u68 Z609 68) 108),Z4458,(R u108 (R u68 Z609 68) 108),(R u108 (R u68 Z609 68) 108)⟩,⟨Z1553,Z5496,Z1553,Z1553⟩,⟨(R u49 Z2547 49),(R Z6398 u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R (R Z7275 u104 104) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4754 u26 26) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1983,Z5731,Z1983,Z1983⟩,⟨(R u127 Z2846 127),(R Z6604 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3699,(R (R (R Z7522 u88 88) u98 98) u99 99),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4006,(R Z7801 u104 104),(R u65 Z225 65)⟩,⟨Z1075,(R (R Z4976 u26 26) u90 90),Z1075,Z1075⟩,⟨(R u108 (R u100 Z2277 100) 108),Z6088,(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨(R u108 Z3116 108),(R Z6997 u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z460,Z4248,Z460,Z460⟩,⟨Z1388,(R (R Z5230 u26 26) u90 90),Z1388,Z1388⟩,⟨(R Z2400 u102 102),Z6228,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3269 63),Z7151,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4536,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1657 u88 88),(R (R Z5525 u26 26) u90 90),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2610 49),Z6448,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3536,(R Z7333 u98 98),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z788 79),Z4809,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2039,Z5824,Z2039,Z2039⟩,⟨(R (R Z2907 u88 88) u116 116),(R Z6647 u104 104),(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3759,(R (R (R Z7549 u88 88) u104 104) u116 116),Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R Z7556 u88 88),(R u1 Z5 1)⟩,⟨(R u79 Z794 79),(R (R Z4815 u26 26) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2050,Z5834,Z2050,Z2050⟩,⟨Z2912,Z6667,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z237 65),Z4028,Z7814,(R u65 Z237 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),Z4989,(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6096,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u63 Z3128 63),(R (R Z7002 u99 99) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z4315 u26 26) u90 90),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1394,Z5236,Z1394,Z1394⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6239 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3274 63),(R Z7157 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z692 u30 30),Z4550,(R Z692 u30 30),(R Z692 u30 30)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5530 u26 26) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2662,Z6464,Z2662,Z2662⟩,⟨Z3547,(R Z7354 u98 98),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3830,Z7665,(R u65 Z29 65)⟩,⟨(R (R Z889 u22 22) u26 26),Z4854,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2125,Z5865,Z2125,Z2125⟩,⟨Z2966,Z6710,Z2966,Z2966⟩⟩,⟨⟨(R u15 Z308 15),Z4092,(R Z7849 u116 116),(R u15 Z308 15)⟩,⟨(R Z1176 u88 88),Z5058,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2331,(R Z6134 u99 99),Z2331,Z2331⟩,⟨(R Z3200 u30 30),(R Z7034 u116 116),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z529 15),(R (R Z4376 u26 26) u90 90),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1437,Z5299,Z1437,Z1437⟩,⟨(R u49 Z2510 49),Z6298,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3325,(R Z7202 u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u94 Z714 94),Z4672,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R Z1920 u102 102),(R (R Z5569 u26 26) u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2738 113),(R Z6546 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R Z7395 u116 116),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3873,(R Z7746 u98 98),(R u65 Z67 65)⟩,⟨Z967,Z4899,Z967,Z967⟩,⟨Z2155,Z6030,Z2155,Z2155⟩,⟨(R Z3016 u90 90),(R Z6914 u116 116),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z356,Z4140,Z356,Z356⟩,⟨(R Z1205 u22 22),(R (R Z5109 u26 26) u90 90),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u38 Z2357 38),Z6167,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3237 63),Z7080,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4414 u26 26) u90 90),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u94 Z1480 94),Z5432,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2535 113),(R Z6370 u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3434,(R Z7253 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z743 79),Z4732,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u38 Z1938 38),Z5601,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u63 Z2811 63),(R (R Z6576 u99 99) u104 104),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3651,(R (R Z7494 u88 88) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 Z184 68),Z3974,(R Z7770 u99 99),(R u68 Z184 68)⟩,⟨(R u68 Z1010 68),Z4962,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2214 u44 44),(R Z6064 u98 98),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3068,(R Z6957 u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4198 u26 26) u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1343,(R (R Z5208 u26 26) u90 90),Z1343,Z1343⟩,⟨Z2381,Z6202,Z2381,Z2381⟩,⟨(R u127 Z3258 127),(R Z7129 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4472,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5508,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2572 113),(R Z6414 u99 99),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3493,(R Z7291 u116 116),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4770 u26 26) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2002,Z5740,Z2002,Z2002⟩,⟨Z2855,Z6627,Z2855,Z2855⟩,⟨Z3718,(R (R (R Z7528 u88 88) u98 98) u116 116),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3773,(R (R Z7565 u88 88) u116 116),(R u1 Z10 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4821 u26 26) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2086,Z5841,Z2086,Z2086⟩,⟨(R u49 Z2930 49),Z6672,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z247,Z4038,(R Z7821 u104 104),Z247⟩,⟨(R u86 Z1121 86),Z5009,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z6102,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨(R u127 Z3151 127),Z7012,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z503,Z4327,Z503,Z503⟩,⟨Z1402,Z5261,Z1402,Z1402⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6254 u98 98),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7167 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4628,(R Z697 u30 30),(R Z697 u30 30)⟩,⟨(R u38 Z1730 38),(R (R Z5537 u26 26) u90 90),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R Z2670 u36 36),Z6478,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3560,(R Z7360 u98 98),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3847,(R Z7671 u104 104),(R u65 Z34 65)⟩,⟨Z917,Z4858,Z917,Z917⟩,⟨Z2133,Z5879,Z2133,Z2133⟩,⟨(R Z2989 u26 26),(R Z6887 u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u15 Z320 15),Z4104,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1181,Z5066,Z1181,Z1181⟩,⟨Z2344,(R Z6143 u104 104),Z2344,Z2344⟩,⟨(R u94 Z3212 94),(R Z7046 u104 104),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4392 u26 26) u90 90),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1442 u90 90),Z5309,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u49 Z2516 49),Z6334,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3341,(R (R Z7208 u88 88) u104 104),Z3341,Z3341⟩⟩,⟨⟨Z719,Z4684,Z719,Z719⟩,⟨(R u38 Z1926 38),(R (R Z5573 u26 26) u90 90),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z2753,(R Z6556 u98 98),Z2753,Z2753⟩,⟨Z3619,(R (R Z7408 u88 88) u116 116),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3878,(R (R (R Z7751 u98 98) u104 104) u116 116),(R u1 Z104 1)⟩,⟨Z972,Z4910,Z972,Z972⟩,⟨(R u108 Z2166 108),Z6036,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3024 63),(R Z6922 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z375 u4 4),Z4158,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨(R Z1259 u26 26),(R (R Z5114 u26 26) u90 90),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2361,Z6174,Z2361,Z2361⟩,⟨(R u63 Z3244 63),(R (R Z7088 u88 88) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u108 (R u68 Z600 68) 108),Z4424,(R u108 (R u68 Z600 68) 108),(R u108 (R u68 Z600 68) 108)⟩,⟨(R u94 (R u86 Z1534 86) 94),Z5458,(R u94 (R u86 Z1534 86) 94),(R u94 (R u86 Z1534 86) 94)⟩,⟨(R u113 Z2540 113),(R Z6378 u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,(R (R Z7258 u99 99) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z747 79),Z4740,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1942 38),Z5628,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2823 63),(R (R Z6590 u99 99) u116 116),(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3680,(R Z7504 u88 88),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 Z188 68),Z3992,(R (R Z7781 u99 99) u104 104),(R u68 Z188 68)⟩,⟨Z1038,(R (R Z4966 u26 26) u90 90),Z1038,Z1038⟩,⟨(R u108 Z2269 108),Z6071,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3093,(R Z6975 u104 104),Z3093,Z3093⟩⟩,⟨⟨(R u65 Z441 65),Z4208,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1366,Z5219,Z1366,Z1366⟩,⟨Z2390,(R Z6208 u104 104),Z2390,Z2390⟩,⟨(R u127 Z3262 127),(R (R Z7134 u98 98) u116 116),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z643,Z4496,Z643,Z643⟩,⟨Z1606,(R (R Z5515 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2594,(R Z6424 u104 104),Z2594,Z2594⟩,⟨Z3500,(R Z7308 u88 88),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z765 15),Z4780,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2027 u104 104),Z5749,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2872,(R Z6632 u104 104),Z2872,Z2872⟩,⟨Z3735,(R (R Z7533 u88 88) u99 99),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,(R Z7644 u98 98),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4825 u26 26) u90 90),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2107,Z5847,Z2107,Z2107⟩,⟨(R u113 Z2946 113),Z6696,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z275,Z4062,(R Z7829 u104 104),Z275⟩,⟨Z1130,Z5032,Z1130,Z1130⟩,⟨Z2316,(R Z6114 u88 88),Z2316,Z2316⟩,⟨(R u127 Z3163 127),(R Z7016 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z509 u90 90),Z4348,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1412,Z5285,Z1412,Z1412⟩,⟨(R Z2477 u44 44),Z6264,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3298 127),(R Z7171 u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u94 Z705 94),Z4638,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R Z1789 u36 36),(R (R Z5541 u26 26) u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2700,(R (R Z6534 u98 98) u99 99),Z2700,Z2700⟩,⟨Z3578,(R Z7370 u104 104),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R Z7685 u116 116),(R u1 Z42 1)⟩,⟨Z939,Z4881,Z939,Z939⟩,⟨Z2141,Z5903,Z2141,Z2141⟩,⟨Z2997,Z6895,Z2997,Z2997⟩⟩,⟨⟨(R u79 Z335 79),Z4116,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1190,(R (R Z5088 u26 26) u90 90),Z1190,Z1190⟩,⟨Z2349,Z6154,Z2349,Z2349⟩,⟨Z3220,(R Z7058 u98 98),Z3220,Z3220⟩⟩,⟨⟨Z562,(R (R Z4400 u26 26) u90 90),Z562,Z562⟩,⟨Z1447,(R (R Z5423 u26 26) u90 90),Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6346,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R Z7214 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z730 15),Z4700,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1930 38),(R (R Z5578 u26 26) u90 90),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2775 u22 22),(R Z6562 u98 98),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3637,(R (R Z7446 u98 98) u104 104),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3882,(R Z7758 u98 98),(R u68 Z173 68)⟩,⟨Z979,Z4926,Z979,Z979⟩,⟨(R u108 Z2174 108),(R Z6046 u88 88),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3045 127),Z6930,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u68 Z380 68),Z4170,(R u68 Z380 68),(R u68 Z380 68)⟩,⟨Z1277,Z5166,Z1277,Z1277⟩,⟨(R u38 Z2365 38),Z6184,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3250 127),(R Z7093 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u68 Z605 68),Z4448,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u94 Z1542 94),Z5484,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2544 49),(R (R Z6390 u88 88) u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,Z7270,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z751 79),Z4748,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1948 38),Z5728,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R u127 Z2837 127),(R Z6598 u99 99),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3688,(R (R Z7509 u88 88) u116 116),Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),(R (R Z3996 u26 26) u90 90),(R Z7797 u104 104),(R u1 Z212 1)⟩,⟨(R u86 Z1051 86),(R (R Z4972 u26 26) u90 90),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2274 108),Z6080,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u108 Z3107 108),Z6981,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4236,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1375,(R (R Z5227 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2397,Z6220,Z2397,Z2397⟩,⟨(R u63 Z3266 63),(R Z7143 u99 99),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4524,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1631,(R (R Z5520 u26 26) u90 90),Z1631,Z1631⟩,⟨(R u49 Z2606 49),Z6442,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3517,(R (R Z7317 u88 88) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z785 79),Z4802,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u38 Z2033 38),Z5819,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2881,(R (R Z6643 u104 104) u116 116),Z2881,Z2881⟩,⟨Z3741,(R Z7544 u88 88),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3823,(R (R Z7649 u98 98) u116 116),(R u65 Z25 65)⟩,⟨(R (R Z885 u22 22) u26 26),Z4838,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2115,Z5858,Z2115,Z2115⟩,⟨(R u113 Z2956 113),(R Z6702 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u86 Z287 86),Z4072,Z7838,(R u86 Z287 86)⟩,⟨Z1142,Z5045,Z1142,Z1142⟩,⟨Z2327,Z6122,Z2327,Z2327⟩,⟨Z3177,(R Z7021 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z513 15),Z4368,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1426,Z5294,Z1426,Z1426⟩,⟨(R u108 Z2493 108),Z6286,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨Z3317,Z7180,Z3317,Z3317⟩⟩,⟨⟨Z710,Z4656,Z710,Z710⟩,⟨Z1911,(R (R Z5564 u26 26) u90 90),Z1911,Z1911⟩,⟨(R u49 Z2719 49),(R Z6539 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3595,(R (R Z7380 u104 104) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3863,(R (R Z7741 u98 98) u104 104),(R u68 (R u65 Z62 65) 68)⟩,⟨Z952,Z4886,Z952,Z952⟩,⟨Z2145,(R Z5926 u104 104),Z2145,Z2145⟩,⟨Z3012,Z6905,Z3012,Z3012⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4133 u26 26) u90 90),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1200,(R (R Z5103 u26 26) u90 90),Z1200,Z1200⟩,⟨(R u38 Z2353 38),Z6162,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3224,Z7067,Z3224,Z3224⟩⟩,⟨⟨(R Z586 u4 4),(R (R Z4406 u26 26) u90 90),(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R Z1470 u30 30),(R (R Z5427 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2530 113),(R Z6356 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3418,(R Z7235 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z735 15),Z4716,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u38 Z1934 38),(R (R Z5583 u26 26) u90 90),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u86 Z2794 86),(R Z6567 u98 98),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3644,(R Z7472 u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 Z179 68),(R (R Z3918 u26 26) u90 90),(R (R Z7766 u98 98) u116 116),(R u68 Z179 68)⟩,⟨Z988,(R (R Z4952 u26 26) u90 90),Z988,Z988⟩,⟨(R Z2187 u98 98),Z6054,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z3056 127),(R (R Z6952 u88 88) u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4186,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1285 u90 90),Z5181,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2375,(R Z6195 u98 98),Z2375,Z2375⟩,⟨(R u127 Z3254 127),Z7112,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u108 Z610 108),Z4460,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5500,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6400 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,(R Z7276 u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z757 79),Z4760,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1989,Z5735,Z1989,Z1989⟩,⟨(R u127 Z2847 127),Z6616,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3703,(R (R Z7523 u88 88) u98 98),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4008,(R Z7802 u104 104),(R u65 Z226 65)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R (R Z4977 u26 26) u90 90),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨(R u108 Z2278 108),(R Z6090 u116 116),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R Z3119 u116 116),(R (R Z6998 u98 98) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z470,Z4250,Z470,Z470⟩,⟨Z1389,(R (R Z5231 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2401,Z6230,Z2401,Z2401⟩,⟨(R u63 Z3270 63),(R Z7152 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z671,Z4540,Z671,Z671⟩,⟨Z1659,(R (R Z5526 u26 26) u90 90),Z1659,Z1659⟩,⟨(R u113 Z2633 113),(R Z6454 u98 98),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3539,(R Z7334 u99 99),Z3539,Z3539⟩⟩,⟨⟨(R u79 Z790 79),Z4810,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2040,Z5827,Z2040,Z2040⟩,⟨(R (R (R Z2908 u88 88) u104 104) u116 116),(R Z6651 u104 104),(R (R (R Z2908 u88 88) u104 104) u116 116),(R (R (R Z2908 u88 88) u104 104) u116 116)⟩,⟨Z3760,(R (R Z7550 u88 88) u104 104),Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3765,(R Z7562 u88 88),(R u1 Z6 1)⟩,⟨Z810,(R (R Z4818 u26 26) u90 90),Z810,Z810⟩,⟨(R Z2055 u36 36),Z5838,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u49 Z2914 49),Z6668,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4032,(R Z7815 u116 116),(R u65 Z238 65)⟩,⟨(R u86 Z1112 86),Z5004,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z6098,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨(R u63 Z3136 63),(R Z7008 u99 99),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z486,(R (R Z4316 u26 26) u90 90),Z486,Z486⟩,⟨Z1399,Z5240,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6244,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3291 127),Z7159,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4552,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5531 u26 26) u90 90),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2665,(R Z6466 u104 104),Z2665,Z2665⟩,⟨Z3553,(R (R Z7355 u98 98) u104 104),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3831,(R Z7667 u104 104),(R u65 Z30 65)⟩,⟨(R u86 Z902 86),Z4855,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨Z2128,Z5867,Z2128,Z2128⟩,⟨Z2968,Z6711,Z2968,Z2968⟩⟩,⟨⟨(R u15 Z309 15),Z4096,(R Z7850 u116 116),(R u15 Z309 15)⟩,⟨(R Z1177 u88 88),(R (R Z5059 u26 26) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2338,(R Z6136 u99 99),Z2338,Z2338⟩,⟨(R Z3201 u30 30),Z7036,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4378 u26 26) u90 90),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1438,Z5303,Z1438,Z1438⟩,⟨(R u49 Z2511 49),(R Z6310 u98 98),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3327,(R Z7203 u88 88),Z3327,Z3327⟩⟩,⟨⟨Z715,Z4676,Z715,Z715⟩,⟨(R Z1922 u102 102),(R (R Z5570 u26 26) u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2739 113),(R Z6547 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,Z7397,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3874,(R Z7747 u98 98),(R u65 Z69 65)⟩,⟨Z969,Z4901,Z969,Z969⟩,⟨Z2156,Z6031,Z2156,Z2156⟩,⟨(R Z3017 u90 90),Z6915,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z367,Z4142,Z367,Z367⟩,⟨(R Z1208 u22 22),(R (R Z5111 u26 26) u90 90),(R Z1208 u22 22),(R Z1208 u22 22)⟩,⟨Z2358,Z6168,Z2358,Z2358⟩,⟨(R u63 Z3238 63),(R Z7083 u88 88),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z591 u4 4) u44 44),(R (R Z4416 u26 26) u90 90),(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨Z1499,Z5440,Z1499,Z1499⟩,⟨(R u113 Z2536 113),(R Z6372 u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,(R (R Z7254 u98 98) u116 116),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z744 79),Z4733,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u38 Z1939 38),Z5603,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u63 Z2814 63),(R Z6578 u99 99),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3671,(R (R Z7498 u88 88) u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z185 68) 100),Z3976,(R Z7774 u99 99),(R u100 (R u68 Z185 68) 100)⟩,⟨(R (R Z1018 u88 88) u116 116),Z4963,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨(R u108 Z2218 108),(R Z6066 u99 99),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3071,(R Z6958 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4199 u26 26) u90 90),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1355,Z5211,Z1355,Z1355⟩,⟨Z2384,Z6204,Z2384,Z2384⟩,⟨(R u127 Z3259 127),(R (R Z7130 u98 98) u104 104),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z630 15),Z4484,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5509 u26 26) u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2574 113),(R Z6416 u99 99),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3495,Z7292,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z762 15),Z4773,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2019,Z5746,Z2019,Z2019⟩,⟨Z2859,Z6628,Z2859,Z2859⟩,⟨Z3719,(R (R Z7529 u88 88) u98 98),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3774,(R Z7566 u88 88),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4822 u26 26) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2089,Z5842,Z2089,Z2089⟩,⟨(R u49 Z2932 49),(R Z6690 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u38 Z260 38),Z4040,(R Z7822 u104 104),(R u38 Z260 38)⟩,⟨(R u94 (R u86 Z1122 86) 94),Z5010,(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R u108 Z2291 108),Z6104,(R u108 Z2291 108),(R u108 Z2291 108)⟩,⟨(R u127 Z3152 127),(R Z7013 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z506 u90 90),Z4328,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1403,Z5264,Z1403,Z1403⟩,⟨Z2454,(R Z6256 u98 98),Z2454,Z2454⟩,⟨(R u127 Z3295 127),Z7168,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z702,Z4632,Z702,Z702⟩,⟨(R Z1736 u36 36),(R (R Z5538 u26 26) u90 90),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2671 u36 36),(R Z6482 u116 116),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3561,(R Z7361 u98 98),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z35,Z3848,(R Z7672 u104 104),Z35⟩,⟨Z922,Z4876,Z922,Z922⟩,⟨Z2134,Z5883,Z2134,Z2134⟩,⟨(R Z2990 u26 26),Z6889,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z328 79),Z4108,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1187,Z5068,Z1187,Z1187⟩,⟨Z2345,(R Z6144 u104 104),Z2345,Z2345⟩,⟨Z3214,Z7047,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4394 u26 26) u90 90),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1443 u90 90),(R (R Z5418 u26 26) u90 90),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u49 Z2517 49),(R Z6338 u116 116),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3375,(R Z7211 u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z726 15),Z4692,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 Z1927 38),(R (R Z5575 u26 26) u90 90),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u38 Z2756 38),(R (R Z6558 u98 98) u116 116),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3620,(R Z7410 u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3879,(R (R Z7752 u98 98) u104 104),(R u68 (R u65 Z115 65) 68)⟩,⟨Z974,Z4917,Z974,Z974⟩,⟨Z2168,Z6040,Z2168,Z2168⟩,⟨(R u63 Z3025 63),Z6924,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z377,Z4160,Z377,Z377⟩,⟨(R Z1260 u26 26),Z5140,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u38 Z2362 38),(R Z6178 u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3247 63),(R Z7089 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u108 Z601 108),Z4428,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R u94 (R u86 Z1535 86) 94),Z5460,(R u94 (R u86 Z1535 86) 94),(R u94 (R u86 Z1535 86) 94)⟩,⟨Z2541,(R Z6380 u88 88),Z2541,Z2541⟩,⟨Z3454,(R Z7265 u104 104),Z3454,Z3454⟩⟩,⟨⟨(R u79 Z748 79),Z4743,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1943 38),Z5638,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z2824 63),(R Z6594 u99 99),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3682,(R (R Z7505 u88 88) u104 104),Z3682,Z3682⟩⟩⟩,⟨⟨⟨Z194,(R (R Z3993 u26 26) u90 90),(R Z7792 u99 99),Z194⟩,⟨(R Z1045 u22 22),(R (R Z4967 u26 26) u90 90),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u108 (R u100 Z2270 100) 108),Z6072,(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3094 u44 44),Z6978,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u65 Z446 65),Z4210,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R (R Z5222 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2393,Z6210,Z2393,Z2393⟩,⟨(R u127 Z3263 127),(R Z7135 u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4500,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1627 u30 30),(R (R Z5517 u26 26) u90 90),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u49 Z2596 49),Z6428,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3501,(R (R Z7310 u88 88) u98 98),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z766 15),Z4781,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R (R Z2028 u99 99) u104 104),Z5750,(R (R Z2028 u99 99) u104 104),(R (R Z2028 u99 99) u104 104)⟩,⟨Z2875,(R Z6639 u104 104),Z2875,Z2875⟩,⟨Z3737,(R (R Z7539 u88 88) u104 104),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3800,(R (R Z7645 u98 98) u104 104),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4827,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2108,Z5853,Z2108,Z2108⟩,⟨(R u113 Z2947 113),Z6698,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4064,(R (R Z7830 u104 104) u116 116),(R u86 Z276 86)⟩,⟨Z1133,Z5033,Z1133,Z1133⟩,⟨Z2318,(R Z6116 u88 88),Z2318,Z2318⟩,⟨(R u127 Z3164 127),(R Z7018 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z510 u90 90),Z4352,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1413,Z5288,Z1413,Z1413⟩,⟨Z2478,Z6272,Z2478,Z2478⟩,⟨(R u127 Z3299 127),(R Z7174 u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z706,Z4640,Z706,Z706⟩,⟨Z1871,(R (R Z5559 u26 26) u90 90),Z1871,Z1871⟩,⟨(R u49 Z2706 49),(R (R Z6535 u98 98) u99 99),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3579,(R Z7374 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,Z7687,(R u1 Z43 1)⟩,⟨Z940,Z4882,Z940,Z940⟩,⟨Z2142,Z5907,Z2142,Z2142⟩,⟨Z3003,Z6900,Z3003,Z3003⟩⟩,⟨⟨(R u79 Z340 79),Z4120,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1191,Z5091,Z1191,Z1191⟩,⟨(R u38 Z2350 38),Z6155,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u94 Z3221 94),(R Z7061 u104 104),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z565,(R (R Z4401 u26 26) u90 90),Z565,Z565⟩,⟨Z1464,(R (R Z5424 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u113 Z2527 113),(R Z6350 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,(R Z7220 u104 104),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z731 15),Z4708,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1931 38),(R (R Z5579 u26 26) u90 90),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u86 Z2783 86),(R Z6563 u98 98),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3639,(R Z7449 u98 98),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z174 68) 100),Z3884,(R (R Z7763 u98 98) u116 116),(R u100 (R u68 Z174 68) 100)⟩,⟨Z981,Z4930,Z981,Z981⟩,⟨(R u108 Z2175 108),(R Z6048 u88 88),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3049 127),(R Z6947 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u68 Z390 68),Z4172,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1280,Z5168,Z1280,Z1280⟩,⟨(R u38 Z2366 38),Z6186,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3251 127),(R Z7094 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u108 (R u68 Z606 68) 108),Z4452,(R u108 (R u68 Z606 68) 108),(R u108 (R u68 Z606 68) 108)⟩,⟨(R u94 (R u86 Z1546 86) 94),Z5486,(R u94 (R u86 Z1546 86) 94),(R u94 (R u86 Z1546 86) 94)⟩,⟨(R u49 Z2545 49),(R Z6394 u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R Z7272 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z753 79),Z4749,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,Z5729,Z1977,Z1977⟩,⟨(R u127 Z2840 127),(R Z6600 u99 99),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3691,(R Z7510 u88 88),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4000,(R Z7799 u104 104),(R u1 Z213 1)⟩,⟨(R u86 Z1052 86),(R (R Z4974 u26 26) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2275 108),Z6086,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u108 Z3109 108),(R Z6993 u98 98),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨(R u65 Z452 65),Z4238,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1376,(R (R Z5228 u26 26) u90 90),Z1376,Z1376⟩,⟨(R Z2398 u102 102),(R Z6222 u116 116),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3267 63),(R Z7145 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4528,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u94 Z1644 94),(R (R Z5521 u26 26) u90 90),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R u49 Z2607 49),Z6444,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3519,(R Z7318 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z786 79),Z4806,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z2034 38),Z5820,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2883,(R (R Z6644 u104 104) u116 116),Z2883,Z2883⟩,⟨Z3756,(R (R Z7546 u88 88) u104 104),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3826,(R Z7650 u98 98),(R u65 Z26 65)⟩,⟨(R (R Z886 u22 22) u26 26),Z4851,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2116,Z5859,Z2116,Z2116⟩,⟨(R u113 Z2958 113),(R Z6703 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z295 u102 102),Z4076,Z7839,(R Z295 u102 102)⟩,⟨Z1153,Z5051,Z1153,Z1153⟩,⟨Z2328,(R Z6130 u98 98),Z2328,Z2328⟩,⟨Z3188,Z7026,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4370 u26 26) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1427,Z5295,Z1427,Z1427⟩,⟨(R u108 Z2499 108),Z6288,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3318,(R Z7181 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u94 Z711 94),Z4658,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨Z1912,(R (R Z5565 u26 26) u90 90),Z1912,Z1912⟩,⟨(R u113 Z2727 113),(R Z6540 u98 98),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3596,(R Z7381 u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3864,(R Z7742 u98 98),(R u68 (R u65 Z63 65) 68)⟩,⟨Z964,Z4890,Z964,Z964⟩,⟨Z2146,Z5931,Z2146,Z2146⟩,⟨(R Z3013 u90 90),(R Z6907 u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4134 u26 26) u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1201,(R (R Z5104 u26 26) u90 90),Z1201,Z1201⟩,⟨Z2354,Z6163,Z2354,Z2354⟩,⟨(R u63 Z3232 63),(R Z7068 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z4408 u26 26) u90 90),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R Z1471 u30 30),(R (R Z5428 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2531 113),(R (R Z6362 u88 88) u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3420,Z7236,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z737 15),Z4718,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u38 Z1935 38),(R (R Z5584 u26 26) u90 90),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u86 Z2797 86),(R Z6568 u98 98),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3645,Z7485,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z180 68) 100),(R (R Z3919 u26 26) u90 90),(R (R Z7767 u98 98) u116 116),(R u100 (R u68 Z180 68) 100)⟩,⟨Z998,Z4955,Z998,Z998⟩,⟨Z2189,Z6056,Z2189,Z2189⟩,⟨(R u127 Z3057 127),(R Z6953 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4188,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1286 u90 90),Z5183,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2377,(R Z6196 u98 98),Z2377,Z2377⟩,⟨(R u127 Z3255 127),Z7116,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u108 (R u68 Z611 68) 108),Z4464,(R u108 (R u68 Z611 68) 108),(R u108 (R u68 Z611 68) 108)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5501,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6410 u98 98),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,(R Z7277 u104 104),Z3488,Z3488⟩⟩,⟨⟨Z758,Z4764,Z758,Z758⟩,⟨Z1990,Z5737,Z1990,Z1990⟩,⟨(R u127 Z2849 127),(R Z6620 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3704,(R (R (R Z7524 u88 88) u98 98) u104 104),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4018,Z7804,(R u65 Z227 65)⟩,⟨(R u86 Z1108 86),(R (R Z4978 u26 26) u90 90),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u108 (R u100 Z2279 100) 108),(R Z6091 u116 116),(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3124,(R Z6999 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z472,Z4252,Z472,Z472⟩,⟨Z1390,(R (R Z5232 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6231,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3271 63),(R Z7154 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z678,Z4542,Z678,Z678⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5527 u26 26) u90 90),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6456 u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3542,(R Z7336 u104 104),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z791 79),Z4811,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u38 Z2044 38),Z5828,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6652 u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩,⟨Z3761,(R (R Z7551 u88 88) u104 104),Z3761,Z3761⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R Z7563 u88 88),(R u1 Z8 1)⟩,⟨Z811,(R (R Z4819 u26 26) u90 90),Z811,Z811⟩,⟨Z2083,Z5839,Z2083,Z2083⟩,⟨(R u49 Z2920 49),Z6670,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z239 65),Z4034,Z7817,(R u65 Z239 65)⟩,⟨(R u94 (R u86 Z1119 86) 94),Z5007,(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6099,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨(R u63 Z3138 63),(R Z7009 u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z492,Z4320,Z492,Z492⟩,⟨Z1400,Z5243,Z1400,Z1400⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6246,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R Z7160 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4622,(R Z695 u30 30),(R Z695 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5534 u26 26) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2668 u36 36),(R Z6468 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3555,(R Z7356 u98 98),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3832,(R Z7669 u104 104),(R u65 Z31 65)⟩,⟨(R u86 Z903 86),Z4856,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z2130,Z5869,Z2130,Z2130⟩,⟨Z2976,Z6712,Z2976,Z2976⟩⟩,⟨⟨(R u15 Z315 15),Z4098,Z7851,(R u15 Z315 15)⟩,⟨(R Z1179 u88 88),Z5062,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2342,Z6138,Z2342,Z2342⟩,⟨(R Z3202 u30 30),(R Z7039 u88 88),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4380 u26 26) u90 90),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1439,Z5307,Z1439,Z1439⟩,⟨(R u49 Z2514 49),(R Z6314 u99 99),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3328,(R (R Z7205 u88 88) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u94 Z716 94),Z4678,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨Z1923,(R (R Z5571 u26 26) u90 90),Z1923,Z1923⟩,⟨(R u113 Z2743 113),(R Z6548 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,(R Z7399 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3875,(R (R Z7748 u98 98) u104 104),(R u1 Z100 1)⟩,⟨Z970,Z4903,Z970,Z970⟩,⟨(R u108 Z2163 108),Z6032,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z3018,(R Z6918 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z369,Z4146,Z369,Z369⟩,⟨Z1235,(R (R Z5112 u26 26) u90 90),Z1235,Z1235⟩,⟨(R u38 Z2359 38),Z6170,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3239 63),(R (R Z7085 u88 88) u98 98),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4418 u26 26) u90 90),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R u94 (R u86 Z1528 86) 94),Z5452,(R u94 (R u86 Z1528 86) 94),(R u94 (R u86 Z1528 86) 94)⟩,⟨(R u113 Z2537 113),(R (R Z6374 u88 88) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3449,(R Z7255 u98 98),Z3449,Z3449⟩⟩,⟨⟨(R u79 Z745 79),Z4736,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u38 Z1940 38),Z5605,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u63 Z2815 63),(R Z6580 u99 99),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3675,(R Z7499 u88 88),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z186 68) 100),Z3980,(R (R Z7778 u99 99) u104 104),(R u100 (R u68 Z186 68) 100)⟩,⟨Z1023,Z4964,Z1023,Z1023⟩,⟨(R u108 Z2219 108),(R Z6067 u99 99),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3086,(R Z6972 u98 98),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4200 u26 26) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1356,Z5215,Z1356,Z1356⟩,⟨Z2386,(R Z6206 u104 104),Z2386,Z2386⟩,⟨(R u127 Z3260 127),(R Z7131 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z632 15),Z4492,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5510 u26 26) u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2576 113),(R Z6422 u104 104),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3496,(R Z7293 u88 88),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z763 15),Z4776,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R (R Z2024 u99 99) u104 104),Z5747,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z2866,(R Z6630 u104 104),Z2866,Z2866⟩,⟨Z3724,(R (R Z7530 u88 88) u98 98),Z3724,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,Z7629,(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4823 u26 26) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2104,Z5843,Z2104,Z2104⟩,⟨(R u113 Z2940 113),Z6694,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u38 Z262 38),Z4048,(R (R Z7827 u104 104) u116 116),(R u38 Z262 38)⟩,⟨(R (R u86 Z1125 86) u88 88),Z5011,(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2295,Z6110,Z2295,Z2295⟩,⟨(R u127 Z3153 127),Z7014,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z507,Z4340,Z507,Z507⟩,⟨Z1404,Z5265,Z1404,Z1404⟩,⟨(R Z2475 u44 44),(R Z6258 u99 99),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3296 127),Z7169,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4634,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R Z1786 u36 36),(R (R Z5539 u26 26) u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2672 u36 36),Z6486,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3572,(R (R Z7363 u99 99) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3849,Z7677,(R u1 Z40 1)⟩,⟨Z934,Z4879,Z934,Z934⟩,⟨Z2135,Z5887,Z2135,Z2135⟩,⟨Z2992,(R Z6891 u98 98),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z331 79),Z4110,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1188,Z5069,Z1188,Z1188⟩,⟨Z2347,Z6146,Z2347,Z2347⟩,⟨Z3215,Z7051,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4396 u26 26) u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1444 u90 90),(R (R Z5419 u26 26) u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u49 Z2524 49),Z6342,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,(R (R Z7212 u88 88) u116 116),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z727 15),Z4694,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u38 Z1928 38),(R (R Z5576 u26 26) u90 90),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u38 Z2761 38),(R (R Z6559 u98 98) u116 116),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3632,(R Z7424 u98 98),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3880,(R (R Z7753 u98 98) u104 104),(R u68 (R u65 Z116 65) 68)⟩,⟨Z975,(R (R Z4923 u26 26) u90 90),Z975,Z975⟩,⟨Z2169,Z6042,Z2169,Z2169⟩,⟨(R u63 Z3036 63),(R Z6925 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z378 u4 4),Z4164,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1273,Z5144,Z1273,Z1273⟩,⟨(R u38 Z2363 38),(R Z6180 u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3248 127),(R Z7091 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u68 Z602 68),Z4440,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u94 (R u86 Z1540 86) 94),Z5461,(R u94 (R u86 Z1540 86) 94),(R u94 (R u86 Z1540 86) 94)⟩,⟨(R u49 Z2542 49),(R Z6386 u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3455,Z7268,Z3455,Z3455⟩⟩,⟨⟨(R u79 Z749 79),Z4746,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u38 Z1944 38),Z5647,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u63 Z2826 63),(R Z6595 u99 99),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,(R Z7506 u88 88),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z3994 u26 26) u90 90),(R Z7793 u99 99),(R u1 Z200 1)⟩,⟨(R Z1046 u22 22),(R (R Z4968 u26 26) u90 90),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2271 108),(R Z6075 u104 104),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R Z3096 u44 44),(R Z6979 u116 116),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z447 65),Z4212,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1370,(R (R Z5223 u26 26) u90 90),Z1370,Z1370⟩,⟨(R Z2395 u102 102),Z6212,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3264,(R Z7136 u98 98),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z646 79),Z4512,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1629 u30 30),(R (R Z5518 u26 26) u90 90),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u49 Z2597 49),Z6434,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3505,(R (R Z7311 u88 88) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4799 u26 26) u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2029 u99 99),Z5752,(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨Z2878,(R Z6640 u104 104),Z2878,Z2878⟩,⟨Z3738,(R Z7540 u88 88),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R Z7646 u98 98),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4834,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2109,Z5855,Z2109,Z2109⟩,⟨(R u113 Z2952 113),Z6699,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u86 Z281 86),(R (R Z4066 u26 26) u90 90),(R (R Z7831 u104 104) u116 116),(R u86 Z281 86)⟩,⟨Z1135,Z5036,Z1135,Z1135⟩,⟨Z2319,Z6118,Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R (R Z7019 u104 104) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z511 u90 90),Z4356,(R Z511 u90 90),(R Z511 u90 90)⟩,⟨Z1414,Z5289,Z1414,Z1414⟩,⟨(R Z2479 u44 44),Z6280,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3300 127),Z7176,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z708,Z4648,Z708,Z708⟩,⟨(R u38 Z1873 38),(R (R Z5562 u26 26) u90 90),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2707 49),(R (R Z6536 u98 98) u99 99),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3589,Z7375,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3860,(R (R (R Z7734 u98 98) u99 99) u104 104),(R u1 Z44 1)⟩,⟨Z941,Z4883,Z941,Z941⟩,⟨Z2143,(R Z5915 u98 98),Z2143,Z2143⟩,⟨Z3005,Z6901,Z3005,Z3005⟩⟩,⟨⟨(R u79 Z341 79),Z4122,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1192,Z5099,Z1192,Z1192⟩,⟨Z2351,Z6156,Z2351,Z2351⟩,⟨(R u94 Z3222 94),Z7062,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨Z568,(R (R Z4402 u26 26) u90 90),Z568,Z568⟩,⟨Z1465,(R (R Z5425 u26 26) u90 90),Z1465,Z1465⟩,⟨(R u113 Z2528 113),(R Z6352 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,(R Z7228 u98 98),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z732 15),Z4710,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u38 Z1932 38),(R (R Z5581 u26 26) u90 90),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u86 Z2788 86),(R Z6564 u98 98),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3641,(R Z7470 u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z176 68) 100),Z3885,(R Z7764 u98 98),(R u100 (R u68 Z176 68) 100)⟩,⟨Z983,Z4933,Z983,Z983⟩,⟨(R u108 Z2178 108),Z6050,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3050 127),(R (R Z6949 u88 88) u98 98),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4174,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R Z1282 u90 90),Z5177,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2367,Z6188,Z2367,Z2367⟩,⟨(R u127 Z3252 127),(R Z7108 u98 98),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u108 Z607 108),Z4456,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u94 (R Z1549 u90 90) 94),Z5491,(R u94 (R Z1549 u90 90) 94),(R u94 (R Z1549 u90 90) 94)⟩,⟨(R u49 Z2546 49),(R Z6396 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,(R Z7274 u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z754 79),Z4750,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1978,Z5730,Z1978,Z1978⟩,⟨(R u127 Z2841 127),(R Z6603 u104 104),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3697,(R Z7511 u88 88),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4004,(R (R Z7800 u104 104) u116 116),(R u65 Z221 65)⟩,⟨(R u86 Z1053 86),(R (R Z4975 u26 26) u90 90),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6087,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨(R u108 Z3113 108),(R (R Z6994 u98 98) u104 104),(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z459,Z4242,Z459,Z459⟩,⟨Z1381,(R (R Z5229 u26 26) u90 90),Z1381,Z1381⟩,⟨(R Z2399 u102 102),Z6226,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3268 63),Z7146,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4532,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u94 Z1645 94),(R (R Z5524 u26 26) u90 90),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2608 49),Z6446,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3525,(R Z7319 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u79 Z787 79),Z4807,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2038,Z5823,Z2038,Z2038⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6646 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3758,(R (R Z7548 u88 88) u104 104),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3827,(R Z7651 u98 98),(R u65 Z27 65)⟩,⟨(R Z887 u22 22),Z4852,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2119,Z5862,Z2119,Z2119⟩,⟨Z2961,(R Z6704 u116 116),Z2961,Z2961⟩⟩,⟨⟨Z300,Z4078,(R Z7840 u116 116),Z300⟩,⟨Z1154,Z5052,Z1154,Z1154⟩,⟨Z2329,(R Z6131 u98 98),Z2329,Z2329⟩,⟨Z3194,Z7032,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4372 u26 26) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1428,Z5296,Z1428,Z1428⟩,⟨(R Z2504 u104 104),Z6292,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3320,(R Z7185 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z712,Z4660,Z712,Z712⟩,⟨(R Z1918 u102 102),(R (R Z5567 u26 26) u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2731 113),(R (R Z6543 u98 98) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3613,Z7387,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3866,(R Z7744 u98 98),(R u68 (R u65 Z64 65) 68)⟩,⟨Z965,Z4891,Z965,Z965⟩,⟨Z2153,Z5947,Z2153,Z2153⟩,⟨(R Z3014 u90 90),Z6909,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z349,(R (R Z4135 u26 26) u90 90),Z349,Z349⟩,⟨Z1202,(R (R Z5107 u26 26) u90 90),Z1202,Z1202⟩,⟨Z2355,Z6164,Z2355,Z2355⟩,⟨(R u63 Z3234 63),(R Z7072 u98 98),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4410 u26 26) u90 90),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u94 Z1478 94),(R (R Z5429 u26 26) u90 90),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2532 113),(R (R Z6363 u88 88) u98 98),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3432,(R Z7249 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z741 15),Z4720,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u38 Z1936 38),(R (R Z5585 u26 26) u90 90),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2800 u102 102),(R Z6572 u99 99),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3647,Z7488,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u100 (R u68 Z182 68) 100),Z3930,(R Z7768 u98 98),(R u100 (R u68 Z182 68) 100)⟩,⟨(R u68 Z999 68),Z4958,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2204,(R Z6062 u98 98),Z2204,Z2204⟩,⟨(R u127 Z3062 127),(R Z6955 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z420 1),Z4194,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1287,Z5186,Z1287,Z1287⟩,⟨Z2378,(R Z6198 u99 99),Z2378,Z2378⟩,⟨(R u127 Z3256 127),Z7117,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z618,Z4468,Z618,Z618⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5503,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R Z6411 u98 98),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,Z7288,Z3489,Z3489⟩⟩,⟨⟨(R u15 Z759 15),Z4766,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1999,Z5738,Z1999,Z1999⟩,⟨(R u127 Z2850 127),Z6623,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3706,(R (R Z7525 u88 88) u98 98),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4020,Z7807,(R u65 Z232 65)⟩,⟨(R u86 Z1109 86),Z4980,(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u108 Z2280 108),(R Z6092 u116 116),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u63 Z3126 63),(R Z7000 u98 98),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4313 u26 26) u90 90),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1392,(R (R Z5233 u26 26) u90 90),Z1392,Z1392⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6232,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7155 u104 104) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z684,Z4544,Z684,Z684⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5528 u26 26) u90 90),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6458 u99 99),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3545,(R Z7340 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4813 u26 26) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u38 Z2045 38),Z5832,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R (R (R Z2910 u88 88) u104 104) u116 116),(R Z6662 u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116),(R (R (R Z2910 u88 88) u104 104) u116 116)⟩,⟨Z3762,(R Z7553 u88 88),Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27856 ok27856)
