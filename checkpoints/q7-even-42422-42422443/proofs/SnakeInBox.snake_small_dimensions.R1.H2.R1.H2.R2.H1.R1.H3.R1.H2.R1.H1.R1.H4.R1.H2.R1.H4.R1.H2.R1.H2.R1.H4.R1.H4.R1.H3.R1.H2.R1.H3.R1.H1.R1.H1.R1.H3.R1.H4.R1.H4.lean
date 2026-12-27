import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s25067 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 918829992434565166) (lf 57349) (lf 57349)) (node (lf 59926403964965) (lf 1004423672310235144) (lf 59926403964965) (lf 59926403964965)) (node (lf 1062970472097464516) (lf 7231871364596804927524) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 16577880247)) (node (node (lf 2885902347) (lf 1753128) (lf 2885902347) (lf 2885902347)) (node (lf 64324987297813) (lf 882810542271004722) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003407790235) (lf 7453250308979743342630) (lf 138003407790235) (lf 138003407790235)) (lf 2105567)) (node (node (lf 85771907383428) (lf 783712101364776988) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001394393267) (lf 7305649318299359805448) (lf 138001394393267) (lf 138001394393267)) (node (lf 2007269) (lf 828760193340211250) (lf 2007269) (lf 2007269)) (lf 3277113)) (node (node (lf 270365) (lf 13422297132) (lf 270365) (lf 270365)) (node (lf 1630403) (lf 7231862348601457147924) (lf 1630403) (lf 1630403)) (node (lf 1135037413930598604) (lf 945863679390908484) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3506559))) (node (node (node (lf 1597579) (lf 117660227756090) (lf 1597579) (lf 1597579)) (node (lf 131403384971431) (lf 945860935041040404) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448785) (lf 6936777502612443775012) (lf 5436448785) (lf 5436448785)) (lf 8255135803)) (node (node (lf 13758603397) (lf 13423247412) (lf 13758603397) (lf 13758603397)) (node (lf 134702859460773) (lf 1099000917242314812) (lf 134702859460773) (lf 134702859460773)) (node (lf 761885) (lf 846767994779959334) (lf 761885) (lf 761885)) (lf 1056833)) (node (node (lf 10537361547) (lf 1080973872201596956) (lf 10537361547) (lf 10537361547)) (node (lf 35738222026781) (lf 6789167505832317108232) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040911015) (lf 1098976173398556722) (lf 16040911015) (lf 16040911015)) (lf 3195205)) (node (node (lf 55528357437477) (lf 9297996781644673400884) (lf 55528357437477) (lf 55528357437477)) (node (lf 113812943986823) (lf 6936741465019331723284) (lf 113812943986823) (lf 113812943986823)) (node (lf 1974385) (lf 1098989367538090058) (lf 1974385) (lf 1974385)) (lf 1335360))) (node (node (node (lf 11074183301) (lf 1135020366734786638) (lf 11074183301) (lf 11074183301)) (node (lf 92487031319406406267060242) (lf 882810541331480612) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6241804309) (lf 7453331372673524531236) (lf 6241804309) (lf 6241804309)) (lf 68726792364093)) (node (node (lf 11745222791) (lf 16107044928) (lf 11745222791) (lf 11745222791)) (node (lf 101717107859607) (lf 122609103142986) (lf 101717107859607) (lf 101717107859607)) (node (lf 663585) (lf 9002956955159259398182) (lf 663585) (lf 663585)) (lf 3457297)) (node (node (lf 10478164998020239958036) (lf 109963645501480) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 68723570810909) (lf 7453313342881852227592) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925227) (lf 8707755016679445807160) (lf 1925227) (lf 1925227)) (lf 3178833)) (node (node (lf 88859811084653856798556166) (lf 109963645550650) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 8707691946493453205524) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8255332403) (lf 89620667170844))) (node (node (node (lf 13356032135) (lf 109960826978320) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864371) (lf 909832139229970470) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116066455) (lf 8707773020082839044132) (lf 135804116066455) (lf 135804116066455)) (lf 139104664527037)) (node (node (lf 10403094675) (lf 2031830) (lf 10403094675) (lf 10403094675)) (node (lf 1405158271937314856) (lf 1098999268176199772) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 1892547) (lf 846770193803214890) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 270351) (lf 1135020364117164072) (lf 270351) (lf 270351)) (node (lf 532543) (lf 9002893888271801679880) (lf 532543) (lf 532543)) (node (lf 68727060930605) (lf 8707746011679214305340) (lf 68727060930605) (lf 68727060930605)) (lf 3285391)) (node (node (lf 25841543503883) (lf 981896882375311436) (lf 25841543503883) (lf 25841543503883)) (node (lf 59928551710789) (lf 9002902902068126203924) (lf 59928551710789) (lf 59928551710789)) (lf 139104664576181) (lf 98966985670700)))) (node (node (node (node (lf 155659) (lf 819754099167117364) (lf 155659) (lf 155659)) (node (lf 1351139265865949226) (lf 860278798225293332) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 12322920481182758551566) (lf 8117315080136474017828) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 9150697582724241866934)) (node (node (lf 1400971) (lf 12080021548) (lf 1400971) (lf 1400971)) (node (lf 134702591025331) (lf 1099000916571226162) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029609626) (lf 9002776811174164250662) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 2056415)) (node (node (lf 98966516703364) (lf 8043591149838238384156) (lf 98966516703364) (lf 98966516703364)) (node (lf 102816351084699) (lf 8117306057544056471560) (lf 102816351084699) (lf 102816351084699)) (node (lf 15906676933) (lf 846774591849726002) (lf 15906676933) (lf 15906676933)) (lf 3506491)) (node (node (lf 10805813393) (lf 927853678659469356) (lf 10805813393) (lf 10805813393)) (node (lf 11953940561512599404548) (lf 8707601874500905631764) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7584210991) (lf 8117513256112264724548) (lf 7584210991) (lf 7584210991)) (lf 89619861667856))) (node (node (node (lf 1409359877) (lf 1135009371618508858) (lf 1409359877) (lf 1409359877)) (node (lf 1425552) (lf 1062954525352886292) (lf 1425552) (lf 1425552)) (node (lf 133605361377491) (lf 9002812838871671652388) (lf 133605361377491) (lf 133605361377491)) (lf 16980598971)) (node (node (lf 112160656195722) (lf 131953475846196) (lf 112160656195722) (lf 112160656195722)) (node (lf 9002857885867424759972) (lf 122608700489796) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733389981) (lf 7453367402570055188518) (lf 121510733389981) (lf 121510733389981)) (lf 141304157634800)) (node (node (lf 14698111123) (lf 102258474057768) (lf 14698111123) (lf 14698111123)) (node (lf 68723570860085) (lf 7453250292487068925960) (lf 68723570860085) (lf 68723570860085)) (node (lf 16712081639) (lf 7305757431078695960632) (lf 16712081639) (lf 16712081639)) (lf 3162439)) (node (node (lf 88255274414894044026257412) (lf 1080973873812209716) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8486466157489772093634) (lf 6789203541226405904404) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1657395039200723024) (lf 1062970465587003472) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 1753251))) (node (node (node (lf 1006706695) (lf 112159850332176) (lf 1006706695) (lf 1006706695)) (node (lf 102816485367955) (lf 1004418176631062564) (lf 102816485367955) (lf 102816485367955)) (node (lf 761925) (lf 9002857874867945439268) (lf 761925) (lf 761925)) (lf 114852675792886373586534460)) (node (node (lf 1187857) (lf 13826064462) (lf 1187857) (lf 1187857)) (node (lf 135801968418983) (lf 1062972121162809418) (lf 135801968418983) (lf 135801968418983)) (node (lf 942181) (lf 6789203553321033809962) (lf 942181) (lf 942181)) (lf 3391773)) (node (node (lf 121508719730843) (lf 138546787123240) (lf 121508719730843) (lf 121508719730843)) (node (lf 95509714816837451367415836) (lf 9002839845076273135624) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16040960235) (lf 1062950674377605176) (lf 16040960235) (lf 16040960235)) (lf 3391835)) (node (node (lf 819750800901554310) (lf 981894682412531770) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 129207314784459) (lf 7453331363877431509012) (lf 129207314784459) (lf 129207314784459)) (lf 16443662547) (lf 1134996726765027356))) (node (node (node (lf 1188959098322862084) (lf 10469507100) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 29140480991253) (lf 1004423674323501094) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 1098968476817162276) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 9445872513900345131196)) (node (node (lf 14161207443) (lf 16913465468) (lf 14161207443) (lf 14161207443)) (node (lf 136351858475188) (lf 6789068426640514777096) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925283) (lf 882798990822244394) (lf 1925283) (lf 1925283)) (lf 3309867)) (node (node (lf 1564833) (lf 819750793317302316) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 990866690986868744) (lf 1564855) (lf 1564855)) (node (lf 110016824881924623630630956) (lf 8117477222917199183932) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3506545)) (node (node (lf 90068884478223274941366282) (lf 136353267908686) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625501773) (lf 990873288056635412) (lf 59929625501773) (lf 59929625501773)) (lf 139104664461493) (lf 10939269164)))) (node (node (node (node (lf 1204357) (lf 1080962877555081268) (lf 1204357) (lf 1204357)) (node (lf 61026049810471) (lf 860288693830090772) (lf 61026049810471) (lf 61026049810471)) (node (lf 1071978770998051014) (lf 6936741473815424745508) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 17249018101)) (node (node (lf 13624369291) (lf 13825065004) (lf 13624369291) (lf 13624369291)) (node (lf 134702322573477) (lf 1004423675531460664) (lf 134702322573477) (lf 134702322573477)) (node (lf 6241869901) (lf 6936804525309719674918) (lf 6241869901) (lf 6241869901)) (lf 1958111)) (node (node (lf 14429642887) (lf 837755296893321244) (lf 14429642887) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 6936723444023752441864) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15369543845) (lf 7453367409167124955186) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 352291) (lf 1080977167783411756) (lf 352291) (lf 352291)) (node (lf 8412634141899923931268) (lf 6789149498030877360148) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175194319) (lf 9003002007648207601732) (lf 16175194319) (lf 16175194319)) (lf 1134996725959720976))) (node (node (node (lf 4630814725) (lf 131952334995520) (lf 4630814725) (lf 4630814725)) (node (lf 16107552912) (lf 860280998322323492) (lf 16107552912) (lf 16107552912)) (node (lf 1089990970752647314) (lf 7453313358275015016484) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 16846250171)) (node (node (lf 5301739535) (lf 13423263798) (lf 5301739535) (lf 5301739535)) (node (lf 1499191) (lf 1004423676336767044) (lf 1499191) (lf 1499191)) (node (lf 121510666272924) (lf 8707745999584586399782) (lf 121510666272924) (lf 121510666272924)) (lf 3293443)) (node (node (lf 8043618171440365453450) (lf 138546786959400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 8707628889501600137224) (lf 35738221977645) (lf 35738221977645)) (node (lf 16175112393) (lf 8707709980683172020280) (lf 16175112393) (lf 16175112393)) (lf 3162443)) (node (node (lf 1026919682161262724) (lf 837769590544482358) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 13490512069) (lf 7748434233061047418900) (lf 13490512069) (lf 13490512069)) (node (lf 1974511) (lf 9003074072938827055186) (lf 1974511) (lf 1974511)) (lf 2031779))) (node (node (node (lf 9597689991) (lf 109960826781712) (lf 9597689991) (lf 9597689991)) (node (lf 8929061901273753084066) (lf 1098983323445657636) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 565269) (lf 7748515306650433257508) (lf 565269) (lf 565269)) (lf 139105067180221)) (node (node (lf 10805715081) (lf 2031816) (lf 10805715081) (lf 10805715081)) (node (lf 9076653869361651826838) (lf 129755190755408) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 106994141370981130044981282) (lf 7231952432688632627242) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473695)) (node (node (lf 14832378013) (lf 16644636712) (lf 14832378013) (lf 14832378013)) (node (lf 139100905971869) (lf 8117414143935113560072) (lf 139100905971869) (lf 139100905971869)) (node (lf 16040943819) (lf 9002956965054864048184) (lf 16040943819) (lf 16040943819)) (lf 3473761)) (node (node (lf 8486322024707295297670) (lf 113263120072768) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634004080183119200394) (lf 9002857866071852417044) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846315731) (lf 13423108136))) (node (node (node (lf 1188972292932182020) (lf 138548935098396) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 33538930286613) (lf 882810541734133802) (lf 33538930286613) (lf 33538930286613)) (node (lf 12765696388745191309338) (lf 8707854084876131860516) (lf 12765696388745191309338) (lf 12765696388745191309338)) (lf 9445872510601273245884)) (node (node (lf 7748434236364146507923) (lf 1134992876326158364) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1531963) (lf 7748299118475156291592) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 891806190077001770) (lf 1876069) (lf 1876069)) (lf 3359023)) (node (node (lf 1564827) (lf 98960341893164) (lf 1564827) (lf 1564827)) (node (lf 96718788228421268288241696) (lf 9002956938666584981512) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 110016824881924623227781164) (lf 1098981670956695612) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3252619)) (node (node (lf 129205167055019) (lf 1135026967227105370) (lf 129205167055019) (lf 129205167055019)) (node (lf 130305886871749) (lf 8707809040083765051412) (lf 130305886871749) (lf 130305886871749)) (lf 1135041812513980596) (lf 113260637044780)))) (node (node (node (node (lf 1204359) (lf 1135007172595253302) (lf 1204359) (lf 1204359)) (node (lf 11745452175) (lf 882810540257738772) (lf 11745452175) (lf 11745452175)) (node (lf 5436465229) (lf 765702101975515172) (lf 5436465229) (lf 5436465229)) (lf 1153058410315284664)) (node (node (lf 13758603403) (lf 2031660) (lf 13758603403) (lf 13758603403)) (node (lf 134702859493557) (lf 1004410481660166204) (lf 134702859493557) (lf 134702859493557)) (node (lf 6241869853) (lf 8117396146029278461990) (lf 6241869853) (lf 6241869853)) (lf 1056893)) (node (node (lf 3959660571) (lf 918820090991345692) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 747672310303211528) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023655) (lf 8707755013380910923826) (lf 2023655) (lf 2023655)) (lf 3506497)) (node (node (lf 1400995) (lf 918844286823923758) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 7748380189865518874644) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911055) (lf 1062958370958999622) (lf 16040911055) (lf 16040911055)) (lf 1597484))) (node (node (node (lf 13221568645) (lf 927853684363739212) (lf 13221568645) (lf 13221568645)) (node (lf 92484965266054652776169490) (lf 1004403882979688484) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 958547) (lf 8707691955289546227748) (lf 958547) (lf 958547)) (lf 68727732019261)) (node (node (lf 11745239183) (lf 1638464) (lf 11745239183) (lf 11745239183)) (node (lf 65424633258023) (lf 1004418178912763974) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827035) (lf 909818389563260966) (lf 1827035) (lf 1827035)) (lf 3227913)) (node (node (lf 10478020867438799962132) (lf 1135006070465789992) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723839311917) (lf 8707664918298619166728) (lf 68723839311917) (lf 68723839311917)) (node (lf 131956832239816) (lf 7748515317645549535288) (lf 131956832239816) (lf 131956832239816)) (lf 3457357)) (node (node (lf 56628003282983) (lf 918834384642506806) (lf 56628003282983) (lf 56628003282983)) (node (lf 110514207752328) (lf 7453313349478921994260) (lf 110514207752328) (lf 110514207752328)) (lf 1990771) (lf 89620667007004))) (node (node (node (lf 11208351879) (lf 918813493921415184) (lf 11208351879) (lf 11208351879)) (node (lf 1482805) (lf 860288695038050342) (lf 1482805) (lf 1482805)) (node (lf 7852498965) (lf 891802891542118436) (lf 7852498965) (lf 7852498965)) (lf 141304224653533)) (node (node (lf 3422724115) (lf 16644669516) (lf 3422724115) (lf 3422724115)) (node (lf 31339772813353) (lf 1004423677276291154) (lf 31339772813353) (lf 31339772813353)) (node (lf 1876163) (lf 8707691958588081111082) (lf 1876163) (lf 1876163)) (lf 3227941)) (node (node (lf 121508719730837) (lf 136353132675112) (lf 121508719730837) (lf 121508719730837)) (node (lf 138551150198940) (lf 882780299124572168) (lf 138551150198940) (lf 138551150198940)) (node (lf 15772246187) (lf 7453367414664683094076) (lf 15772246187) (lf 15772246187)) (lf 3178861)) (node (node (lf 31338833158153) (lf 138551887888448) (lf 31338833158153) (lf 31338833158153)) (node (lf 44535388921925) (lf 8117450179329202356244) (lf 44535388921925) (lf 44535388921925)) (lf 2007157) (lf 131952334995496))) (node (node (node (lf 109960827576454) (lf 524328) (lf 109960827576454) (lf 109960827576454)) (node (lf 64325255864341) (lf 1004423674591936554) (lf 64325255864341) (lf 64325255864341)) (node (lf 138003542139083) (lf 6789167522324991524902) (lf 138003542139083) (lf 138003542139083)) (lf 14093889000144529899582)) (node (node (lf 10182836931262867980292) (lf 85766202294300) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550665754) (lf 6272631650169745866760) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852564549) (lf 1062942977796210730) (lf 7852564549) (lf 7852564549)) (lf 3522863)) (node (node (lf 1826959) (lf 102258876825644) (lf 1826959) (lf 1826959)) (node (lf 581699) (lf 6125057704176870785044) (lf 581699) (lf 581699)) (node (lf 139104127590605) (lf 891820483728162884) (lf 139104127590605) (lf 139104127590605)) (lf 3375485)) (node (node (lf 1053937981793255562) (lf 860288693024784392) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 130306960629957) (lf 6272640672762163413028) (lf 130306960629957) (lf 130306960629957)) (lf 16712130791) (lf 138549404860460))))) (node (node (node (node (node (lf 90117) (lf 927837191689322542) (lf 90117) (lf 90117)) (node (lf 59927477723179) (lf 1062954524547579912) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695823) (lf 7305658340891777351716) (lf 1695823) (lf 1695823)) (lf 16577781975)) (node (node (lf 5033517067) (lf 16107044904) (lf 5033517067) (lf 5033517067)) (node (lf 103916265447603) (lf 1004423675128807474) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224371956933029675210) (lf 765703201487142950) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2105535)) (node (node (lf 98966516703378) (lf 1116988375568859164) (lf 98966516703378) (lf 98966516703378)) (node (lf 103916399583387) (lf 7453223270889304653832) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876165) (lf 8707691962986127622194) (lf 1876165) (lf 1876165)) (lf 3359035)) (node (node (lf 4362346513) (lf 138546787123244) (lf 4362346513) (lf 4362346513)) (node (lf 1663171) (lf 738671708118220820) (lf 1663171) (lf 1663171)) (node (lf 1135039063399366860) (lf 990899676335702084) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3539327))) (node (node (node (lf 1335443) (lf 981886984287633466) (lf 1335443) (lf 1335443)) (node (lf 131403384971407) (lf 1004418175557320724) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965201) (lf 7231925407792333471780) (lf 7583965201) (lf 7583965201)) (lf 16980599027)) (node (node (lf 85771571773572) (lf 112162266251316) (lf 85771571773572) (lf 85771571773572)) (node (lf 134702859460757) (lf 909834889686761540) (lf 134702859460757) (lf 134702859460757)) (node (lf 8389369933) (lf 8117414160427787976742) (lf 8389369933) (lf 8389369933)) (lf 17249050873)) (node (node (lf 12550643867) (lf 1135017067730141212) (lf 12550643867) (lf 12550643867)) (node (lf 68723839311931) (lf 6936741458422261956616) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577781959) (lf 9002956961756329164850) (lf 16577781959) (lf 16577781959)) (lf 3227973)) (node (node (lf 88255274414894044227608610) (lf 1135006070465888308) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 127008023060679) (lf 7231889370199221420052) (lf 127008023060679) (lf 127008023060679)) (node (lf 1657395039200723052) (lf 8707854105766852788298) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 1638563))) (node (node (node (lf 13221666949) (lf 1080983768276009050) (lf 13221666949) (lf 13221666949)) (node (lf 102816619602099) (lf 909832139095752740) (lf 102816619602099) (lf 102816619602099)) (node (lf 7852417093) (lf 846766895268331556) (lf 7852417093) (lf 7852417093)) (lf 114852675792889672658419772)) (node (node (lf 13892706439) (lf 2031680) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669479) (lf 1004418179181199434) (lf 135802102669479) (lf 135802102669479)) (node (lf 1585337443753263136) (lf 8707854085975643488294) (lf 1585337443753263136) (lf 1585337443753263136)) (lf 3490065)) (node (node (lf 10537361557) (lf 1135009369000722472) (lf 10537361557) (lf 10537361557)) (node (lf 68723570745373) (lf 828737103596027912) (lf 68723570745373) (lf 68723570745373)) (node (lf 7315742795) (lf 909828285167910968) (lf 7315742795) (lf 7315742795)) (lf 3211601)) (node (node (lf 88859811120682653817520134) (lf 918836583665762362) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233316286277107722) (lf 9002839851673342902292) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 7718199347) (lf 927831143905607708))) (node (node (node (lf 7305658333200028598407) (lf 981894679593959440) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538661834789) (lf 105014501179430) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553951430) (lf 945846087204864036) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 139104664395965)) (node (node (lf 12013707411) (lf 16913186940) (lf 12013707411) (lf 12013707411)) (node (lf 136901614297269) (lf 1099000919389798492) (lf 136901614297269) (lf 136901614297269)) (node (lf 1892515) (lf 8117414162626811232298) (lf 1892515) (lf 1892515)) (lf 3309863)) (node (node (lf 10551816850932691550222) (lf 16644751400) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 516155) (lf 8707754990291166740488) (lf 516155) (lf 516155)) (node (lf 62129722466349) (lf 9002893916859104002108) (lf 62129722466349) (lf 62129722466349)) (lf 3375473)) (node (node (lf 58827026571307) (lf 136353133690956) (lf 58827026571307) (lf 58827026571307)) (node (lf 59929625469003) (lf 909808493958610964) (lf 59929625469003) (lf 59929625469003)) (lf 139104933028069) (lf 100066497314860)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837768497676632116) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351139265865949220) (lf 860280997248581652) (lf 1351139265865949220) (lf 1351139265865949220)) (node (lf 12322920481182758518798) (lf 8707610890496253411364) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 16712130805)) (node (node (lf 1663115) (lf 12214255660) (lf 1663115) (lf 1663115)) (node (lf 103915996995749) (lf 1004406083345154104) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224371956382669815962) (lf 6936777503711955402790) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056383)) (node (node (lf 12282159251) (lf 9297969746852769595420) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109995) (lf 8707601867903835865096) (lf 138001260109995) (lf 138001260109995)) (node (lf 15906676901) (lf 8117414167024857743410) (lf 15906676901) (lf 15906676901)) (lf 3178813)) (node (node (lf 10805805200) (lf 1080976068271767596) (lf 10805805200) (lf 10805805200)) (node (lf 112713432342661) (lf 9002749779680795328532) (lf 112713432342661) (lf 112713432342661)) (node (lf 7449731119) (lf 8707809066472044118084) (lf 7449731119) (lf 7449731119)) (lf 89619861864464))) (node (node (node (lf 2483101701) (lf 112161125400640) (lf 2483101701) (lf 2483101701)) (node (lf 1966254) (lf 1098983322371915796) (lf 1966254) (lf 1966254)) (node (lf 1089990970954113218) (lf 6936804524210208047140) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 16846315739)) (node (node (lf 112160656146564) (lf 16644472884) (lf 112160656146564) (lf 112160656146564)) (node (lf 9002839869819446395028) (lf 945863686705791044) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103053766813) (lf 882796791798988838) (lf 139103053766813) (lf 139103053766813)) (lf 3162371)) (node (node (lf 12550627467) (lf 4295327784) (lf 12550627467) (lf 12550627467)) (node (lf 33539064438813) (lf 765686708812726280) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175128777) (lf 7453331383668640809016) (lf 16175128777) (lf 16175128777)) (lf 3211591)) (node (node (lf 98967120789636) (lf 7600977391653600460852) (lf 98967120789636) (lf 98967120789636)) (node (lf 8486430125394151096454) (lf 6936777493816350752788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657395039200706640) (lf 1098999263142838352) (lf 1657395039200706640) (lf 1657395039200706640)) (lf 1753283))) (node (node (node (lf 2617319431) (lf 16644177936) (lf 2617319431) (lf 2617319431)) (node (lf 133603213615283) (lf 990896932388569124) (lf 133603213615283) (lf 133603213615283)) (node (lf 958557) (lf 7305793448880598712356) (lf 958557) (lf 958557)) (lf 139105067245805)) (node (node (lf 1225023081257508878) (lf 1753288) (lf 1225023081257508878) (lf 1225023081257508878)) (node (lf 7010591510958326464662) (lf 1099000918181838922) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 876647) (lf 7231925411090868355114) (lf 876647) (lf 876647)) (lf 3490077)) (node (node (lf 10805813397) (lf 112163608428584) (lf 10805813397) (lf 10805813397)) (node (lf 103916399665309) (lf 7231970428395444469768) (lf 103916399665309) (lf 103916399665309)) (node (lf 16846266603) (lf 1098979471933440056) (lf 16846266603) (lf 16846266603)) (lf 3490139)) (node (node (lf 1035927981531652258) (lf 1135017069743407162) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410282221707) (lf 846758099175309332) (lf 120410282221707) (lf 120410282221707)) (lf 16443662515) (lf 10939105320))) (node (node (node (lf 9740061023700435124228) (lf 13423050780) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 64324987412517) (lf 1062954526560845862) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 8117513238520078680100) (lf 1794139) (lf 1794139)) (lf 9445872513900345000124)) (node (node (lf 12013756563) (lf 85764860084252) (lf 12013756563) (lf 12013756563)) (node (lf 136351858475188) (lf 6936642379230459625480) (lf 136351858475188) (lf 136351858475188)) (node (lf 1990851) (lf 8117450191423830261802) (lf 1990851) (lf 1990851)) (lf 3375405)) (node (node (lf 1826977) (lf 837765192095219756) (lf 1826977) (lf 1826977)) (node (lf 1564847) (lf 1062924286098538504) (lf 1564847) (lf 1564847)) (node (lf 110016382146554406048989228) (lf 8707773033276978577468) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3539313)) (node (node (lf 90068884532266470469812234) (lf 1135020369217814606) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 59929625468997) (lf 1062930883168305172) (lf 59929625468997) (lf 59929625468997)) (lf 1135043461982863588) (lf 13423108140)))) (node (node (node (node (lf 1335429) (lf 837769597188259894) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594852366) (lf 1004403881905946644) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 999912930287337614) (lf 7231889378995314442276) (lf 999912930287337614) (lf 999912930287337614)) (lf 141303956283577)) (node (node (lf 13624500363) (lf 1753132) (lf 13624500363) (lf 13624500363)) (node (lf 134702322573461) (lf 1062954527768805432) (lf 134702322573461) (lf 134702322573461)) (node (lf 8389369947) (lf 7231952430489609371686) (lf 8389369947) (lf 8389369947)) (lf 1958079)) (node (node (lf 14429905047) (lf 900822190524940316) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 7231871349203642138632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 882803388868755506) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 417827) (lf 6715425586424339398702) (lf 417827) (lf 417827)) (node (lf 1026930679425286276) (lf 6936723450620822208532) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16175194287) (lf 9003074065242245660740) (lf 16175194287) (lf 16175194287)) (lf 10940022812))) (node (node (node (lf 1122437) (lf 138549404860480) (lf 1122437) (lf 1122437)) (node (lf 1966224) (lf 860285396368900132) (lf 1966224) (lf 1966224)) (node (lf 8929206034056095482002) (lf 828752496758816804) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 16846119099)) (node (node (lf 5301985295) (lf 14362787894) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 1062957277017636932) (lf 31339772796967) (lf 31339772796967)) (node (lf 138553297944732) (lf 9002893904764476096550) (lf 138553297944732) (lf 138553297944732)) (lf 3318163)) (node (node (lf 1286173) (lf 109962840096808) (lf 1286173) (lf 1286173)) (node (lf 35738221977629) (lf 9002776794681489833992) (lf 35738221977629) (lf 35738221977629)) (node (lf 16711983305) (lf 9002857885863061717048) (lf 16711983305) (lf 16711983305)) (lf 3195211)) (node (node (lf 1026919682161262724) (lf 7527109351664846848054) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 110514274869385) (lf 9002812830075578630164) (lf 110514274869385) (lf 110514274869385)) (lf 17248952557) (lf 2031811))) (node (node (node (lf 10134560903) (lf 918813493921382416) (lf 10134560903) (lf 10134560903)) (node (lf 8929043885775664726162) (lf 1099000915631702052) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 958485) (lf 8117450188125295378468) (lf 958485) (lf 958485)) (lf 139105067049149)) (node (node (lf 1187977) (lf 16913072252) (lf 1187977) (lf 1187977)) (node (lf 9076653868811560468630) (lf 129757338239056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892581) (lf 828755795293700138) (lf 1892581) (lf 1892581)) (lf 3490079)) (node (node (lf 121508719763613) (lf 927853678659469352) (lf 121508719763613) (lf 121508719763613)) (node (lf 103916332548252) (lf 8707709954294892953608) (lf 103916332548252) (lf 103916332548252)) (node (lf 16040943787) (lf 8707854095871248138296) (lf 16040943787) (lf 16040943787)) (lf 3490145)) (node (node (lf 31338833174565) (lf 14362935360) (lf 31338833174565) (lf 31338833174565)) (node (lf 8634058123378647646346) (lf 7453367392674450538516) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16846315699) (lf 112161125400616))) (node (node (node (lf 79174032212100) (lf 360488) (lf 79174032212100) (lf 79174032212100)) (node (lf 64325524332597) (lf 891817740988891178) (lf 64325524332597) (lf 64325524332597)) (node (lf 12765696388194831515674) (lf 9003001990056021557284) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1056891)) (node (node (lf 1220629) (lf 810733698323677212) (lf 1220629) (lf 1220629)) (node (lf 33539064487979) (lf 8707529810309797806088) (lf 33539064487979) (lf 33539064487979)) (node (lf 7852630117) (lf 8707755008982864412714) (lf 7852630117) (lf 7852630117)) (lf 3408175)) (node (node (lf 1826971) (lf 1135006070465789996) (lf 1826971) (lf 1826971)) (node (lf 11806492703664705601568) (lf 8707854069482969071624) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 139104396091627) (lf 9002956967253887303740) (lf 139104396091627) (lf 139104396091627)) (lf 3449251)) (node (node (lf 129205167022219) (lf 860277697908342792) (lf 129205167022219) (lf 129205167022219)) (node (lf 13758980293) (lf 9002956945263654748180) (lf 13758980293) (lf 13758980293)) (lf 1135043461982748852) (lf 14362632236)))) (node (node (node (node (lf 1335431) (lf 102265520652346) (lf 1335431) (lf 1335431)) (node (lf 16040452267) (lf 1004410478975811604) (lf 16040452267) (lf 16040452267)) (node (lf 7583965263) (lf 8117333094534983532580) (lf 7583965263) (lf 7583965263)) (lf 2056315)) (node (node (lf 10537279621) (lf 16912449580) (lf 10537279621) (lf 10537279621)) (node (lf 101716973625493) (lf 1004418178241675324) (lf 101716973625493) (lf 101716973625493)) (node (lf 68725718605853) (lf 8707691956389057855526) (lf 68725718605853) (lf 68725718605853)) (lf 8658067521)) (node (node (lf 6107144219) (lf 136349911351324) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 8117315064743311228936) (lf 1548349) (lf 1548349)) (node (lf 1892551) (lf 9002902918560800620594) (lf 1892551) (lf 1892551)) (lf 3522881)) (node (node (lf 1466531) (lf 6863008549512073887796) (lf 1466531) (lf 1466531)) (node (lf 1468229558381068294) (lf 8707610881700160389140) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 16040911023) (lf 8707854103567829532742) (lf 16040911023) (lf 16040911023)) (lf 12080930868))) (node (node (node (lf 1220741) (lf 1080976071694614604) (lf 1220741) (lf 1220741)) (node (lf 92487031319406406334308386) (lf 860290893927120932) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 679957) (lf 9002839860469435924516) (lf 679957) (lf 679957)) (lf 68727329366109)) (node (node (lf 13892722831) (lf 13690830912) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 1004423676470984774) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827031) (lf 8707773021182350671910) (lf 1827031) (lf 1827031)) (lf 3260681)) (node (node (lf 85837127663781805736280084) (lf 837769590141796392) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 68723839311901) (lf 9002812823478508863496) (lf 68723839311901) (lf 68723839311901)) (node (lf 136354878750920) (lf 8117450199120411656248) (lf 136354878750920) (lf 136354878750920)) (lf 3359055)) (node (node (lf 30239724199943) (lf 136351656181814) (lf 30239724199943) (lf 30239724199943)) (node (lf 1663051) (lf 828743700665794580) (lf 1663051) (lf 1663051)) (lf 7852679251) (lf 783715955829489692))) (node (node (node (lf 13355835527) (lf 927820693310373904) (lf 13355835527) (lf 13355835527)) (node (lf 33538930286643) (lf 860290894061338662) (lf 33538930286643) (lf 33538930286643)) (node (lf 7852302357) (lf 8707755005684329529380) (lf 7852302357) (lf 7852302357)) (lf 141304224653501)) (node (node (lf 3422740499) (lf 14362984526) (lf 3422740499) (lf 3422740499)) (node (lf 35737953558569) (lf 1098993770618060882) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876131) (lf 7231970447087142141994) (lf 1876131) (lf 1876131)) (lf 3260709)) (node (node (lf 14832607389) (lf 1135019264605519912) (lf 14832607389) (lf 14832607389)) (node (lf 1135011022429913244) (lf 7748515291257270468616) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 9224444023324234301610) (lf 882808886426894396) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195245)) (node (node (lf 1333096278779019300) (lf 1135019264605519936) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 51132727140427) (lf 8707745989688981749780) (lf 51132727140427) (lf 51132727140427)) (lf 13724936101522781798452) (lf 16644333608))) (node (node (node (lf 109960827576452) (lf 1638440) (lf 109960827576452) (lf 109960827576452)) (node (lf 33538661720085) (lf 1062954526829281322) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733373595) (lf 6936741474914936373286) (lf 121510733373595) (lf 121510733373595)) (lf 2105595)) (node (node (lf 99516339626131) (lf 109961632120860) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550600218) (lf 6789140484234552836104) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7852564517) (lf 1098971775352045610) (lf 7852564517) (lf 7852564517)) (lf 3162419)) (node (node (lf 8191210140627507527822) (lf 109963645501484) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 614467) (lf 6567779561946705330196) (lf 614467) (lf 614467)) (node (lf 1135039063399416036) (lf 8707755023276515573828) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3391869)) (node (node (lf 1053944578863022218) (lf 882810539452432392) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 14832738501) (lf 6567788577942053109796) (lf 14832738501) (lf 14832738501)) (lf 16712130775) (lf 810743601377476654))))) (node (node (node (node (node (lf 155653) (lf 981880387217866798) (lf 155653) (lf 155653)) (node (lf 59927477723173) (lf 860277698713649172) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535523139655) (lf 7453232293481722200100) (lf 44535523139655) (lf 44535523139655)) (lf 16577781943)) (node (node (lf 1171595) (lf 2031656) (lf 1171595) (lf 1171595)) (node (lf 101716973740197) (lf 1062954527366152242) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191345281055680184474) (lf 8117333095634495160358) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2056439)) (node (node (lf 98966046916740) (lf 6862999529118679597084) (lf 98966046916740) (lf 98966046916740)) (node (lf 138001394393259) (lf 738665111048454152) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876133) (lf 9002839868166017318962) (lf 1876133) (lf 1876133)) (lf 3391803)) (node (node (lf 270353) (lf 113263120072748) (lf 270353) (lf 270353)) (node (lf 1728707) (lf 7748371182666264117268) (lf 1728707) (lf 1728707)) (node (lf 1957999) (lf 1062957271447371844) (lf 1957999) (lf 1957999)) (lf 100066497421366))) (node (node (node (lf 7158066364012550996100) (lf 1080966176089964602) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8781505959233624260750) (lf 990896931314827284) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716465226540220432) (lf 801730898994544676) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 16980599019)) (node (node (lf 918820095555354756) (lf 113261777895476) (lf 918820095555354756) (lf 918820095555354756)) (node (lf 134702322458773) (lf 1004413780731969604) (lf 134702322458773) (lf 134702322458773)) (node (lf 8389369885) (lf 8707709970787567370278) (lf 8389369885) (lf 8389369885)) (lf 17249050865)) (node (node (lf 14698127515) (lf 8043708243428550230044) (lf 14698127515) (lf 14698127515)) (node (lf 33539064504365) (lf 7231889363602151653384) (lf 33539064504365) (lf 33539064504365)) (node (lf 16577781927) (lf 9003001997752602951730) (lf 16577781927) (lf 16577781927)) (lf 3293509)) (node (node (lf 88255274378863047984037892) (lf 927851486481334324) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 118210990497927) (lf 765693305882492948) (lf 118210990497927) (lf 118210990497927)) (node (lf 1657386792662171728) (lf 1062964968028782672) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 13691543628))) (node (node (node (lf 13221798021) (lf 1135039058432458864) (lf 13221798021) (lf 13221798021)) (node (lf 100617462112403) (lf 105014366961700) (lf 100617462112403) (lf 100617462112403)) (node (lf 5570600981) (lf 8117414159328276348964) (lf 5570600981) (lf 5570600981)) (lf 114852675792889672658288700)) (node (node (lf 13892968591) (lf 16912449600) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669463) (lf 1004423676739420234) (lf 135802102669463) (lf 135802102669463)) (node (lf 843877) (lf 9003001991155533185062) (lf 843877) (lf 843877)) (lf 3293461)) (node (node (lf 12684861595) (lf 13422297128) (lf 12684861595) (lf 12684861595)) (node (lf 95507501207548606221221916) (lf 8117396129536604045320) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 7315742763) (lf 8707773031077955321912) (lf 7315742763) (lf 7315742763)) (lf 3244369)) (node (node (lf 100617059360903) (lf 1135009369000771642) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416455883) (lf 7231970434992514236436) (lf 120410416455883) (lf 120410416455883)) (lf 16577896691) (lf 981874339434151964))) (node (node (node (lf 1122313) (lf 1135017066924834832) (lf 1122313) (lf 1122313)) (node (lf 33538661834773) (lf 945860936248999974) (lf 33538661834773) (lf 33538661834773)) (node (lf 999917328870719638) (lf 990882084149657636) (lf 999917328870719638) (lf 999917328870719638)) (lf 139104127525053)) (node (node (lf 14161191059) (lf 138553095848026) (lf 14161191059) (lf 14161191059)) (node (lf 12416630964) (lf 6051198663690790535176) (lf 12416630964) (lf 12416630964)) (node (lf 1990891) (lf 8707709972986590625834) (lf 1990891) (lf 1990891)) (lf 3424553)) (node (node (lf 1319063) (lf 1135026961187029032) (lf 1319063) (lf 1319063)) (node (lf 516143) (lf 909801896888844296) (lf 516143) (lf 516143)) (node (lf 68726792233005) (lf 8707755018878469062716) (lf 68726792233005) (lf 68726792233005)) (lf 3457393)) (node (node (lf 90067113590792198824411146) (lf 117661570236494) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132727140421) (lf 9002920916466635718676) (lf 51132727140421) (lf 51132727140421)) (lf 139104933028021) (lf 102265520603180)))) (node (node (node (node (lf 1106053) (lf 98966985769012) (lf 1106053) (lf 1106053)) (node (lf 1433647) (lf 860285395295158292) (lf 1433647) (lf 1433647)) (node (lf 12322920480632667160590) (lf 9002758795676143108132) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 136905775554745)) (node (node (lf 11476787339) (lf 524332) (lf 11476787339) (lf 11476787339)) (node (lf 103915996995733) (lf 882810542673657912) (lf 103915996995733) (lf 103915996995733)) (node (lf 1810525) (lf 801731998506172454) (lf 1810525) (lf 1810525)) (lf 2023663)) (node (node (lf 14429642899) (lf 7527091322972686172188) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 9002749773083725561864) (lf 138001260109979) (lf 138001260109979)) (node (lf 16443547845) (lf 8707709977384637136946) (lf 16443547845) (lf 16443547845)) (lf 3277117)) (node (node (lf 303139) (lf 1135019264605519916) (lf 303139) (lf 303139)) (node (lf 1026932878649893058) (lf 6272640663966070390804) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16175194347) (lf 9002956971651933814852) (lf 16175194347) (lf 16175194347)) (lf 109962102702096))) (node (node (node (lf 4630585349) (lf 113260637044800) (lf 4630585349) (lf 4630585349)) (node (lf 16107552912) (lf 1099000914557960212) (lf 16107552912) (lf 16107552912)) (node (lf 981902380672499858) (lf 7231952429390097743908) (lf 981902380672499858) (lf 981902380672499858)) (lf 16846315707)) (node (node (lf 112160656195716) (lf 138550545711156) (lf 112160656195716) (lf 112160656195716)) (node (lf 9002857884217955877012) (lf 1004418178778546244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 139103053652125) (lf 7748515307749944885286) (lf 139103053652125) (lf 139103053652125)) (lf 3187075)) (node (node (lf 14698111115) (lf 112155286667304) (lf 14698111115) (lf 14698111115)) (node (lf 68723570860077) (lf 7748398197666958622728) (lf 68723570860077) (lf 68723570860077)) (node (lf 16711999689) (lf 846777890384609336) (lf 16711999689) (lf 16711999689)) (lf 3227975)) (node (node (lf 125356406513826) (lf 8855355988668131672116) (lf 125356406513826) (lf 125356406513826)) (node (lf 8486466154191170060422) (lf 7231925398996240449556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175194349) (lf 1099008059235991632) (lf 16175194349) (lf 16175194349)) (lf 14631067738))) (node (node (node (lf 4764803079) (lf 900805697044971536) (lf 4764803079) (lf 4764803079)) (node (lf 133602810945683) (lf 1004423674189283364) (lf 133602810945683) (lf 133602810945683)) (node (lf 761877) (lf 7453367401470543560740) (lf 761877) (lf 761877)) (lf 139105067245757)) (node (node (lf 10035389081661512728584) (lf 14631370842) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 9076653869361651925158) (lf 122609640030288) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 942183) (lf 9002812842170206535722) (lf 942183) (lf 942183)) (lf 3522845)) (node (node (lf 103914654638229) (lf 113263120072744) (lf 103914654638229) (lf 103914654638229)) (node (lf 139100906021045) (lf 846751502105542664) (lf 139100906021045) (lf 139100906021045)) (node (lf 15906726091) (lf 8117513249515194957880) (lf 15906726091) (lf 15906726091)) (lf 3318163)) (node (node (lf 1035923583015338118) (lf 9298077849736501100602) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 8634058124478226456770) (lf 8117414150532183326740) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16577880275) (lf 102265520603176))) (node (node (node (lf 1188972292462395396) (lf 119857237147676) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 64324987412501) (lf 1098983323579875366) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 8707809048879858073636) (lf 51133398278219) (lf 51133398278219)) (lf 9445872513899808129212)) (node (node (lf 14161240211) (lf 85766202261532) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 7231790284410349322248) (lf 16644513974) (lf 16644513974)) (node (lf 1990819) (lf 8707746001783609655338) (lf 1990819) (lf 1990819)) (lf 3391789)) (node (node (lf 1269911) (lf 819754091852234796) (lf 1269911) (lf 1269911)) (node (lf 11806208975238779568160) (lf 1098953083654373384) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 110016824881924623630434348) (lf 990895278289190972) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3277173)) (node (node (lf 90068884532267569981440010) (lf 16644751560) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12249052440094493458500) (lf 1098959680724140052) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 1135043461982863540) (lf 13423370284)))) (node (node (node (node (lf 1597573) (lf 100066497396790) (lf 1597573) (lf 1597573)) (node (lf 11142328850567594819598) (lf 860290892853379092) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1071978770998050958) (lf 7305676355290286866468) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 16712114361)) (node (node (lf 10537279627) (lf 14630469676) (lf 10537279627) (lf 10537279627)) (node (lf 103916265447589) (lf 1099000916973879352) (lf 103916265447589) (lf 103916265447589)) (node (lf 6241869853) (lf 7453313359374526644262) (lf 6241869853) (lf 6241869853)) (lf 9445859000902036996286)) (node (node (lf 963870385950048390) (lf 9297996768450533867548) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150620029082) (lf 7305658325498614562824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6912794663) (lf 8707746006181656166450) (lf 6912794663) (lf 6912794663)) (lf 3440961)) (node (node (lf 1351843) (lf 6862999539014284247086) (lf 1351843) (lf 1351843)) (node (lf 1026932878448541828) (lf 7231871355800711905300) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040943823) (lf 909835981749305414) (lf 16040943823) (lf 16040943823)) (lf 1335336))) (node (node (node (lf 10000343173) (lf 112163609141324) (lf 10000343173) (lf 10000343173)) (node (lf 1466419) (lf 1004400584444756004) (lf 1466419) (lf 1466419)) (node (lf 761939) (lf 7748461263454904713252) (lf 761939) (lf 761939)) (lf 9298289549712696230074)) (node (node (lf 9731956875) (lf 16644489270) (lf 9731956875) (lf 9731956875)) (node (lf 65424767508531) (lf 1098986074036666436) (lf 65424767508531) (lf 65424767508531)) (node (lf 1135028616763637916) (lf 891803991053746214) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3178761)) (node (node (lf 33537319477269) (lf 837768490630152232) (lf 33537319477269) (lf 33537319477269)) (node (lf 68723839311925) (lf 6936777487219280986120) (lf 68723839311925) (lf 68723839311925)) (node (lf 16712081609) (lf 7453367412465659838520) (lf 16712081609) (lf 16712081609)) (lf 3293515)) (node (node (lf 1368103) (lf 1116994974383554614) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 6936804515414115024916) (lf 13490512009) (lf 13490512009)) (lf 1974509) (lf 16912769148))) (node (node (node (lf 11208302727) (lf 927820693310341136) (lf 11208302727) (lf 11208302727)) (node (lf 8929061900174174208146) (lf 860280998456541222) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7852499013) (lf 8707745998485074772004) (lf 7852499013) (lf 7852499013)) (lf 141304224719085)) (node (node (lf 1319057) (lf 113263388508236) (lf 1319057) (lf 1319057)) (node (lf 1515577) (lf 134155384815696) (lf 1515577) (lf 1515577)) (node (lf 1925349) (lf 7748461266753439596586) (lf 1925349) (lf 1925349)) (lf 3178789)) (node (node (lf 12684861589) (lf 117661435002920) (lf 12684861589) (lf 12684861589)) (node (lf 138551150198964) (lf 7305793433487435923464) (lf 138551150198964) (lf 138551150198964)) (node (lf 16846250187) (lf 9003002001051137835064) (lf 16846250187) (lf 16846250187)) (lf 3514795)) (node (node (lf 22542605918217) (lf 131954818023488) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 882786896194338836) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16309182643) (lf 113260637044776))) (node (node (node (lf 900799099506311300) (lf 12080021544) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 31339638464533) (lf 909832139498405930) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510733439179) (lf 9003074047650059616292) (lf 121510733439179) (lf 121510733439179)) (lf 1056879)) (node (node (lf 3556941843) (lf 819740897712635932) (lf 3556941843) (lf 3556941843)) (node (lf 32439015923739) (lf 9002677715489687502856) (lf 32439015923739) (lf 32439015923739)) (node (lf 7315693637) (lf 8707773023381373927466) (lf 7315693637) (lf 7315693637)) (lf 3457327)) (node (node (lf 1237135) (lf 837769590141796396) (lf 1237135) (lf 1237135)) (node (lf 11806492703664705568800) (lf 9003001974662858768392) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 139104127639757) (lf 8707854098070271393852) (lf 139104127639757) (lf 139104127639757)) (lf 3187075)) (node (node (lf 837765199679471754) (lf 860278797419986952) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14832738507) (lf 9003001981259928535060) (lf 14832738507) (lf 14832738507)) (lf 2023543) (lf 119857706909740)))) (node (node (node (node (lf 1204363) (lf 918836589504331834) (lf 1204363) (lf 1204363)) (node (lf 11745419407) (lf 909832138022010900) (lf 11745419407) (lf 11745419407)) (node (lf 5436465169) (lf 8707628904894762926116) (lf 5436465169) (lf 5436465169)) (lf 8389615707)) (node (node (lf 13758505093) (lf 100067638165556) (lf 13758505093) (lf 13758505093)) (node (lf 134702591025317) (lf 1004423675799896124) (lf 134702591025317) (lf 134702591025317)) (node (lf 761933) (lf 9002839861568947552294) (lf 761933) (lf 761933)) (lf 1056881)) (node (node (lf 6107389979) (lf 1134992876326354972) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026805) (lf 8707610875103090622472) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892519) (lf 9002920932959310135346) (lf 1892519) (lf 1892519)) (lf 3547567)) (node (node (lf 1351717) (lf 819754092523339828) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 9002758786880050085908) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040714415) (lf 990902974870585418) (lf 16040714415) (lf 16040714415)) (lf 12215148598))) (node (node (node (lf 1351813) (lf 981897979403911246) (lf 1351813) (lf 1351813)) (node (lf 92487031301390908245950482) (lf 1004406082002976804) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6241804357) (lf 7231970443788607258660) (lf 6241804357) (lf 6241804357)) (lf 68727329366077)) (node (node (lf 11745222795) (lf 13825065024) (lf 11745222795) (lf 11745222795)) (node (lf 101717107957911) (lf 1062958376529264710) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827023) (lf 1062940778772955174) (lf 1827023) (lf 1827023)) (lf 3293449)) (node (node (lf 10478164998020239958042) (lf 109963377033256) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 33538661785629) (lf 6936804508817045258248) (lf 33538661785629) (lf 33538661785629)) (node (lf 136355549855944) (lf 8707746009480191049784) (lf 136355549855944) (lf 136355549855944)) (lf 3408207)) (node (node (lf 56628540203047) (lf 918844287360794678) (lf 56628540203047) (lf 56628540203047)) (node (lf 50033081294923) (lf 7748461254658811691028) (lf 50033081294923) (lf 50033081294923)) (lf 7852679219) (lf 819744752848519196))) (node (node (node (lf 11208417415) (lf 7600869285471334072336) (lf 11208417415) (lf 11208417415)) (node (lf 31339638579237) (lf 882810541465698342) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 909817290051633188) (lf 135804116164807) (lf 135804116164807)) (lf 141304224522429)) (node (node (lf 5570453523) (lf 16644685902) (lf 5570453523) (lf 5570453523)) (node (lf 35737953542185) (lf 1099000918718709842) (lf 35737953542185) (lf 35737953542185)) (node (lf 1925351) (lf 7305757423382114566186) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 8117414157133615939732) (lf 981897974504865832) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 138551150149788) (lf 8117450172732132589576) (lf 138551150149788) (lf 138551150149788)) (node (lf 1941613) (lf 7748515319844572790844) (lf 1941613) (lf 1941613)) (lf 3244397)) (node (node (lf 1400875) (lf 927853686846767180) (lf 1400875) (lf 1400875)) (node (lf 59928820162635) (lf 9002893894868871446548) (lf 59928820162635) (lf 59928820162635)) (lf 139104933028083) (lf 138549404860456))) (node (node (node (lf 1138699) (lf 13690830888) (lf 1138699) (lf 1138699)) (node (lf 64325524299813) (lf 1004403883919212594) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003407855819) (lf 7231889380094826070054) (lf 138003407855819) (lf 138003407855819)) (lf 2105591)) (node (node (lf 99516339626117) (lf 1134992876326191132) (lf 99516339626117) (lf 99516339626117)) (node (lf 103916399648939) (lf 6936714436824497684488) (lf 103916399648939) (lf 103916399648939)) (node (lf 6778560549) (lf 8707854088174666743850) (lf 6778560549) (lf 6778560549)) (lf 3309875)) (node (node (lf 2214830097) (lf 918836583665713196) (lf 2214830097) (lf 2214830097)) (node (lf 680003) (lf 6789140490831622602772) (lf 680003) (lf 680003)) (node (lf 1080994218402152652) (lf 8117477227315245695044) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3416479)) (node (node (lf 8633913991695749628042) (lf 105012487913480) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 15906480325) (lf 6789149506826970382372) (lf 15906480325) (lf 15906480325)) (lf 16712130743) (lf 837765199141748782))))) (node (node (node (node (node (lf 90119) (lf 1135002774548742190) (lf 90119) (lf 90119)) (node (lf 1351112876580225060) (lf 1004392886789505044) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 44535523139599) (lf 747687703466000420) (lf 44535523139599) (lf 44535523139599)) (lf 16577650871)) (node (node (lf 1269899) (lf 16912449576) (lf 1269899) (lf 1269899)) (node (lf 101716973740181) (lf 1098983324385181746) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224371956933029675162) (lf 8707628905994274553894) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2056431)) (node (node (lf 810733704834072708) (lf 810733699129049116) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001394393243) (lf 7748371176069194350600) (lf 138001394393243) (lf 138001394393243)) (node (lf 16443613413) (lf 7231970451485188653106) (lf 16443613413) (lf 16443613413)) (lf 3473723)) (node (node (lf 532513) (lf 119860189937708) (lf 532513) (lf 532513)) (node (lf 1613893) (lf 8117306064141126238228) (lf 1613893) (lf 1613893)) (node (lf 7584211023) (lf 1098986069003206724) (lf 7584211023) (lf 7584211023)) (lf 102265520676922))) (node (node (node (lf 1089541) (lf 136351925428282) (lf 1089541) (lf 1089541)) (node (lf 16174669969) (lf 1004423673115541524) (lf 16174669969) (lf 16174669969)) (node (lf 1728595) (lf 8707664933691781955620) (lf 1728595) (lf 1728595)) (lf 16980599003)) (node (node (lf 112159850840196) (lf 14362771508) (lf 112159850840196) (lf 112159850840196)) (node (lf 6936804533563976614036) (lf 107757508788287) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 139103053766861) (lf 7305793449980110340134) (lf 139103053766861) (lf 139103053766861)) (lf 17249018097)) (node (node (lf 12550627475) (lf 98959536521256) (lf 12550627475) (lf 12550627475)) (node (lf 33539064504349) (lf 7305676339897124077576) (lf 33539064504349) (lf 33539064504349)) (node (lf 15503777959) (lf 9003074055346641010738) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 88255274414891845003001860) (lf 117661167419444) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 118211393151111) (lf 9002776801278559600660) (lf 118211393151111) (lf 118211393151111)) (node (lf 13577380161132323242064) (lf 1098993765584617552) (lf 13577380161132323242064) (lf 13577380161132323242064)) (lf 13825761358))) (node (node (node (lf 1105927) (lf 9664004112) (lf 1105927) (lf 1105927)) (node (lf 133602945179827) (lf 945860936114782244) (lf 133602945179827) (lf 133602945179827)) (node (lf 7852417045) (lf 8707709969688055742500) (lf 7852417045) (lf 7852417045)) (lf 114852675792889672121417788)) (node (node (lf 7600842263877932630150) (lf 13691846732) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 100617327796375) (lf 1062960575552520266) (lf 100617327796375) (lf 100617327796375)) (node (lf 876645) (lf 9003074048749571244070) (lf 876645) (lf 876645)) (lf 3375389)) (node (node (lf 14832345243) (lf 113254932676648) (lf 14832345243) (lf 14832345243)) (node (lf 95509714830349899919687724) (lf 8707691939896383438856) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 7181262891) (lf 990893079265935416) (lf 7181262891) (lf 7181262891)) (lf 3342673)) (node (node (lf 127005875364007) (lf 918844287629230138) (lf 127005875364007) (lf 127005875364007)) (node (lf 129206509478091) (lf 7305757411287486660628) (lf 129206509478091) (lf 129206509478091)) (lf 16846332147) (lf 1080953531236483100))) (node (node (node (lf 9740061023700435124228) (lf 10469310492) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 64325524299827) (lf 990896932522786854) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951382) (lf 1062939679261327396) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 9445872513900345131228)) (node (node (lf 12013723795) (lf 16644964464) (lf 12013723795) (lf 12013723795)) (node (lf 136351858475188) (lf 6272559592575707807752) (lf 136351858475188) (lf 136351858475188)) (node (lf 1925315) (lf 7453367404769078444074) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 1319055) (lf 1135039055815114792) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 8707773004689676255240) (lf 1564859) (lf 1564859)) (node (lf 110016824881924623630630988) (lf 909830484191166524) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3482023)) (node (node (lf 90068884532267570048622626) (lf 981897981886939214) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59928820162629) (lf 945837291111841812) (lf 59928820162629) (lf 59928820162629)) (lf 136905641205941) (lf 102259078152236)))) (node (node (node (node (lf 1138821) (lf 927840490224205876) (lf 1138821) (lf 1138821)) (node (lf 25841409253391) (lf 1004400583371014164) (lf 25841409253391) (lf 25841409253391)) (node (lf 113813078204559) (lf 6789167521225479897124) (lf 113813078204559) (lf 113813078204559)) (lf 16712130745)) (node (node (lf 11476885643) (lf 1638444) (lf 11476885643) (lf 11476885643)) (node (lf 134702859460787) (lf 1004418177973239864) (lf 134702859460787) (lf 134702859460787)) (node (lf 761947) (lf 9002812839971183280166) (lf 761947) (lf 761947)) (lf 2023615)) (node (node (lf 12282159239) (lf 1116992773615435804) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 6272640657369000624136) (lf 138001260044443) (lf 138001260044443)) (node (lf 16443547813) (lf 9002857882564526833714) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 319523) (lf 117661569237036) (lf 319523) (lf 319523)) (node (lf 918844288368394372) (lf 6567788569145960087572) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16175194343) (lf 8707854102468317904964) (lf 16175194343) (lf 16175194343)) (lf 136350381768720))) (node (node (node (lf 2483200005) (lf 119857706909760) (lf 2483200005) (lf 2483200005)) (node (lf 16107552912) (lf 860278799299035172) (lf 16107552912) (lf 16107552912)) (node (lf 1089988771729391762) (lf 7305739405685070168100) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 16846250203)) (node (node (lf 1171471) (lf 12214337590) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424645268) (lf 990899682979577924) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 138553297944780) (lf 8117450189224807006246) (lf 138553297944780) (lf 138553297944780)) (lf 3219847)) (node (node (lf 14698373275) (lf 131948911886376) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860061) (lf 8117333079141820743688) (lf 68723570860061) (lf 68723570860061)) (node (lf 16712081637) (lf 8117414170323392626744) (lf 16712081637) (lf 16712081637)) (lf 3342663)) (node (node (lf 125355399856260) (lf 8855364995867386429492) (lf 125355399856260) (lf 125355399856260)) (node (lf 8486466157489704943750) (lf 801722102901522452) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175194349) (lf 9003002015344788996178) (lf 16175194349) (lf 16175194349)) (lf 16107462768))) (node (node (node (lf 4765048839) (lf 79167790317584) (lf 4765048839) (lf 4765048839)) (node (lf 6863008549520194945170) (lf 1062954526426628132) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 958533) (lf 882795692287361060) (lf 958533) (lf 958533)) (lf 139105067180253)) (node (node (lf 1187983) (lf 16107765872) (lf 1187983) (lf 1187983)) (node (lf 9076653869361651925142) (lf 122610311200848) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 942187) (lf 6936804527508742930474) (lf 942187) (lf 942187)) (lf 3359007)) (node (node (lf 12684894365) (lf 131954818023464) (lf 12684894365) (lf 12684894365)) (node (lf 139100906021021) (lf 7748479262460251439112) (lf 139100906021021) (lf 139100906021021)) (node (lf 15906726059) (lf 8707809059874974351416) (lf 15906726059) (lf 15906726059)) (lf 3375457)) (node (node (lf 1035927981061849222) (lf 112163608428608) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8043708269824413548682) (lf 8707709960891962720276) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16577880243) (lf 10939269160))) (node (node (node (lf 1188972292932182022) (lf 16644276252) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 33538930286629) (lf 860290894329774122) (lf 33538930286629) (lf 33538930286629)) (node (lf 12765696388745191374922) (lf 9002956954059747770404) (lf 12765696388745191374922) (lf 12765696388745191374922)) (lf 9335178535360133824700)) (node (node (lf 14161436819) (lf 927827290380107804) (lf 14161436819) (lf 14161436819)) (node (lf 16644513972) (lf 666607517010395144) (lf 16644513972) (lf 16644513972)) (node (lf 8929278100447367282850) (lf 9002893906963499352106) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457325)) (node (node (lf 1269903) (lf 837768490630152236) (lf 1269903) (lf 1269903)) (node (lf 11806492703664705601592) (lf 8707809033486695284744) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 110016824868412175078228012) (lf 1062952873400860732) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3309941)) (node (node (lf 102816082649227) (lf 1117005970976391244) (lf 102816082649227) (lf 102816082649227)) (node (lf 121509793849541) (lf 8117513229723985657876) (lf 121509793849541) (lf 121509793849541)) (lf 1117027414004498612) (lf 112161125400620)))) (node (node (node (node (lf 1138823) (lf 981884785264377910) (lf 1138823) (lf 1138823)) (node (lf 11745452199) (lf 1004406080929234964) (lf 11745452199) (lf 11745452199)) (node (lf 1071978770998018190) (lf 7453250307880231714852) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 17249018041)) (node (node (lf 13758505099) (lf 16107044908) (lf 13758505099) (lf 13758505099)) (node (lf 103916265447573) (lf 882810542942093372) (lf 103916265447573) (lf 103916265447573)) (node (lf 6241869901) (lf 828753596270444582) (lf 6241869901) (lf 6241869901)) (lf 8658067569)) (node (node (lf 1269787) (lf 109961632284700) (lf 1269787) (lf 1269787)) (node (lf 9224227824150619963546) (lf 7453232278088559411208) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1958119) (lf 9002893911361545863218) (lf 1958119) (lf 1958119)) (lf 3473729)) (node (node (lf 1368227) (lf 8043600166933097791534) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 747678907372978196) (lf 1630279) (lf 1630279)) (node (lf 16040943791) (lf 8707773038774536716358) (lf 16040943791) (lf 16040943791)) (lf 1335340))) (node (node (node (lf 11074084997) (lf 131954818441328) (lf 11074084997) (lf 11074084997)) (node (lf 32439284441139) (lf 860288694903832612) (lf 32439284441139) (lf 32439284441139)) (node (lf 680005) (lf 8117396144929766834212) (lf 680005) (lf 680005)) (lf 2072701)) (node (node (lf 9731956871) (lf 14362820666) (lf 9731956871) (lf 9731956871)) (node (lf 30239992635415) (lf 1099000917779185732) (lf 30239992635415) (lf 30239992635415)) (node (lf 138553297830044) (lf 8707755006783841157158) (lf 138553297830044) (lf 138553297830044)) (lf 3211529)) (node (node (lf 51131384569877) (lf 109963242799144) (lf 51131384569877) (lf 51131384569877)) (node (lf 35738221912093) (lf 801715505831755784) (lf 35738221912093) (lf 35738221912093)) (node (lf 136355549855972) (lf 882806687403638840) (lf 136355549855972) (lf 136355549855972)) (lf 3375437)) (node (node (lf 30239724216359) (lf 9297996782744185028662) (lf 30239724216359) (lf 30239724216359)) (node (lf 13490495625) (lf 7231952420594004721684) (lf 13490495625) (lf 13490495625)) (lf 2105585) (lf 89620666974236))) (node (node (node (lf 13355786375) (lf 109960826814480) (lf 13355786375) (lf 13355786375)) (node (lf 8929061901273685835922) (lf 860285396503117862) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241689621) (lf 9002893903664964468772) (lf 6241689621) (lf 6241689621)) (lf 141304224719037)) (node (node (lf 1204243) (lf 14362968140) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 990907379560972370) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990885) (lf 8117396148228301717546) (lf 1990885) (lf 1990885)) (lf 3195173)) (node (node (lf 14832345237) (lf 1080976068271767592) (lf 14832345237) (lf 14832345237)) (node (lf 1135011022429913244) (lf 7453367386077380771848) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16846250155) (lf 9003074058645175894072) (lf 16846250155) (lf 16846250155)) (lf 3342691)) (node (node (lf 31338833174537) (lf 16644636736) (lf 31338833174537) (lf 31338833174537)) (node (lf 1679437) (lf 7748515297854340235284) (lf 1679437) (lf 1679437)) (lf 9224480056519836713138) (lf 119857706909736))) (node (node (node (lf 109960357789828) (lf 12214255656) (lf 109960357789828) (lf 109960357789828)) (node (lf 64325255864357) (lf 105014769614890) (lf 64325255864357) (lf 64325255864357)) (node (lf 138003542139091) (lf 6567806593440074252326) (lf 138003542139091) (lf 138003542139091)) (lf 1007727)) (node (node (lf 3557007381) (lf 837755296490553372) (lf 3557007381) (lf 3557007381)) (node (lf 67623924949035) (lf 6125057697579801018376) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315693605) (lf 990885382684540970) (lf 7315693605) (lf 7315693605)) (lf 3506479)) (node (node (lf 1826967) (lf 100059853537324) (lf 1826967) (lf 1826967)) (node (lf 565315) (lf 9003074032256896827400) (lf 565315) (lf 565315)) (node (lf 139104396091597) (lf 9003002003250161090620) (lf 139104396091597) (lf 139104396091597)) (lf 3219847)) (node (node (lf 1053944579064422562) (lf 860280996443275272) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15906480331) (lf 9003074038853966594068) (lf 15906480331) (lf 15906480331)) (lf 16712130803) (lf 131952334995500)))) (node (node (node (node (lf 1335435) (lf 927843788759089210) (lf 1335435) (lf 1335435)) (node (lf 16040452263) (lf 105013293219860) (lf 16040452263) (lf 16040452263)) (node (lf 7583965261) (lf 6789203550022498926628) (lf 7583965261) (lf 7583965261)) (lf 8389615675)) (node (node (lf 13758603409) (lf 12080119860) (lf 13758603409) (lf 13758603409)) (node (lf 134702591025301) (lf 1062954528037240892) (lf 134702591025301) (lf 134702591025301)) (node (lf 1024093) (lf 7231970444888118886438) (lf 1024093) (lf 1024093)) (lf 8657969217)) (node (node (lf 10537361555) (lf 927851484870721564) (lf 10537361555) (lf 10537361555)) (node (lf 35738222026797) (lf 6567806576947399835656) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040911047) (lf 1062947375842721842) (lf 16040911047) (lf 16040911047)) (lf 3178821)) (node (node (lf 29140078370853) (lf 837768491032854580) (lf 29140078370853) (lf 29140078370853)) (node (lf 127007486189767) (lf 6789167512429386874900) (lf 127007486189767) (lf 127007486189767)) (node (lf 8855513644349823500462) (lf 1062960569982255178) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 12483584058))) (node (node (node (lf 1613957) (lf 1080977171206242382) (lf 1613957) (lf 1613957)) (node (lf 92487031319405306755432466) (lf 882795691482013732) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7852499027) (lf 7305757420083579682852) (lf 7852499027) (lf 7852499027)) (lf 68727329235005)) (node (node (lf 13892706443) (lf 1753152) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669491) (lf 1099000917913403462) (lf 135802102669491) (lf 135802102669491)) (node (lf 761937) (lf 1098969576328790054) (lf 761937) (lf 761937)) (lf 3326217)) (node (node (lf 10478164998020038606868) (lf 102258876825640) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 68723570810925) (lf 7231952413996934955016) (lf 68723570810925) (lf 68723570810925)) (node (lf 136355549839560) (lf 9002893914660080746552) (lf 136355549839560) (lf 136355549839560)) (lf 3490127)) (node (node (lf 88858040197222780681601030) (lf 136352865108022) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 43435877294091) (lf 8117396136133673811988) (lf 43435877294091) (lf 43435877294091)) (lf 7986896947) (lf 837759151358033948))) (node (node (node (lf 13355901063) (lf 8855247882485865283600) (lf 13355901063) (lf 13355901063)) (node (lf 31339638579221) (lf 891817740720455718) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 8117477209723059650596) (lf 118211661586583) (lf 118211661586583)) (lf 139104664527069)) (node (node (lf 10134659219) (lf 16107880560) (lf 10134659219) (lf 10134659219)) (node (lf 1405154423445291048) (lf 1062972122370768988) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1990887) (lf 7453331375972059414570) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 270363) (lf 1080977167783411752) (lf 270363) (lf 270363)) (node (lf 1564735) (lf 8707745983091911983112) (lf 1564735) (lf 1564735)) (node (lf 68727060930637) (lf 8117450201319434911804) (lf 68727060930637) (lf 68727060930637)) (lf 3309933)) (node (node (lf 32438747504683) (lf 117661436018764) (lf 32438747504683) (lf 32438747504683)) (node (lf 51132458688581) (lf 8707754996888236507156) (lf 51132458688581) (lf 51132458688581)) (lf 136905641320629) (lf 95668450738220))) (node (node (node (lf 2885804043) (lf 13825065000) (lf 2885804043) (lf 2885804043)) (node (lf 64325524299797) (lf 1004406082942500914) (lf 64325524299797) (lf 64325524299797)) (node (lf 120410684874907) (lf 7305676356389798494246) (lf 120410684874907) (lf 120410684874907)) (lf 2105583)) (node (node (lf 810733704834072708) (lf 6715398554930970476572) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 103916399648923) (lf 7231862342004387381256) (lf 103916399648923) (lf 103916399648923)) (node (lf 1941733) (lf 6936804531906789441586) (lf 1941733) (lf 1941733)) (lf 3326259)) (node (node (lf 4362346525) (lf 981886979388424236) (lf 4362346525) (lf 4362346525)) (node (lf 1614019) (lf 6936714443421567451156) (lf 1614019) (lf 1614019)) (node (lf 1135039063399416012) (lf 8707773037675025088580) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3383707)) (node (node (lf 33538124898341) (lf 945860934235734024) (lf 33538124898341) (lf 33538124898341)) (node (lf 15906611405) (lf 6936723459416915230756) (lf 15906611405) (lf 15906611405)) (lf 16577880279) (lf 95668450885678))))))
set_option maxRecDepth 524288 in
private def p25067 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17ce0cd85f2882712f42094411897a104220bc4bd082d0b361b482cc85a30da416842d386d20b4a215c38508550c661b3831886270d9c189431186ce0c420e7c197039d072e0cb81ca83a3065c0e841fb833207ea127c19b049d094e0cd825288670e14219442d870a10b20e4c19703910eb61c083ac88d312ec23444678976119a165c36905950b3e1b482ce84af066c12b42518336094212ac19b04a907f60cc81fc875f0e041d743ab87020eaa1d4c38107510f461c183d087a70e0c1e94431870a10c2231c4bb08c5119625d84649d5716446e2448b8972122a243c4b9090d121625c8484891312e42444dbb870636ea750c3811d413aa62858e269cff0e1473f4e73833239ca729c50f1ca501160ca80448ae312ec2b84e1d833638726fec3691bf915b60cb856c9d4f05640814ea58a3a073a660c4bf1865073629381cc8ee732b45ce845119651b963b986e48edf06c43b74b9997323302751c059017a38fa357c5090d5d3a860308527075d02f606080bd00493a7e21c8453089e2f5a458c8b110f510be1c2842e995b114c2278b9497333a7c5cc845b19593a7e223844317293a760ca851d1ba600340e74e9b888e3622366c71d0d990e4e3148312807300e41c9458f8a3a14ea2c6c58f0b1a13ba74cc11f00493a5e28e85369d2b00d40394e6b843e16c411545118a2239aa749c6fb0e3d3a465ee843b1b193a3e5fa8d91088a36ba746c67d0d0a199a217c5d5085d33065ce8cc1088a32ca217c0ef085d3a2e3528e211cfa13ba744c03b00f50e5601f8394862b0d9c18a48b5916a3a1e44282db11853a1607284309d0700640394e8180aa073a73fc4b9097610aa73ec5250a421a5211ec193047931ae1c280e5085d2e1e3148314970b31ac5c2843d170d31ae22b844518d538863528e209cf70e1421748b191620b6c45c4e798a1606ba35ec74d0d7939de0cb851d03950c5e1b383169ceb0d9c31483169ce7156404981fa9ce3166c2cb84ee8e4b064404181ea836706540d941b18e9a1c92022c511008a06c2362c74d0d8939be2db85b10d2906ce01e81b29cdb198c2f64e6b808a06ba6e3c5271b8d39a63438689073a1042733c4ff0a3a02b2732c7510b531d9c3b285a886e71a641b0818706720dca731c69b06e1398634e84230985394e0ca82a51ca5397e1bb83e709ea0e2272ec4f30c7a15ba72dcddf0da9396605686a30d29395e1c084bd09760eba72ac60f0c2e1a520f4c08303d11bee3ba86fa9ca701040d84e519ca207640eb8c009ca3324c0ea8c2c9c9f393c27d84f71b25393e62a84f318ad393607784329c9700b41c480691c931adc3904e2586c23892723c02d071107360cb8061043e0732722c2bb1b8d390e04583ce9c83049409083ce8ec712ec2c18025023e05ea378c7110d931dfc37846238efa1b22205c69d0b0e102c2d487630e7502b6312862309dd02a6054800f015938fe0cb81cc9c7b022c1e84dc7832e371a71dc55507a20f3400f862b09dd38e60ea8c669c6f2d645b583e116c938d628086150a6d38ce31384ab0cd938c608d8470882b12f406284149c5f022c1e94e2d830e3894715c4c30e321d4e3aa87529c531414713c03d035d38960c383749c470d9c3188e218b1a1a5270fc4b906ce18cc34a4e1d8baa03bc1294e1b8a2a013c1cd4e1983aa385e0d28e1580d61b5c35bc7770d6d384e06980729c23038c01d815501fd383e31486949c1b056c0554e0b8d4a199a704c75d0db1381e356871e9c0b00cc06980a69c07063413e81ff035138060518143029605ea6ffc3890ade37ee391875d8ee21d72068c14f01a2028a373cdfb0dcd37f63038113059d1cc63988dfb8eea1c7a6fcc017001e01d26fbc15702010e561fd83948b6716cc2d686949beb13ec14081a88ae3181c0898466835b182c3088694821314140d6410382120044081407b8112028a03cc07b001a01e22b6c51d058201740e744c78ae2131c2b64df39bd203fa6f8c54307c615ba6f7cdef17a20a745da4def85420a545e14ded8112085c0fc4deb81fe00746f480d5014537a607080df02f5306e2308608882b167420a46718406306a1c7c37f071d19be337867b0ce1379e02f80249b7b066c1498dbc9bcb12f420a47638efe1d8a6f1c7750e611ca61bf83948d5b1ab439447398ece1ce26ebc37f1bad37862a28543182d377e3ba86e69bbb0a5c177429b85361cca395c5450a86339a357c3f907290a6e357872a8357065414d81aa9bb70dfc1c94dd98a02140c62b4dd78a1a0e5239ac0e3020d1ace35987349bab2e046168297187906be0ca81ae8dc31dd43704dd3832a14140d74dd1832a06ca6e6c1951b99373e07281069b9b14140d946c18ece1b022c1c10d022200922bfc58309aa15fa6e5c10f021600926e4c627024a121a6e3c061039d371625c83c50829370e1b083728be70a1c07182528bdb17cc26b85ec9b83230c16b88b49b7f10d42248d389b7b038c2e582529b77048409283d29b730aec17441a5831a069267fcdb91b7633fa680cd011b7a096c1378c249b7b342412e8c429b7736ec624825d1a1d36e66dc827304b609bc6144dbb84c209dc6104cff99fe36e66dc826704fa307a6dccc3b04c6341267fcc2b19fe09ac6994d019a0230cc1318d2c9b6f016402e817a9b6700fc6d94db58076041a6d9c3f30729) (q (ReplayFast.packedGroup 6 0x3d3e041854707853d362288f4314b93c9e7148a2f06ce3c9c7958a5b14aa08045358f4b8cca3d260ad83589e8f056c1b38f458cc60d627a1c50d07291d1636d87450bb53d061fe87289e7f00fc6ed4f3d88b6297479dc50307293ce61b383691e6f03bc2ea82569e6b140c799c03f0e513cc62da822a932715144c98a549e5f1d742b44f279c5228bc10281ff1e4d1be637c86788d9f1bd4367450f8a1e06ba796c0d304513cae1b3836b1b993ca60208dd29e4f29ac52a8ed986ce0dac76c4dd182aa0d4a52bc5cb04a1268619089a093270d9c1b585410a8607f40498a608ecb055c6da4261920e2414191890a84bf03940824045808a295c3b2825e808b0114517836904c2097e1b4836b04be264c1b3899b12da077c52a8dcd811207d2022cef3008a29745368dcd08b6282252cc3b71e4d097e1b482e504be374452c4f278a0600e2792c5c91d09374643a82db113d097e3b28a5706d2097c517826184ba374212fc76514ae0da412f8a6d04c2374212fc76514ae0da47298a0904be37461728a588ecb0d9c1b48251049e3c3426b85cb002228246e88a6d050228ba361c3350ec9060e0c186c29d9f3b3c0d245cf8ba6173a323c61f0c8d3c8e5dd8d4b050230ca76fc0b31dbd379e0bd80ed1bcd3c860978633090d02d605a80b700490be608c861f05f13c7e30282d29e3b1a6424984c28197061420e80ca9db70d0c0ef8eda9e37129409e4f199b96009412282ce9243106c49046498ac21922438c49310e103b607680e902f53c5e1b3812302f53bc606185911de13be609183169d4b04941e484888e0b07e42ca8ef88c4316740628416829b05346f442fb830e077c18f8621023a3a9417d87050e253c56044854f03f1084e37882129ceb0d3c73a4ecb830e3a9229fc123170d0f2e1e5812f1d960c5a29ec53d09a614fa789c03301453c4602581c29e1f155c0fd4f0d81c6093a785c11308d10f2e1e5812d09113c1e1e28f069e1304a40bd4f078cf619fc244816f1bc93c1601d80a28017002c3744f038cee191a74cc4bd082e05ec1d08e989e0337a40824eff806a3bf671080729df70cdc3b14ef98ab2379277bc52307593bd665281d5188d3bce28781b29d9707e40fa85591d953bc61d084169ddf08046704eed9832081467c4eeb8ac216926e1c5010bdd1d8e6e1813d0d961c62065c0b10195048604d8762823f047c09080249dd305ec16382249dcf1d2439e4e75824639d2772c67d0d0a19b2771c5ff0d293b861de8edf8b1610222e7c5cf0d293b762c582129cc339843a887610b493b1619d8ec49db7046430f82fa9db3153c0fb4ed78d363b566e18ed38c8e3b463ab87129d47061c751438f807e0e3a767c6df0e4d11c631083bd08e1029601d80a48d87370c36180ca9d9b398c2d34ecb825e1222764c51d00aa38fa763c51d1c7d3b1634d8dc29d87142c0d94ec1824a122275fc09f04653af6704856e9d770f1420a4eb9878a3ade0978633091116ae1ce84128b4b16ac33a85a49d6b05fc7594eaf830e3aba759c69f1b851b0e36187189d63061c3508dc30e26081e37682069d5f12747514ead9b86082c37787169d4b1a846e14ea38d4238ac6e140cd8d820332748c0bb1d553a2e280853a9d03046409e4e67811602aa731c71b0ed5392e71080749c8f1d4c3b44e3b8b160852716c51d1d0137360208dcc9c430144029817a9c3313fc29b416382c61b42701c591082d380601980a31bff005c0394df589fe3a5a6f6c39d08d137ae07785d504a91e0e0cb8e8a8f0300ec6f5477f807638023bec3771bfd1dee0cb8ea48eef0ddc7254775805638623b8c1971d451db674f8e9086c30d84716440b8836102a312c6251c411d9e0cb8e668ecb0d84731475586ee391a0f4c54703d11d360178df48e9713ec70140d1806603421c1c3831c751c760cc8dec8473064c11c437586c20dd2109c3650425079e0c881e683d706440f541ed832207b21cdc3790735070e0c781c28383063c0e041bf831e06fa10ac36504290f061bd83c0834f06340d341a3831a068a0f2c19103c906a60c681a88483064c120423f832608fa11dc19304750dc61b0837086df0d841b7436d86c20db21c4c37707110e661bc83988e371c7438d46f98e3a1be20b1c75502c51b2e3aa86ca8e7f1d5439f470f8eaa1d2a361c7550d851b7e38786de8d7f1c3c35f46ff8e1e1bfa005c74d00151d863b387648deb1d9c37a46ef8ece1bba3abc77d0ef51d263be87488e0b1df438246ed8efa1bb2358c77f0d611cee3bf873a8e071dfc38147458ec21db2386c7610e191c063b087008e871dc43a246d38eee1d0a355c7750d5519e63c186788da31e0433c44d18eae13420b1c6d302c51b3e36881628d631b3c0b1400b8d62002a355c6ab00150d8e021872885f30d8c17c42fb86c60bea1e1c37b07851abe1bf86ae87270d9c1c9403986fe00e2740c1971d010e561bf8394970f0d9c5c34e85870a3a12722c5271c8939860c28e609c4b1a8471247258a8e1c92720c3831c81390e1c18e429c9b17547264e2f870638ba084c195021138f61c18e3c9c370de470d4dc9895637226ecc5051bb106ae02081aa844b0dac11241f5833207d20fcc19903f107de0cc81f69b670e0c6d9439186fe0e42241c4b909050e361bf838c87ab0e0c1ea43cf87060f3a1e6c3830799) (ReplayFast.packedGroup 6 0x2ad422680f9155d058e005844908a228947a3844f145504de0bf876281f3056c7a2400b80162a5c2288a14810314042f8400b83fa019c0de800b00ce2a04131803906ce0da41b58f2b126a29c2005ca19005e2a0413182ad026e002c55984f7040a267436a86dd0db61b646ef86fb0d8a1d7409a870d01b200e41798545010208e40f381b701f1002e06c802f0072063c1b3836906d63b6453881ff05e61b443f3897512d62a8c0dd808300161c9209bca1906ce05a40b8863702c62acc76c865f14e22abc0ae81ff05e604dc47b4163805e098c27b8205133a1b5436d86d91bbe1bec386875d010204d67958a708103036401c835f05e615140f381eb047e0d1c1a482390ad2084410780810b7e170434f8135056e058a0dec25b055a266c01884fd04b2267436c875d0db61c3436a86fb1bbe1b7c22881bd03fe26520dec99505e606f40f381e5099e08be004823e837b0bcc3928a1d06ee08bc5148545037a07ac0048238845f0d9c1fb86d1143e25f432f83e5144906f601c81bd05720adc107821105e6063c1af854503d6134404085c1045e15a41a383490d3e05fc0b1422f807206dc179822f08e60d12368c50707ee15342c044738d3600e40de82b904220bcc3928a1d031e0d9c1af85450c8218e40f584d1144a1b4404085c30e1e2884239847512fd08be1b3822e81f309641b3822f01f126761b581a7035227ec114425b84b6266e2288a0c84b7096c22889959e56282a12dc26300720d9c1b4836b126907f60338a33148207f412d899d1362281451d826500720d9c1b4836b1e5628c449ac2f3132a24d44cd49b180ce29040fe899d007610dc2248a47149603940ab8106926b06dc49a499d88a2281451b829f14a200ec4d9496d87ea3d3237fc23f0dfe1342487c96b036e24a212dc067148207f451b8437148e26e414b8299140a116c52841fd84b607f41b3890f140a115c532490f86ce05541ac425b83fa28cc01c82b306ce0da451d8f2b14620bcc4d889b7067225d20feca3300720acc16a836706d2290c51d825b054e0aa40fe85e5148e26d44dd843d0642292c0ab890e84b7096c01c82b306ce0da44cd899d063e25b20feca3b14660d9c1b482a7055217944da81fd05e63b645184a439486291c52e825906a229b415185e514ad29b616a82ab14cf00ec530c0e5020129765218a4713730d9c4dc8a4b02b60d4a4dcc457140a00ec4dc4a43888610f45288663149526ce2218455148e292c0728df6921b135427285ea83fb00ec527868b0d0605c407285c908622434525848903fa28c44d9866d054626e60aa8dce93670d9c1b485ed054628ec32082f3136d24362e480e5086200ec527815708ea041c52182a307c228ec48684a70a0217aa486c36706d224344dc83211365295e519803905660b541b38369140a111422d8457148e294452585c914ae198c51d82a7133617bc17984d514ba28c252bc2d506ce17b47a482a680cf3ce40338e291482291c5308a6714a20a4c52b4a6780ce3ce47148a67148129ae1eb80aa94cf110c5234a659e92292a530cf3906ce0da47868a4714ae290252dc6e10381295e2228a0487670ed41d640679e7208d403384fd09f62aac1d98ab5052610ec50c406780ce3d42508c011003a029a4ffc5450ad527d600b80a6845f0cec49f406793ea08bc0338f39086e2882033c0391422074c06489f500623ce413a81a70dba1af4033844501a627fa508c9f5045e114479c8a211422295c2218a2a94af0d9c1b485cb051209424fdcf2b007207541b580d3045627dc2da8201140527d61178f39155628647a88447019208d44fa802f00720ecc55a8289151a074c0d386dd0d7a019c06989fa80cf012c03349f584b20a041d9422f80720d9c1b48dbd13ea3c342728259050e0a3452d8a8d152e29740e98a7103fe068c36e86d90d7a1d7452b89fb0056299454b81ff156a0dac11785a10b6a29845594a658072012c531c0c900cd298631e85450ad1296e1b480e31b7a3ce452d4a5f89ae137c29d4a5d86ce0dac0fb4a5b8076296c01d844308aa37dc56b4a5b95b610f46fb8ae0808b0fdc0224a5786d63cb252ace090ad50a6e14d83c0945f172473d4a099ea6069a4fac36706d2038c12b49938a9a38f21d9c36706d22ad452b8a8085d30ba454941fd86ce0dac2ac809303f900e61d980388adf151c1e0446d89f609ac0d343b386d20dac73b40458a9a38ba01ccf3d14123c9c52e803900861ca4793850314b900e67938a5d1c5228bc1eb83fd14d613dc4c98a5b0072378c3ac8a550add00e67938a5d1c5228bc02283fd14d6264c0b88a6d0d160fcc2448a61005627d400183d714c6299c79e8a0907820f0c202846d14be29941d98e8509ae00e2022cf2714ba01141fe8a6a808b3c9c52e8a6d14ce38a4517804504b20fcc5308a5b1be22956795820114a937c627b81a91c1237c252dca6d14ce3cf450480450c76190452d4f5186d608a2793ca6d0892299a536ce29145e011412c8f271ea2297427e803103521b740d88f570711296e52d82a314d93d5e7a88a5d1eae298c79e8a0907b2298401d81571ccd3d467ab8f3d1ea228227abcf5707f629727abc3d71e4e38a4517804504b23d5627e803103523d4e36e81b107113d4628183629e9b11d47174f3d9e9a29b422c8f3d14cd3d367a6844d14cd))) (q (ReplayFast.packedGroup 6 0x2f527c7c3851f1d245618e8333066a245278ec4f51c912156043808502f5214e78e885310a93f3e01f80a290a710644294fcd80b60eaa7e5c55303f1023e047817a9f93050c0554fc7801a005c0554fc582263e5c1694fc380763f06055801d02013efe0b783189f7b005c1d54fbb883623223f6c6870cfe19a41ff866a8fd71fb43f584ee9f731cfc38c4fb78a2e14e27dac01b07553ece07187649f63137c272859e9f5f0d4c33648f791ee23cc190896e8f071a4c34386910d1a16343c1819903363eaa47bc333063a23da7d6c2cf059a043c71f4fab9f560b4a0d7c193035d3eae0b683188dfb01ac35e86fc9f5315242bd4fa782460d2c12183149f4b065c0cd82cc9f47154c5324fa18d0e19fc1a886689ccb145c29b4bf18a9215f22ccc5991cc900865f8843717b5005600a802101553e7e1a088f89f3b04bc1ac4f9b807604027ccc46708c604441d54385870a0e042314f9783360e142ea84ee8f331e5c3cc84ee9f2b051c0554f938ae20bb27c8c2e30c313e3e2c18468885310a42584f8d836e2e627c1c4691f06118a773c08d03f1047608e8ee708e13e2e463841911913e262558ec09f0f044c1694f1d88423c727c2c3ff0afd3e0e08684309e8f05b41694e8183020cac7404e2b8d4238ac7a34f81861205ea7bfc0eb02f53df6097812708613dee08982d09ef300c40d34a5b94b61b527b3c34f0cd9255e01889569e5f00ac0188b249e373cbc36c47638a2a1d8a5c7cb8f04d62e72767c0eb1ecd255e7678ec482bf10644ab414185fa0aaa09fc13f02be050233cc6791e35063e343867f031d217e4d7841d10bd3dde0ad835c9eb70f647ad4f7580ba073a7b1c0871ec53dce0ad84009ee310040534f6f894e199a7b6c12f06313d467a88c6118aa0f7c6384f6b80c238fa7afc05d1ebd256e2b0856312b53da60258e489ecf0bfc12a48e5801a23925fdc26d17f53d966e383b89ec705140514f6187c21d5207fc03b01fd3d7e16081ce9ebb021c0a280aa9eb738f46304f5982b602a207fc15501fe3d5e00e80a29ea703b42194f519ea2314c1f18c4c9ea30f841f58c5e9c9300b47244f4d876a015c2df4e4980d639243aa492b87ea38f2494c92b12620c8c4944f4b8112029a083c157020d04ae18b8ef9025602aa4b3c92f12ae15944b3493f92920cb449f4f49841a2992476c949068623b27a0c5430ef937c606c8df091d724c4475833b12550df626b84d3057606ec00c8256835f0df40d7477d89ea1df2324c6970c913c6e0c08f1a879718cc1e54f098a2e3c226fbc4951bed3b860698f128fcf0d9c3f349b7893e26da238c0b31dc1047608e84709d8b13f47a042f9865e0be2752c4a91d4907a60bf8ec4832306440f4474d831a1d327a3c6a106dd00de01b8dd29e8b02ec7014dc9897237227a0c03107113cf679e8f4110520c843e44f4186460cec3df4f3d903620cc19787c09e730d541ae8f2d82460c62793c03f07e6399a78ec41d12a53c3623a83d29e17181c78549e78a2e146434a42898b960a242f7425b8a3a096a431c863083a279a243c125090d3c262a484ff09dd3bee02d817a881b02cc2c5840c9dbb062405b817a837b06f413482811a4106f60de8bec9dab173c12a47ab832e0e0429380ac8f531ea43d584ee9da33b441f583e11ad13b466af83e31ab139fe2c385a89ccb16542774e5783021a8477d43618d420d82726c09108f60f4a723c08903f5384633f86870ccd383e25c8f089b7b10ec22984511b7a2ada6fbc11b1bed04ee0c0813a9c13061420e8f1c9bef060409e4df18b7a08f251ac28104da28d26e7c50d1e6536f64ce8aac970f05547444ad78a9e2b5a570c29905dd2b6e56d8a3504f629fa56dc26904ca28f2257cf43095d0f361f883cc95af19842bd4aab82aa3c12551c03301a601d2549c2bb04a600640dd4a6d850e038c01d810494cb02240fc4a5d9506384454e4a3382aa28ca52bc05514a300cc709450f897212f41f98e42807b00f428741af81ba170c37f4041808206ba366c01d001e040233cc6cd0cf11dd60258774949709640814a4781ba08fa521c4050d5d28ee14b810293f7056425c89fa94670a5c1ae4a318a9e07ea514c99b155928963308a9c9443153c2bd4a1f9c8e169a0b4c4fd02d107962e581e48d5f013c28a83988a1300fc2848f40895f00fc35784ae943b12ec25c842d1cfe006426f8e56895f1a2434084b907f612bc2588a1982b619a21fcc3f90a120d8a50ac20d019208a2506c4b9097a282e049855907a928162e5825493f7198c25948e5802e028a1e6c4b9097a0f3c1e6800f09aa1ca233ac675098521b64368495094a23924f8c0b31db926ee0c089b99cca130a4dbc4bb0972123c4f842138166162c10949b58b520dd24d9c69f06dd16a62d487168d87061c350861d09260cd436189b19da219124cdc4bb0972266a4cec5c91cfd266e072842c932b0e14726497f8502069a4b5c633025e0c5a49ac69b0c3a3b52490c34d170d21c6490891e90db21c443647e78d4a383a3b1c04f03811c9629c853b0b223952362c51d037516fe28d83aa8ad3153c2be44d18c0613ba239c54d07a10d162ac83d284b7085c71f41e585fa09520dec26b175d06ee15d81ce831f17a43344169806206a2083c03b020e058e00e80aa81f30d9c7a5400b8016058c50c836708a6) (q (ReplayFast.packedGroup 6 0x1a9426a854d0a76182c50c866681d302ec7a283810b22379425e86a503123bc41ce839f0b6a14c429a83b1013e025404d8e271e123d0407484e509d218246e58e9881d336ec717817b1b9203a477486fe9e831a9431286950c4e38ba784c68b0016055c0aa866c9df3067c1054ee9822a17f43d8445f88be017c1d640718bf611a2000c071000201ba76fc34b1df13b3601f8eb38a06376a752c4dd09ca10c400c83aa9d3f15341ea4e67832e0892731ce73044938e61b2858b0df31be410a4de789c63ed203ac4d309ba15ea02dc3a9075a016c6f2405780ae01d26eac54b0af536c6295853101591cfe297852901591bde4f88edf0e7e1bda109c2131d9534d634f8ecd06dd331e27f84dd0a96395429b49bb8d3a26ea533c15714cd33163138f88995f181c7bd4cad8a4e3daa29fc62f1d490d3e1a7853e8dff0e046f3419383261bfa392c4bd0e4932761b58ee8993716742c8822a937f25444df82db13ad21c62d688708cbf199432f82ae8eb7159c369875a992f0f7469a4c9587ea399a4c5c9890836262a649cdad1b0a31ce22d8bea98df253c20f894a97df3f142b84b9b873a3c2a3b6c76d1d3e114421b8bf29413112c2248d8692a713f40188a0882bf057c20f89529733034c00a45a381160fdc05543758b460dd250fc69d143e130a5cac5051cc92dd65cd845b198d2d765ba8c3916ba2c2a5bacb7516ba074c58e4b75968e075464d4b5d83b2075c605495f997a38e45b5415f82be257a4a9c41b12a5168e73185a295e32bc47594b439f76233a578ce630b4d15be041856e95db10ec2268dae8d23114c225843917dd175e227845115e916a62298aec8b37116469f452183b2075464e404980920bb200ac0150d261a1c348868d1cdd10a6025804d18050dfe1578fe90551063e157804985760ab200ac18f16860054024818f0d0e19fc1ca8666802b19fc024818f0d0e2d740c78b4306a20d340c780490a42166c33f8e2704b21a1c34686670a2e14dc30c8283052e0dfc1dc8015012e0274253822b0cfe1a1c33380c9017203547bf8429004613b42188db10eda3a7c5788b99137210dc637451f883616a2214c6930d0e1a4434680251fde39c200acff31f8e00541dc822b0d0e1a342ce8e710a3e10a42eb4b5d968619a2290c59b1eca2d0c290867f0d1a3e4429b4b438bca39925a0ce3707b20f9c5b34b1987b232ea3b7c5211c7d176e290821f1c7d01260c78e270b3618dc12c867f0d1a2fc41eb809f07fa0ffc1bf83b90a2e14dc2f286190fda0b8c14b831b0456371c0c0855d019216740248f090b722c645a085db0ede13f47158b5c96832d045c08c5708b2314a5a0cb411b2211345ee4b4189f638ac2298b9480930e5c2c28b4300922c6658c844f08922dd2024c0491682324c3b784f90eed1dbe2248c728bb713e42ed876f0ea9324e62b844b18a52d060ea8b41195a2d762248cc4809301243d3840b0f5d2d0e3ec8fe30f9d2d06657844d17292c665ae8aed08b22d820c7c5031c52135433f86870bd213fc333822b0b3a24ac06a8f8d019e063c1a68e4706363e8426b84f10b3618dc064868d0a660ee47bf851f163203cc14b8f7b116a324c5a08afb16422d1c5a18b3f0a860f6410080310ef9324e12c8c931baa113c61d4c939c5600ac64b8c9b192a324c5ad83e71e813dfe3498691002e006402f8fc702f62dc6253813096b7326c1008c7895e32d6c5768af108862bd25adcb5b08b611145b84b5b96c2111c5ad4e2b83aa400a58cc68d16320aac7bd8f7e93930f9c78e41638022058a398c731078126e60ea900090e3145c27f8538906f0404156459b8d261a1c348868d1cde20dc04f859b0d0e19fc34689b90a7a145c29c85e5031e199c18d834d091a129c30c82d5030222e471586a1139221c24dcc59d045520de34689b90d0e1a4c3488e6e906b20d420f88369373166c343867f0b0a1a34115859d0a7a179430c8fa10cce0b5424681811f16402434e89b8a0130d844ea5007a00e16be80485af160940260eb81d9180d401e64b8c3303aa2d0a58cc2ed05063e1a2d7c1d31631166e2d790070af2166c2d7822a8b37166c29c50078b5e1524802c4ff0af93e3610f822a937b26f47c68998a007012c70a500180963ffa110c2211f953ffe27b8e15805638540d34ffd98aa3fee67681ff1ac13fe621b844f16e136c66d88d930872362a6d8c437089e36c27fbc04d009632da7eec5d51fb93ad627b81a6996b2c841008afa930333441008c2c92f701340258cb491f723ec48b8981065627022cfc5530b3d16a634f85a91d69244e36489f091f723ec19b832112f523ee47d831f1225272609b811b023227227fac0ed08593fce009801f01553fc65f7844317b13fbe07685d69fdb13f47b443758d3e0dd27f5c4fd12ad169e34f85a69fd3038c08045a38d3e168a7f3c5e50c313f961e284129fc71a7c2d18e631d6535a604b809d1b95357e6af83e507b635626afcd6907b2357a1bfc38106fe0ee27bfcf7f04ad274620e89d09fc3013c0e14329864e0ca448e4fdf84f62fb27eec0ef08613f6e39483b8948f16f45234f7f8d261a440738f7e9fb31a7c1b84fd78646244a28fc51f075d3f5605d8412816f02dc0314e1789ea0f9c7b448698056385a0c0c187030221a27e9cf0b13d93f4605b810f00c52f8e5f18beb07c2) (ReplayFast.packedGroup 6 0x4345404ab18bba178c27749c5938a2f142278bd0938b11442298d6286830d044e24aaf821a119a54ec5fb0c0e0baa54bcd39087234fa548cbdd08962f62546c451089e2fda541c1f903ea155c18a4a818bf6119a4c9c3f7132508be179822f03d529e605d901094e3181c7c3435f86be315a534c39d201d29760258a5c836706cc7504a5d83ae01b252dc55508f20f4a526c52f0bf12906049855903f1289e2e68430941b11d42184a0184d609f41408baa939b2734134827b1a1d27365e88263176509861308915065224421b1c3fb06c526f66eb82ac932f12ec771498f8b9e095a4c6c21d1c7d25f623083ae92ef0bfc12b4975831205724b4c39d07720fcc7ea495782da0c5249dc69b0236126c09b490f8c020b44169824705dd23fe03a8e188be3134c26f85f08957108c730408f824a33142558e3302ba0fdc800408d83ea023404748f588ee10aa46dc9bd12951cc626f84d70a6d1cb614382ee8d8f357c7688d6e8d6303747d0468b9936403a2c0c4e909b61602321c643131a0c8c4be464386720c7c4e645a39fba3c94154450d870a119c0bd80e501690d7e0ce8bad1a2e09a45ee42f589ba135429b42a5880a1cc211ec4e309b614da107c1991ccd06ce2b88dc682733c2c6568cae826b17f416740f98a06146c1d8853a81b703e406d85a31c520d9c033800b1e562a0453882f30a1903e62d18e2914821a2c0b8836906d60a9454b800b02aa3cac3218a710402077c55988ff036603e45578489092a265a06dc2590b4638a4520803906be0da41b58067150204d44b4897700163cac0798a7105e60bd41078a97052e0a8c0aa8a8d156a23d40e984fb0b7a05fc0d181390daa1b1c37d86b101b608f209ac067150238a401c82b3151a04d454b8297001504d62d182f30269168e714800b0b4600e41b3836b121e190e01c8367054a2a5c033815515020d4c15982971519168e714800b06d20d9c4ba82a5152e38a452080390b460a5c54681d31275168e1b4836712ea0a94286cdd1152d0a967148a41040a07fc5598ed914e107961b38369050e093a0d9c5a30015008601084510876362a0b4c169149a14142868ab1036605a4526864315c60a944ce8a27088a2b620b4c1691562143c0f28aba8a1f12ec25e83b10e5907960b48ab1159e143c56281e5097612f4202898e82d3079427e88db140205a42d08a0d0eaa255c39181d50eba29a42da8adf13fe15ac53c85410e3905a60b48a0d941a2b3a0b4c8db140213f40f2875512ae1c9c0ea81d90dbe29a454881690a3a096471a8ae3050209f41358a5d144d283625c84bd07ae0f647218ac491b72b3c25e84fd0062079425c88db158a2834721804514f20f5c56f83890e3e1c8c356875d13fe106c25e8f4d15761abc52b8a6891b72b3c25e8f4d1ee22aea368c0172005190e22d84431a6a289a0f2cacf14b6236c50086d120362b7c5418205153a190c562850d15620f8425d84bd080207940cf81d503b229a45488ea105322aec20289aa9507011c025825b14d107962868ab10c862b1480d8adf07c2254c12c88db1402081454e86d114b63c7406480ff1422289c13481e51505406e3688f150c862b1446d8a010a1a2ac427e8031042e29a456781d500960f6480bc7550e4e1afc03646d18c862b1446d8a010a1a2ac427e8031097612f453c82010106151c56f8acf07b21cc43aa84050e4e2aec35f8ea114d2405c025806c8c87296c5068a790402190c3688ade91b712f446d8f4d1575236e2868ab109722b3c46d8adf008a2b147b8c3d9080a3b1438f86ad1bc61abc534851d00aa38fc2b7821714f1236e019850d0aba080453c8a0d0112034c7b8450d959e296c286803f11b62aec1d88dda91b7143c562840511b54066151810291b712ec25e88da8e630f643988ec4a02f075450090158b6a404e069823294b72b8c2298a5a9a6b266c56c4bb1809607547244a5b95c6289c4cd843915b1289627f85b50af5190e10081ff144a2b7a2e4c69b0ac2190c69a45c78b8e2ecc2218bb08b8f116c2228d22825b296c0d24129825a04a2243c5c70b92121a769c12f0c660c521c6c3b1071904a6094802486e33b4c1b84381870213ba315c62b0c5e13ba808c5911bc9403e05d8416a01b010c6ed472d8a360ea22ffc7430e5913462ff84d08e671b4c399500b80320402804c2051cb9400e00780728b4700ec2d15001811600ec0534fef8116029a7e2c05504b53eee042808b1bc91d1e03586bf0e8d3ed61fe80a88b4705542d14fa18b8608f21e1c543078526ee2c384a1083626ea34ec69d09853e462ee85e30b313e361b485fd0d290d1604983449eff01847bf4f8986a219ba7b5c52f0a5213ba6dbc013003e029a0e8cdb703a12eb67b5828104d62eb27bfc52707553dee30184689e1f0c147874f6b970209b46114f6589ba135429d4f418b9e09422e6c5d10b9a1a5214ac29502113c263a187228b8b171c2e2869482fb0a6430a8e6c827b05f41a1813c9de318a418c4ee981f603f405e4e3b816638ea2fcc5f90bee13ba321c6770c853a662a78e469bdb17ec1ce8ded02ea105a713c52d0a6602b250cc6a30ccd117e1ce86208703007c1e940e981d202ec2c88de51e8a12f40c4809f01360e046e984bd0b223d0435285b5071e3c221c0c68f0a460e046dd8e2f02f6117c6e443818d0a)))) (q (q (ReplayFast.packedGroup 6 0x1fca261c01508fb083411543818ff2066c0cc831102461ee41c0833b0fd10e060cd81990622048c4e688050fd1083e00a8195032e06646528c4719ca034c0ef8b5303aa1f320c2c19b032e066418983110d0a3d1a0c1cc7b17fe0804652407380e606540cc8b2315fa08042da8b5282f3077c3e640cd832a065c0cc8c7b03aa3042058c01503320cb40ef8b22815f023c17187b0811f066c0cb87490f6100561c0808f002a02bc066841d0f1102be24882270faa106c3ec4015811e0e040578789044e02e410787cb0f9e1f642c2867f0d0e061c05887cd063e3a8c578848d0aba158c2b087d301a6027c3ee80151f5d02c64e687fb100e1f5c18d87b7092a3a8a057c0af011e1f3a057c0af0702023c05840cb819208ca058c0cd01621a843e5831f030502be0478381015e0e0404780cb019a066c0cb81991d961c643a981790b261f3411289cd02de1f5c7788e090fb905e604787d8819b12443ea40cb8d4212440cd80af1d463b2c73f881f139a20f424a84930f860d3c42040af86361fec3e6408f8f1a169c0cb81990702147c2c98225015e06540c2808f0d42032c1b084c30b5e1d4403280cc8197065c0cc8593044a02bc350817908fa032c3fd831b030511f624f87f882f302bc0b784ed0336136c27484e303323bc43cc80cb83060c7c3cf408f87020dac28f8197044e06642c9822502ce05e42d3878d0b6a1244276802309b6007c009882d0fd236dc05180cb0d821d442db878f106612b43d3848f105e023c6628dc90c4e0d4473d847d0cce17ec2f747a7832a06646d48c65040233da3c7c1850d32127c261478d8702147c113878d0a6a1e3a2d3c3810a3e089c2d3878d0a6a089c3c745a7870212442d346239de20d4a2d3c41d0f4d147e1c0851f0c46169c3e384e909b6138c11980b9041e15f43d780d31fe61ff40ad8e351c221eea3e3c51f0c460e046db883b092220e42c3882b0f5e061c16a89b48c470e0424886231072106c41d46238702124420f8419107d169e28f84e90702124411987af05aa02e410786870cfe136c2be87fb09c638d433480d30ffa188c41c85a71075188e31187c68ffb06540cb895e8f8f1fdc3fe88450aca35ba3d7c195032e034c80345a79ac620aa28fc23309b613a43e385a70af61ebc1c088030922204404f851f0fe21fa43dc87f908361294751451f870202e410785850922158441988410a3e1f22408c8431022200e04f88029087273404f8358902306540cb8c47194a07540698b528b4f1f1c4e683810172083c343867f092206545cc84a71086157404f880306a6169c41688310fd220340cf88098836310a2d3c381100602e4107868d0336065c40885a705aa0b7416d82cd1011169e1c0880313661c5c3b083810922169c3d348118fee204476587130dda3be2421c66d013e0d4a403c19b03323cb23e3c3810922027c40188070f8e20b441889bb0f81201e250848f0f891f1e40387c71086046c72b87f6900f0e042488ecb1d461c6420d86cb0f8637dc41e48058f7224ec3fa480386361fec40087e90f820cac40d480190021ee419087e490030c7c19b87be8fff1fa4419832d10351ff63fb8831063e20923fdc19b03320c44189816f0d0e083a3efc4db09c614ea3ddc6230fee159442246238ac6157c3fc4491818a1674107438184560e043fd87ff1d46188c7f98db71002007c27484a30922201c40280e907a233121c0c3850c4620043fd87df0ffe13b426d84e909c63fcc6db81870832200c53c80e90702201c4e685650946375c3fe45a78b0e106c2d346238ff61ffc3118e3f0f761fec6e887de9c7f027c1144dd19bee20144e687fd09423a023fdc7df0ffe0c7c19c83310ffa201c6e887fa9baf187c76b408f803e004c04780a28c8f1a5c32349cd825e27326e8c19b03320d341c94da78b2e08926cec3850e7e39ba6c4c1c3099a08ea6b9c4fd1c55358e0c3841b0b0e26d26afc2170455354645485611159350e0ab89b1811602921b7c69b13620dba618c3850c5a18c47b54a97889e10e46c44a558896112421a8d8c94030cbc4d149cd833606643198318936b1a7c4da49a1985e30c42028c328f6732d45a340778a6a01da3d4c6870cd513ae016901689cf1a1433544d9883204721c2c4d9070a1eca270ca97089e10dc6a844d989d6136427384e10f51188e31187131d95255e6b984371ac524560b986948e9f13f47bc47498bfa0b3239ec12306211cee4d089148ce700ac27b8a550349125e12182cd05961a144ab447189ea3d82237c6850cf61862204c6a31fcd0fb628a8fe0823b124408e43bd892e11c41de873d0e7610243a4874f07da130c21b867308dd1ce650089cc8e6f0b0c0e746478ac2191a33ac3e11b390e162fd838488131cdc39c873b0ea219d42044cfd8ce235d46718201188919c667e867118e133f60ff820519f934e62c88410826b090c09a4d358ba210aa0a0c141055d268619d8260922b098448a89a097df352c634826f1ae12dee5bd827d13992dee5f78b8b04ce2dea5f7c26504fe30a223ec69508fa289a327c6590c9e1a525eccf0908492eb612182ee9757106c4a64ae397da11146d3435f975a0d7a2a5c5490a961a521d1c3a315bf181c5f74ad9858e3e02567c29f05dd2b1620a81b295770f9c1ee8c4c956b29c4559c0ef0ae12a061f08d42821b) (q (ReplayFast.packedGroup 6 0x224787413f81c6079205ec385041a005405e413b870e2d0208ec45315d9046618e8328819b1a1416940b18a6a03340588195032e027c2c087a50f6a15945ae82ef015e0bb2066c07306361fcc0668ecb0fd1033600a819b032e29c43f181b709da136c27484e30e221b2471d87f10b2229a43f540b1802a02c406681df01d313b426d84e909c61e62066c2f901d2066c1a78073063600540cb881b103e162c059813d036e204c538882081630054106822900e60c6c00a80e901621fa410987f0816301cc07483510162067c074807306360054066882d13e2081c37940cd80e60c6c75840b180e60c6c00a880d0426203a039c0150036004c08e813f0986060c0ef80b10276033403940b183d202c41078788816307a400a813f0306077c0cc811d19c21f4c20c87890986046405880e90fa907a600a813f0306077c0cc811d19c2108410887d2830702c42618119030603a417c4183816204642748211003e0f44662813f002a1fbc3f884d90fe904fe0cd819901620e4c3cf411d8232066c0cc80b107260be408e81e9013e04fc18f818301d2085209fc2f90232027c058811d027e20ac07484191059085640f8419103907a60f482110fdd07a608c80b1023a0be420f84190fee03a43f8411d85f2046404f81e909d2136c08e85a10afa066c0cc80b107261f9417c80c9032a007c0cb821505e6323468f8c2509ee38143ba8b36842b07a40cc81951832065c641801f1c0a2cac0ea87ca83d304742d08015032a136c274819903d2077c108857d1dd9084617c820f813e04620f4c2f90232027c08e85a103360664058839309b613a42be881d0ac606540cc8c6703fe33e208ec2f90232066c0cc80b10726007c274809f03d20844074820f07a2331408e81871035084600a819509b613a40cc88250afa077c776420f83d2046405882f9013e066c0cc8393002a007c27480e907a2331408e881f103a208c05983bc83d3046405882f9013e066c0cc8393002a007c27487e50fee1fbc07483d10fe233140f4411d802a0c7c415882d023a20ba0f4c11d0fe9061605d8de48307209420f881c827f20c420f882a827b3b2c3788214823304f408c819b033202c41c988010fd1046609e819b033202c41c987e50232065c17c813f19160bdc3dc80150fd23b2c38c87110e1e1b2471d87f10176130c53c83bb03061fd47558ff283071254718413f8a3e1f2a09ec119003e004c09e813f0402028c0cd819901620e4c26185b5041d04fe09e819b033202c41c9801503be1efc7f9813f1d96206a09fc1951886066c0cc80b107261c6438986cb0dda37dc10588230aba189c253866d0d4a3c1c412841b103d04f60cd819901620e4c00a81df0f7e0cdc40d41198232066c0cc80b10726005410681970fd21f2c114822b100231ec76580cd036e1c4459187e30d9229c44f883b31e8a1fc208cc19b033202c41c98119103620041088199033602c41c9813b0f99046608c832b04220054106822b02761f3c76582fb0e221f5c36489f10faa3a447f9413b8332169a08cc211002a11f40cd819901620e4c00a819509b6065c27187c110023b2c17d8a6f18f6304438887c50d92189c3db89f103a603343e18ccf16463d141da872481630e0424f8183070204ec00a820d023202c409e85651c7e207209ec183016204642c2819b032a007c0cb8013027a16046238d0d194a35d40ab8db71c0a2f3c0648b5304d235cc40589bd1ac104f60c180b1103604642c2838109d204f45128d74827b12a44118187126902c608c858502760054274819903be02c45128ce48163005410682290276161400a81df07021594069809f016203343e94119830616141c0813b002a007c00981190f7e077c05180d3016203343db4119830616141c0813b002a066409f881b03be046476d8ce30e121c1c38186cb0dea1de409e86470f1620c415c8184827f16141c0813b002a06540f487190e221c4c36586c90e061bb476d831106ca080409f8ff3188a0fec2288c3c86cb007c00980a30276060c2c2820f09d2289215cc01305710c460c18585027600540cc8ce313e2207c1048183070204ec00f80130ac2209405182b9992a29e20c2c9f11059060e0cd81990622048c4e68381030612940c2418383360664188812303060e0434d81170b0a04dc3c94211803e004c051418589261f120c1c199030a20542c2813b032a065c1088183002a06dc3e742118336066418881231fe61f041c089cd105e126c0c28815022e0c4c30d8585002a0d940cb83ff1a16338c65182b904221a6433c4585870204ec0cd819906720d0c3ff873d0f810e0609d819b033220cc1c0831f066e20a439e87c887030e043c8813b002a06643ee8585036e20640c2882903be169e06680d31645161609d819509d2065c0cc8bff18f608045128ca48703285400a42f9802a0834114413b82760e0400a820d09da136c274819709c61fa43fc87cb0f721f941918ecb0e221b2426182290a3e38ec3f88f4519420be41ce87ea85f3006c0cb84e3075a0ecc04f8b110b021fbc1d882f90b090ece00d84e3076516160ca81971de904ee1c081331e7a04ec3fc42f987ce327a09dc19b032a1fa43f2869b03d2187c08c84a50e321c4438986cb0e061d5c09d82f90c8a03cc13685d9055a1f8228fc0150336065c0db87e314e2) (ReplayFast.packedGroup 6 0x3cc6f944af81e637a21e6c0f30f010eae079869482f703cc0bd423581e617347a94173880a01343a3842482d703cc30f83aa82d3133c26683c1000e0e62079c4bb11c205cc1c3816b02d20f3421b8dbd133a288c4fd80f3153505ce11a8172891f00cc06983f19bfe029a191c4df09ae14e20b9c3cd046a12ec1f88a1b11c208d40b5816913f62a64079c16b02d227ec34484bb02e603cc45f82930bca0c544718323116d0fc611a8dbc879b36f41e68ab7145a10dc4cd8adc879b36f422784391452286a11ac16b095e05a20bec3fb071d03ce07984bb114d056628d83b881e705f40798295046a0f340ac83f1087228b20acc15901e508d61e6823508761d22213c15b096503ce07983cd8f1605f2079c78901e609640b58169079a294c5448aa104f63ecc51643cd88721e2411a8a4915ba09f454d4235884e26744cd83f0835700740fd417d8f0a12e425d80f314fa2654547817d0876284a0bec78501e61e1c53e40f38f0a03cc133826504c605f43c583cd142505f60d58a2c81e708d412c848f01e6042456d40f3891e09b43c280f3152a267421d8a8e81e7123c14a80f3046a05ac0be8168891f08d43c2816b02d2123c0ac8a13052a05f60be873e83572a540d58a5282b305ac0b481591495123e3c28a8b142e1e3424781ab14791e363c28a8b0f1712ec30a88e08f13096408447858f0a0b7425d88be8f0f038c12c816b0eca05a23c2c4bb11011e0e252849312111dc60ec89528e4b146c1d7468190f60b7445c448f891e2a841318a888a1f147429c44bd8b6a386224cc61515c1123e135827d14fd0fc625c84bb0e7e26543a48a2287c71c9449143cd9ca628e20b5c435079a26744db816b089a1a24340848d07c619b480c8a2287c705ac24783cd133a0f8c21a8449155a0fc45618acd080a143c55c43cd936e12343448681097612e425e866709323a7c1e6801d085a1dc456e843d156d1dc621f8770893305ac3c18789091e10143c2448f891e12643c3478988962b2a3c3c4b9097a12844924785886a112c56e8a1d157d123e25c84bd091e24923c1c44b15a905ae0b58783133a113421a8a228f0705ac226844b14591de6007801d020905ae0aa816a8ee3115455647678c2a17b20b5c9b702e612341f1816b02ba266c34486810cda0ff421a844915590f8e1f184bb11ad1d2656e828114911cfe39f8a2d140e09ac507473f946a2a241348a5287c71cfc1f183db07be2aa4284874887c70f8c55283e515810f8e28483e28ea300344fa47498e7e0f8e3a483e907c62b023a4cac907b62b4a39fc4b9097a390a39ec7090c311c967eb89168e3315d42bc84a88e1f00cc77e47098bce177c0db470795be32b4785470393ca14d446e46f5829e01ea378c25704a60a0c4b546cb87ea3d62360c281175119e63138f6e8c8f17ec30c464582fe1f4a315c4ff0af5187e02f8efa8bf314cc29681b6819b3e9c12181e3019917be624826d1841170e06180248b4f32b420a8f7e8b33140c01f83f307620e422c6c3f31c7a13546d9458582fe1f3a2c1c52f1862160627181308afb021c7e4451f8086097a277c51d032e140430881ad0b8a155c0db406d805201b21c2c385156113b61c28a4c89c70e1431544d1870a1342094c385025104861c28120823f0e1408f44d9870a389a261c3850e7d12a61c285f889370e147744495870a3e4223ec3851b610ef61c28f6a87670e146b44393870a166205ac38501690e361c28f1887030e147384365870a1dc21a7c3850b190ca61c2876686230e1472c40ad870a02b20f1c3851b9506e61c28582804b0e1401241b7870a13ba0d7c19b032a065c0d78c0d04d2323a0d7c19b032a065c1408bfa8047066c0ca8197171e2de2009c023002604120c9c3c5030905fe03b8796816301dc28f40af89ea1dda03bc2f9015e01dc00a820d00e6066c0cc822b016216d41a9835d139a06bc77887a1022e0c4440b87bd02ef125472b40af802a02bc039817705320a5c0bf8195032e2de42298c0c82ef05fc0bb8015032a065c0cc819317f2077c1a787a106221e720d7c015041a066c0cb84e303320ca20c9c015015f06dc057879c82ff00541068229034205dc12c8015041a01cc0cd801f032e066400980d306ca0a5c14c822b016202ac0bf838116722ddc58e8b3115e606bc2de81b9036e078c0ef80d914e21e140c94381833208045738b3308b6116459283fb165d06be00a84ed0336008c0cb819916722ddc58e8b3115e616f40dc81e303be03640c981af0f0e2dbc4e6843282ff01cc14c8297002a07541c081df040205fa1c0c19703322e342298c8886cb06540cb819916ba08041b281d503b22d6a1b2c19703322c840e98b0e82ef00541068f3080ef00541068229002a08340bb822b00ee0bba0bbc385002a0834039822b09da066c26d819705ca0bbc1a9835d0bfa1e0c16981770fcd05fe039831b0f3e1e4c3d0834d139a05fc3da87ad093624d21a7c015041a066c0cb84e303321d241658fad02da1a1418c882686530b2c7d6816d0d0a0c62188c015032a065c0cc81b705b60c4218ec6d308490c465ad8bfc8163034c05842f781ba0ae62e1824080ef02c4009801b00ed05c60b88914816302c43d1421588962a5a108c31b16f504d61718134841f148c4be42078ba223d20f4c0eb12ed0796281838c8307))) (q (q (ReplayFast.packedGroup 6 0x14ec3c2864d0bd5267650e80d5019e034c1138a3919f236145b581ff1ade2674023804b1d8e32f24cec4fd16d62b443ef8e290192292428e858f1cee3b1c28082b1001a005c0878dad0f0e26741eb8ec51c921c7c0ec819f0df6352417782bb052e347c6f88bea9493257c4a84a39943a38a406982270fbe3d945138201147232b46418a3d83aa254251cc201040a33846748a7709ee38a40698a2701aa16dc2d880cf044e03247a28cf1009a1bdc0ec81d519a6320c2b6851d1cee3b1c161878f10261e1c7e383ab0fd628d61838401145b21841ac46f7929a24cc72483e10ded28a631b8566944f2cac1008b0494472c941008afe943b3d941138a64943701dc3e849c7833214a429a89c7075217ec3f049e198d210e463149db880a20aa4e7c5310a5606642db85b104b60b0c00b84bb03e91c1e1b486070e0e0c562ab83aa83e72dac0ec8c66811b066418282ef011a090c25d8685108a0c540f987d68bff26845fe8c2f084a17fc35749c3926e266e4a2894d12660cc4109499786ce0bf40d684cf05550c160468369060a0c0c4cd430f86d2044c303817b061e0eaa3dfca711efe3c2a046c36903ee02342ab89968c870da408987bf1bf9182628c8608865b190c4e1832d13b5271e0fb81f509ba3ef24ccc99913b20cb44e0499986720c7c4e5491d8b8a173c156482586620cf419f891c85f727844cc89cf05f6271a152c0830a8e0a92400c825100209dc5f64a178d9a2aaa50ac29701fd284e17e825109ca391a403c80711fd1e1e0c4814501361e1c08f4a0f9c3a2692316c6310c5a17e2503c4ff1365201e4038e1893f71e1471a435b8a5214bc7f987e106220d6a4fac51d0f86047a45bc5290fc20c441ac4319863218b445b49e790aa2fd24f2c54f14422b5c254865b0c3115f601d857c93a3090c1ac42cb85960b340f18685108a022c2ad49cd8d1a19fc30c49bd956637f2476c51b1ef512ee1b383ab097623b24dbc55b09a126a634289a8936b2eec6a5845b1a6d26ce2a5857a8243025409043058aae0c124d4c55b108926963198f6c933b1e3c05545758af215d442248f5812e027c0128359024e23d226dc4e909b615ea4cdc17b132f0b141d5498f81e60eba182c30503ed26162e68e7a88c30c641ac440f88c2103c0bd497f81e60eb24bec68506020b4a430c65310c125de42283aa92eb0d645cc835292bb30ec60f826d16f9253e16882d305060bba49dc6a30f1124d62c9820d002a0dac35384a9075524962d981ce922f0b0c1d5491588ae1eda484c7b708b63a3a47ac249063123b631681b68c07265c30181b6916f18c40db48618cba0eaa42bc303028a0d622cdc85710c2115c2cd48619a76116c6aa48579bde2edc22a8bbe90ab1144229844d1b2121163028601036d122627181290911210e2aa83aa8c27183430983aa908330b461b845716f917ce2e785f28ca3194432d83aa907f174c31a483d97323ea2230c05f08c120ee6968d2b148634a241cc089150519a603986a508fa19a239bc5250e6d206e40d857a90672f042268d5287a3022c1e880ab09ba39040e84087810e3e520e8c1b5007205ec0f181d090631794417c6a30cd1047e0e7811f03c605ea416c11f12e920ae27a83e702cf2f643aa415d82de059c0ae482986720cdc491482782a2051c0bd406d8d7e01b2412c8011705012602482ee90472064381482191da0cdc19c88f0903f17fc212481d9a660a045da431d8e42101418e47f78fee35c240dc4a9062120666208405187d1d263a48fc684f309e462448178f1e029a40ac0e30049204e06a80cf02f520460568666901f138c3f7480d8f1e00923ffc7ff10ad202e1b3834d060a1aa43c248078ca21e12402c4a910072e64188448389c6120a400c27504f231a231fc6410c7e36b23ffc41d13091ff627d802f12fd1fee27b84fb17ed1a3e0dc84648d071a3c34186188ff317ec7cc47f785022f2a3fac7850a751fce2e782528b07006400d80170a52160a3f8c5b11f6d1fbe2aa83d48fd712041ea47e99a8e34b43208d488fcf214420e894c8fcb274443047e389c612223f0c36718620eaa3eec30702f51f664d4841b13491f5e093802488c3118477b47d38f0e3f1a078c10b01e11f3e4b58fdc8f9b06243a445ef8e7217bc5bf47cb929e21448078baa8f9313447c747c7817a08923e2c21714811f0e02e805902f51f060b78e411b76165420b47bf861205ea3deccaf085d1eee1368df08f73050c0bd47b78f6e1ee45f9845517ad1ee621e843f17b91ede7f88bf48f6b031470147b189fe0ca46ea47af8a0e19842da8a251baa3ea40d682f48f5b13dc0d1461f92ba124c4b040f381e6187a3d3c0f31df91c3e079870e89df03cc27747a581e636723d1c0f31e81152e079854a8f4303cc513464f81e6193a3cfc0f315b11e760798f00811b03cc046450d81e614323ccc0f3131d1e4e0798ff48f2303cc76a478f81e621522e6c0f30b99171607985c483a303cc0e8478d81e6392a3c5c0f3198d1e260798f8c8f0f03cc76e478581e6279a3c0c0f31cdd1dfe07987e68b9f03cc2e746ff81e61bfa0a6c0f302991d260798f1681db03cc076474781e63bfa39fc0f319391a560798e208d1303cc3bf462581e618922d9c0f31cf9133e0798e54862303cc18841ad81e606b2266c0f30b6512ee0798e228973) (ReplayFast.packedGroup 6 0x32410284791c6e00ac06a87810a8e26e40ea82590b1e012c03586bf0e4e1d6c6ad830309e11d6e238844f1b8636822c7c97b00d61ad435f86ad0e4e163c6bc84711b29163e28a839a8a8f32ac1f08cb888f3081427b8227148229e453285570a82373479585a101920ee42a3802b08f226e40ea804b04b201ac78e89590d72356c04f875d14520d7223ccf2b044e37345328557148229e41028547194211e41818781008e083c4094547969a0c0c29dc0d50f0213c640980f3041d11e610282271f4638a40648cab19423c7406785b701aa401c18282ec86f700ac0c68ff706f6020c35586b50e8201ac21281d5080a32da207c02b190e33cc67a81d502e50f2e5298b1d16c60f0c5b340d79d9a035a087cb01160a2be457b810f1605078610089b903aa266a06bc2271eca38a4064899d01ae0784764858f195a3b1c2788f45008e0f2c62a8b0b0a8e1dda1e5ca1d044e078428e8ec700b2017400b8cad1e8a163c2808e2901ae07f44ce87df1eca103c6098c4b1026080c61e878714960f2c626440f933a0f9c0f082271d8e011c6568f450b1e14047648e2901ae3d9406480af16022c3422a8b0912562c0c1e5c40513d1078671480d703fa26747b281e118aa034c06a83cb0a3614ec278850114d2103c1d4816b14fe11e4623454787ae3d6a23cc2ed05de29c412188fb1332051c7c4440f81a62c2c06a85b10b4203242018fbb14f2059c1eb83e507a631c423c8e4d081d0f2e06b8e2903c2315406985b71816287460e81fd133a089c7b28f4518b629a42a38c611c7a022c49583d50fea027c1e588fb188d151e1ec83c38a8e043a0f0ce2901ae07f44ce8a1d1eca168406480d30b6203540f08c13144615141018c3d11b6146c29d84f11bb20f0c3df84031f7629e44a8875b07ae0fa41e98c5308f611e4207c40f0f011d6e3ad842492a318dc31d8c5302b60fd43f583d28f7f146c71487bf1879236e06b8a1d133a07847148c13040630f42a28c0101a6288c2db81fd1e8a312c1e187f5189a0f7408747f59eca38f404583d5013e1fac33c864d0a021fd23f5c35d06b20a0c4d243c39ca225420f0c0d51c5207f47b28a5f0b4203241f384f503c2146c29d850111b620ac3aa84030e3e1c8c2df83a902d61bec6f1875d002e25b417682ef14e2181c14182430f021fac6f085670c6e266431a8c11188211ac04183c292db13d465789bf13c6303c61d809f0a8a080c22a8567185630dc31b81e906ba0d641558c1f04b20bc45338a471869236e28d853b0a02034c71482271eca2be4586820308aa2bf4584815b075a292453f8a79192a0fd44b6803b0ae2236a53fc51b0f7d0eb61d68a7f0751078627a83e70b6e16c40698e2901923d140f084290eed2a0e6078a7d840630aa14dcbf904062ffa0f0c3e71eca38a45808af915ee1514101810f15fa2c0c71e808b12560f5404f8b0908aa2c34280853b0a321e1470f864d06b1043e04184050536290a06bc99d143a089c3ef8f650b4203240878a7d01ae06d428e858f1cee32b4763803909e214047a2800d008e005c02e80590b62204c0f082c30f021fac51a8ffb054b0a940ff8cf319ea0f6451ec4050de32f6476242a599ca35941528d6a83c303240f08d3d1b26076425cc2771c2907861138cad03c225440ec837999b207fc69841e19e8a06d401c85a101921e1c7ae83d71d8a392439081d90da6350421284051496351206bca7d021e287406480cf01aa035c28d853b09e214040f0837901b633b46588d9303fe38ac1408d6104b212e45ed4379943a0de451e8a8886f3032448941e19c52043c5418a7c81af03247148a1d021e29f4015818d133a089c7b28a5f1e8a3fdc5418a8b1af633b4658837903aa24cc035894d03c2077c35a84050d5625043708d7f01ae0fb404583d505621bc44d24a8b9eca13f44898a8903aa35cc4a28e4906620f5c1ec8e3d1ad52a2664381ff1949244e24c82ef04b20a5c6b98b748dd7321c10481d50dd624cc489894c950701945344a7d821e267450e82270fbe3d942d080c914a607fc53e81b50a3a3b242c78cad1d8e00e45af8b530a023d145b1800d002e017402c80d502f61e1c7ae83d71d8a1c843698425080a292c5b34a7d821e034c53e8b5e94ff3f1c1fa8a7894fb287452981ff16a638a45348a6f89320bbc5bb829708b62bca534cb5d12a1294e0698b30821f043c1138e77195a3f4a51ac1b500721e1c51a8f5c821f080410285a1143a26740698f2f021e0324529851b0a76140406780d514d2036c63e8cdb19de26e412c8281174612e601d8155097129a628d80c91056397c51c84030e4e31ec2df86bf008e01ac0ec87bf18f1294e10082050b423d943ef8a1d133a034c797810f1e8a033c06a8a53147a31f2529c201019220ac51c803918fe29342028c811c7a022c1ea82ed013a0ecc7078fd1004928e60258a38949b080463f8b5b009a07644e44a3983aa2722087c99d143a089c3ef8f650b42032459289f71646033c06a8e5f07ce1c7c39086ad0da610942018a390a3a163c73b8cad1d8e14040878b27002e1f0c3c384051652292e49583d50fd6382c7ce4a399c5228e428d83a914921efe1d482ef05da0a0c3df4a49996a32bc4df4a39961e386c593499d943a38a44ce81fd1832319c6278203188638a42db8a39089e31a251cca5f0a02)) (q (ReplayFast.packedGroup 6 0x16c4298852b041e1e0425d847d003e0d6404d809f028a204c0dc88d6841f1a142ad84d111c107b606b8179019216847148479000a070403785b70b6207f4298852b09ea20ac3aa84030e461d740f6808b041e15141018567057218dc11d880f02e20bdc045814506b20d7409782ff024e0f5472184e5013a0fd447a83a50c1210cc1658a331709083e06484f51c52083a0f6c4790192168427a806f105638a400281c1047e080c15c81ed05ef18e414d42b9802a161403b80b30b16385c09e41ed819238a406b852b0a6211e400281c100de16842d885b7047e13d43aa87230eba37842b3871f1bc6377c415863903d90ade0f182ec83db1a6431b8c050106101c7a784bf0c3a30240ad835905e212ec0f685f51c7108fe27a820f8c722fe20bcc0d700de01941dc40b1982e163c60a406f838211e471480b107ce01ba058c0d315fd01be71481c103fa001423c80d70b42032405880d315f215141018afd00de083c0bc87210da6109420184bf04762c24274892a82f311440bc815515c908ee04585310a56203c29d420f89ea05140bc87230eba159c25f863716120fd423d84b482f3397c2248027192a2c22087c1e30c1102c671481c1047607f400280d70a6214ac6f080d30b6216dc57c810f04062bf40bc820f01621f6a107c0d309761a142ad81b70b8a17347fc41799c52034c57c820f002a02c40bc420f83fa29e400f80d301aa16dc2d880cf0a6214ac107878108fa0d6404d8155028a056c37f8ae516121104583420f8d0a13c42ad8145036e13441ac85c5075e3a3400c8b711f8d007e06a8017003e02543c78359041e11f43c0423b81a62bda0e0c00508f20324100820503820fa41f383dd19d631f466d8ce702b6034c64a8b25007626e45d1825905020d743318cee8383081427b8201000a11e42d080c9038231f466d80d31e5e2c944dc81d50096096403586b50d721b843a1875d084a100c4ac809f012e0d4c1ae86370ace132c2a0872b1e2224ac1ea82b1141e3c820e0c201000a11e406b85310a56168406480311d8a1c9c39087230dbe1b4c3ae8425080608ec51c80390382022c15b84bf047e321215bc205040228e463d80390b423b1439086d3084a100c38f86fb18fe293402689c900ee067c40782ed15c20bbc3c082b1057e322414b8c771be22e320e0c205040231ec27b85a11902150c2b38637097e32140ad835d04b23ad40ec81c116b508ee23c80c90b42035c76287210da6109420187230eba1c9c36f8031040a08040028e2900d202341da89f7164612fc597815b0476022c11fc3f514b60f3c3c0847b09e108ee1008205164613dc2d08b290a86159c31b835d04b23ad40e987b303831fac259408d81ae01be06983b880d3034c587400588f2089c7148a4105ee2aec17b84791e5602241138dcd1482034c53c82f114ca155c272854103ba035c298852b1c521684064875b011a0c1451f8c01189a1e0427881170606049c1848123187a308c00284c9098a393c0348e5103ae12fc0378c53084a08ec3a08b810df609940e0406f80de230a11dc29f0ec9070611d823f05620374304845d18a101be19b8e250e221b244f8890280d301a44a3833711dd01a6203804b098201a403786e280d3012c78881c1056e1b3c4f840059802012c0cc8069000a159a034c3390686246a002c7590ebe1bec35e8069004e0014014802517020e94635860918a20ac415c406f8d7a01ba182cf2b044e37345208a7914ca155c2a08e290b42032427a882b0eaa1c8c3ae85670d321e042fa84f10606048c182863980961dda182cc0517fe101c31c8339068638e4480408d844e290471485a10192033c2db80d5011a312c600858f18990236214822714ca155c2a08a411f4637342d080c909ea20ac3aa89c90e461d742b3878703ae268417682ef060a3f447d38819011a0ce41a1809d12311e1e601840518091d6e1138a4114f229942ab84e51b9a3cac71485a101922bfc57b8b030f02163c58084f1086e3df4583458f9486101440f42f788f202241138dcd1482034c064820505ee0f5c1f483e707ba35f45ab8ca91ab2056c4dc82fd0156344401d826917a50bde10284f708f23cac1138dcd1482034c53c8a650aae150406b85a101920bdc1dc878109e20c0c093812f0612048c2c78a3913720754683825904d225645e287650801163e64f87550e461d742b384bf0c6e12cc65142f7840a13dc23c8f2b044e37347d18a4101a629e41788a650aae13942a080d70b420ee406785b701aa1e042788127025e0c2409182f706063b145a542f781123cac0cc871f0e461bec3ae85670c6e215c59a84bf16a212d404e8025074a182411a82b105ee2d3a278c0d509e10c765898b15162e00c418e8e5e88f338a4064847901a6289c2c78c4f1832080c621875b07ae0f841f58c5d18ca022c0ad80ab007611445c1475b980e012c27a87551e3a1c7c80386fb15c20bb41778c69056209641418297184a37c45c1458f840208146748c8319c226e40ea804b04b23c741eb83eb19ee041c7368ba5050233ea23cc2271c5203247958a651b9a3e8c520855701a611e46278c07160a317402580cf0b6e03543c083e108e23c7438f90070df60bb417782bf056229c4182825910723094358812f046a318a23cc0d7044e37345208a6514f2034c2ab84e51e56) (ReplayFast.packedGroup 6 0xf54630808b070638f41e7878109ca13a4092803f007631545c483e518e211d42228c6c87ab0f5c29883d91e663152046c0051c5202dc6058c5b149e319c7a280d70a6214ac2d080c90b1e3184045808d007e0fcc1c18e3d079e0ae43c084e5024b02ac037812510250efe67a81ff1ad50c3e67c81ff1add070e36381ff0ce233e41f28cec816f02dc1eb80d70a623ccc04641c1963232c207ac0d91fee00ac1eb818d1b0a36644af8d9f197a0ddc27e851500d60f7c71586b51b520964356810707322fac1df80f50d55036609d8b5e816f089c05b8e771e16238205bc1c11e8a163406b852b0a62034c0e0803f016e00142d080c903860c3c20783cb03aa036455e83c3158d0f2e65b8cbb06f7101421287330add036606485a101ae0014069852b0a62070401f80b703860c3c20781ff1fee00ac2db85b100d61ad435683cb1c3635946cb837b057212fc1ea8d9b0b9e0d8c68c80d917bd0f2e65b817319750c3e00280d701a614ac29881c1007e02dc0e18ff7005638a40648d9912be32f403584c10d69070e1e58b6a838303542db85b1044e033c0698f45000a035c298852b0192070c0cb81b51cee3b1c01c82b1001a011c00b830f07a2203c3c082c30592181c42283c9046a070401584c91a7a34546c581d904ba1bf435841c196be2d1c59c81c116dd0c3e06a81c3036a00e41138ec70f86017400c8017008e003473b81970b6e16c406780d3000a035c298852b1c5216840648433061e26a43c084bb146a11f42718131013e0cb46b782a5854a3582187c02b056206d401c85b70b6216846e6830f139e1e7c181812f046a13142648d7b1afe34f40ec8172899313f47628e490e3e067c0ec86fb1a061ac46a744c59b0a3524680877088672dac5b18b5f147a2d9a0e1c00503863fdc0158227019216840698e29016206845208433196235ec28a81d500d61ad43708f11056222d41768d3c838703242d0800501a638a405881a1044e29045298b1d16c62d7c0ff8515009e3b145a9871f0dc2070a260c6ad1c35070e58e8a6f16ba2d1c74381c2886713f47248b5d03aa244c54441a1860a00ac7fb81a100d61afc3938ec51af635fc2c78cb0834306840ea8cb1196e32ec2028166860b2c745b1858f16cd02c66c28d9912be32f45b584fd009e3922002c0050162043e1138cac816300140da8039032e035c7148f45021e02c41138e771d8e003400b801900ba016418285b10b6e0354409847908660f5c7ae808708f60f741f48c5e88f730641018c4288f3065c1f983d088673c2c7a285310a5638a44d48171097611f42718131013e0514196882318850c16002822701ae3b241dc422195fa30f440c882a821f3d1400281b50072065c1008205021e0f5c11082271d8e003402e80590fa603541e88f5d19c20f7466f422187ae033c11380d504b6373402e8748821f00140da8039032e035c298852b0162089c73b8ec7002e006402e810f1e1616c42db881304423c9c4d4817109761602110c09f11ad043e00280b1044e3b1c02c805d0032005c023800d1cee0ac406b852b1d9208141008f45036a00e40cb85311c521684064810f0b6216dc06a881302f20f44407878105860b2442286010c0e0f242198221060a334466581d904ba3ffa182c2011d8a272438f819f03b21bec66486b119a908861008a23196a2c7c59681c19d8a097474986b082f3065c06489a902e228d45918cdb19ba276c66f410f844e3b1c02c805d002e011c006852b1cee3b2410284f7040206d401c81970a6238a40648ce9144e338472481d90b6216dc4098cd3058605c44078a348163001406b85310a56022411082270b6e39dc38388e0800b035c2988005007e070400280f91e8a163408780d70a5614c4002803f076e03e40bc80b71c52168406480b108f20ae4182447984060a6c203cc41078630fa182c0d70a5614c4002803f076e03e405b85b107aa139418280970f922382182c03f0a621ca2058c0b117f1043e06b852b0a62001401f83b701f205e405b8e29183229142d885b70406310c18282b9036e0f542aa83f301161e047ae810e87ab14c429581b70ab61a1423e863107a90c1652285c50b9a2782109c3dd0b1d05e600280d7007e14c40bc81c187ae1ca20bcc2050402035c00280f91e8a0edc01f85310a5616840648179016e07042038305002a161403b82130fa9101e2c68c7b19ba163c66f430581ae14c40028db301ae00141db80f9040205e42958531007e02dc0e085a101920c1401c8a750b1e29ca182c5b70b62035c00280f9007e14c429583050f0212ec23e83d586b2025404f8f8f11ad0c1606b8005076e03e42958531007e02dc2d8820e8383320c0ea888482f3081410080d7000a03e41db803f044e14c429585a1019205e405b8b27161e163c6d98b28816f16dc2d8822703323cac0448a651b9a139425d806f102602dc3eb41798b6e16c47148a27169a27f40cc808914ca373427283030976043e409806f8372043a002c0d71c5211e400281c103fa01bc032817907ae0fa41f383dd18a6304c6268203187a056c7f983b905ee07b211dc45318ad07b6165823a82f3035c0bc81ed05ef0e7447041ed800a38a40e081fd01ae11e40bc81ed1826080c61e82b9047e08ec16584bf18a50b2e04583f508f60f3a15cc0770fb508fe53c80d70b6e))))) (q (q (q (ReplayFast.packedGroup 6 0x12c715806b04b21ae43a184bf084a33ac1eb815b06b617ec1d6410f87ce2f6472f40dd800a089c0468a41003e16646568205040214d471480c919d2320c0698a2703aa012c4a28f1d07d63a8a046c01f040a080400282270a5e14d435380c914f23d342df800d008e02342d889c701ae00e453a89f703aa0f7478e8ddb01b5035e35385b1138e035429a8529075217ec2df8f4d195a081410080c901e61e042c181451646078463d408d800a14d429483a90bf616fc6f382270a5e1a9c2d880d5138e29dc67080f30043051445b401f800a089c29785291e8a007c010808b032e06d473b880f007217f43c040778d4e39dc2d887888043001429a801f010608040698f451c5203241138a41011a0084034c03913ee28e406d4021819238a400285351e8a034c00f8083044e2904046808b0a5e14a401085b11436203c0d684cf00ee07845264021844e290429a80830116080429785291c522c9403485b114360f9c40784cf196a074c010408d89ee08046788a27190633a402681d50ded020e1f9838e803f08040698205000a14bc29485350d4e168406480cf044e16c406a8083003e065c73b8ec70bfa1e24006801700ba1f0c3f085831b9a027c0a2839102f23382041c0391e5629cc53a821314ed01de27b820118fa260467782771c55007e00f85b1044e08040698f45040a001429785351c5216840648077010600ac0f08f3f18fa327c6538ca903060f740b984cf1ca1020e0648f3f16ae2c4c1098b5480ef032403b81e11e7e32aa03bcf3f16b1007e1c385b1044e034c7a280050a6a1684064801f07ce04ec0f08546803f08141008ec50e4e1c8436f86d3003e1094010807703b207540468a650106155c2678c90811b31fc2028c808107060c0d684cf089e148203bc3871d8a1c8436984250e3e1ab418e81d30106299403b8557099e20ea041cb29080a2c9a03bc183035a133c2278b488043270c12c8952803f00c410284f7040238a400f81e112f6320c65086f70306133c803401f840a289c5a68dcd03060bf40d684cf166e2db4803846c800b0014010801f00e6161418d86a1030e3ab200fc01f000a035c0468e29004223840458a4f0a6214ac1ce880f0f02181c45a82ed1871007e442807711c2020c06b808d076a00147148021044e32b463380f918aa16c42db8c61110a2d741ec8a4f0a6214ac1d280dd003e311c17689a9074612ec312832c81bb025c04e8025156a0bb200fc00500420c6c10586ef0e2e38a40468227195a302c06b83b51616319c07c8c5518c222140eb83d914f2293c00f809b03020db445d4083811a03e40028e29004231546338c6107b229e411380d701aa16dc2d880cf149e14c429580891b9a236425d809d09e204bc0938025074a08d421b8c6c8043035c04683b501f200140648083021e0082041c3690072036c5018d7304b23704174402181ae023417b80dd07ae020c04580d7011a03e400285310a560e0c1e7878109e211fc2be802081bb035c04683b501f2001406482f702620372091cb6b0de22d7a06ec08d01060eec1cb80dd002a01cc2c280770faa103418d8fb91d95037606480d7000a023407c83b5010638a40f6812301ba05a40dcc4bf1b1d05a605b84bf1985048e5b584bf16e5020e04680f9000a020c09180db158e0f645684123800a035c04683b501f2020c06c818d03aa1f6c091800501ae02341da80f9010603640c681d500560324025806b0d6e1b5c2db85b10a6214ac0b48d851afe33b41ed81ff1b1e35840ad820f097628b20b4c00501ae023407c8a790b6e16c41eb85310a5605a43a7801f04b2003404d803b06a60ebc010845d097506360e08cbc82d30c3c1ec83be824729e404680f9010616dc2d883d7044e035c00285310a5606646e684bb09e215f40918fc7075e1174010408381ae02341da80f9000a032404181318072036c05b8a0281070ae40648005011a03e40418a7911b204c411f81248263027404b80d7011a16dc2d882270a6214ac0cc8dcd097613c40938025074a2382092c12503fe2a2405b8d60803f03542958f5d131e16dc2d885310a563d7427888130976007c0dc412599da02dc64340dd9b0a257c7f68cbc8107035c002808d01f20ed406a85b70b62033c53c8227031a14ac5af8b6706ee00c4762871f0df6378c092809f012e02740b48a5303fe020c7a78b53057211ac120804700320e9407986ab046a04c45b782ff01ba2ce2120c3af004a2ad417688b5168d05a606a85b70b62033c1da85310a5606645328dcd09ca12ec2788127060604bc184802516a62ce41d282630c1208d415886b116dd049606b808d076a00145b580f916be3b1425f8b730e3e378c5b385b114f214c4295812514a607fc7a78b53057211ac0ad84b51f8e218432989b7075d049606b808d076a00145b584bf16e616dc2d885310a5606646e684bb09e2051c09784b0816f13f45d8408d800a035c298852b1c5216840648f4501a6033c11385b10b6e035405b8c67149e2c2c62d804d011a065c73b8ec7001a005c3e1812518c211e41e8880f059631543c08c710c0e21141e48235087a31b2092c12507ae0f6c0438c70824b10141588a4f084a1d0435686fb1bc60e640b4856f099630741e08dcd0f3e00241788241184d02360028e29016e293c6338f4501ae14c4295808d07ae) (q (ReplayFast.packedGroup 6 0x3f401241d1866a0ccc47e41c395d62e4c0ea8b7e83831a144db41b98a6a223a0d0c62306b9063601c818d03ae074c4f94167813e0d72002c00502cd063601c89f903aa28da0bece51167d05e678d81a8800b14d4002888e82e700e42d9416b828a204a0b4c6a70b62183c3f04167800a226209ec53505dd04c678f82ec825304a42424127904a241c19c890a824b0cac48340db812a026c06d4123855a043e217876c81eb0c34075825681bb0c7c19b890481b70da40f1802502f603ac16940d98942127c47840d78b8a17aa059c8ab05ba230a002c5b5000901de03b8b0a81632a24605408d853608041028c7a80ef01dc5984083999e30ac1008d3080d30b44169828505dd019e1688bad05a5009e0138af904062bf2013c201040a2c8a010c28b08c1007e0a282ff06b1002e26984df0bd500162d88005044e007c656800b0a5e14a429a86a71c52034c50d80210b3207f401380b30d0a15542718c31098638bc4cc809f116e311a013c00b1c52007c010859903fa00141138a4101161a9c29a8a1b0a5e14a42d080c9004e019c3428555101e138c61884c31c5e100c4cc809f116e11ec4158c3c80cf14a429a86a70b4203243c48781099e17ec1d488b1080630b44158c32804f38a42cc81fd0a6a286c069852f0a521a9c57c820315fa009c342855509c622dc04f8e2e804f14d43538789099e22c457d4021800a14d400f852f14f216fc0068ddb000a1a9c29a8a1b003e14a453c83a90bf61f842df804701aa034c714800b0a5e03240fe816b0f020c442c18999028a051c57e8c3d188e3d44057401f8016001429785290a6a1a9c7148f45003e293c2d88a1b0042022c4078789099e22c461c40219c52002c00f8c6718b6034c58585b1000a14bc29a85a1019231840108f3f18a900862028a4f07b2059c1bd858f09f2307460584ef18e9007e2d8800b1c52001429a801f010607f4113808b1e8a14bc29486a70192034c50d880f0f12133c73b88b1185a30cc57d83e7085202ba00fc5b1000a14bc29a8f3f000a1a9c29a8a1b01a6002c113852f0a5238a42d080c903fa007c0108abb004e1a142718c310986266411088b7013e0bea013cabb0f12133c73b88b10bfd00867148c4f18b231741f0804d015d007e06a80cf01a63d1411385350b4203245828aff160204ec58184050b1e043c4ee8af7004e027c04b808c801716c4010808b00d216640028227003e14bc29485350b4203240698a1b0016100c05880d706d20d9c01c80db00ce07546b98a85127a08dc4a040d78192168471480050a5214bc00f822700d232b4010859901161a9c06985351436002c20180b1148202cc342855509c638bc1eb809f116e0492059c535099e2d7443d40b181b2048c2aa84e307ae0f4a005c535143629040458599195a14bc29486a71c520ea440785fb01ae03643c087e103fe00e406d800b153e35cc0aa825906a501de0ff8b52804301a4002852f0a6a29e42df800d1bb616c4002822700d229e403b8021195a007c71480c901aa02c40598039158e036c1ec80b6816714d429483a90bf616fc0b587810b06051c0a281c3024902c600280d5044e01a453c80770a6a16fc7a6801f0a52280c52980d902d607fc2c1814516a501de29a85bf002e1a9c7e589c6804300141138069195a007c29a8e29019232f406980cf0b6203545b5895f009600847dd8a790e0a166467c8d8503fe13f47248eaf128900862d88ad10a5e14a429a86a70752379c0b589c70bf600841874069803e0014113852f0a5214d43538e2901923d1403b80d30b6202c404580831436203c3c48e7701ae07fc06c806900722a7c06d800b016e00ec0aa8a6a80d338a4002801f00d201dc06985b10a6a02c4041852901163d142978a1b101e089c35387891cee036406480d703fe133c5ae894d12662514059858b083204f44a580b707ea06e206ccb5f140606b42278b7681af29ec6768b31190e1bac2678d7304de3362058c0d50b62033c00f806900ee034c00282270a6a1a9c2d080c91436035c01f838f07ae027c04b808d060a103c1e581d51266077c4a087e1186202c2046c5290d4e023206bc0050a6a286c06a85b1019e007c034807701a6089c29486a70b42032406b81ff01b239dc76385fd0f12003400b805d054a28d40e840d98b42007c03480d30192036400285351e8a06840c681d50832253206cc0d90865035e6798ced166233d427e840507b2059a046ce771d8e07442c1878880ef01a47a2801f000a089c29a86a71c52168406481dd1e5602245208fcb14ca034c2ab8789035a133c73b8b5d129a24cc4a289f108321bcc0d0894b0dda05f404f82091c1620a2034cf45003e0014113852f0a5214d43538e290192366456880d30b622dac0268a1b00d2022c041880f1b0a01dc3c484cf09fa257c49e8d49128a0b5c70a4069803e001429a80c9044e366406985b100d20c3c50d80d5019e2b4429785290d4e02341c7809f116e1a14058c55b09d902365688e290192023473b8ec70f8617f43c4800d002e017451a408d81ea02c2034cb6b009a2b443538e2914ca155c3c481ad099e39dc6d68b5d1a9213ec25c401f800a089c0648201003e02342cc8a4101ba034c0348599040229040698f2f0b6232b410284f70a5214d43538e290b42032406b8403021e31f466d8a2303aa) (ReplayFast.packedGroup 6 0x4e4084818d010203ac16e82d9115e023c45f413981d611bc4e681391152227c16d8187113a24ec4568d5106720dcc0ed8fe282732734237810901d602040cf82dd05b222bc460893b06420cfc11982e90272044c5cd80b9117a082c40442e981d60b7445f40eb810214d41748ef3031a176407580810f3622a444f8383115a17742f188a70bf614b42fc83111ac6165445243839c4a1c4c3ab8339070612fc324408f8a66023c65781391bfa26f42b881c7140a165c292c62d035912c61c0822885d303ac17486a30c3217ec45342e9810214d407588a9113e22b46a8818705d238920edc1db0e2d11866e38f7500e10ba619c871706ea076e3b086771dd612fc76b40eb810214d40cf80eb1de605fc0c680810a5a14cc779822903b61a1c10d85970702303c1c2862b0b9630e479c8a7c83b7184430584b081d7067c084817f1876020429685330d0627346608c3701d60c442fd88bf066230ac753845316f903ae0758b7d1d4e30ac198833f118903ae13f8f771855020644788d108c221ec04088a0815f15841ba867705d1020604081090d0611bc075819f15f602bc0ed8780815f1a0c4e680ae83b717ec46540af919e067c2468233045222e40648331030e3f646b1836118561c54464841f09921b9420a88c71872076c1f7804b015e30b2040cef30b16001417c860b0c2214040c687f10f4a0202232c5711b8e118c23285251ee903ae075888e8b332d140ea8c9881d711840758ef310f6163c0cf88a08b1f330461b458b9de6182c3088501064614e428d887b031a07243c288cf0ac2234c3138f831195094e1298201040a075463c81831921094e2ae825303061eca2bdc5fb110112c618880818b8a02020e4c18d0a0218443058fb70a720eac28e84b116b903ae07588d0822304e40e48cad039604447bd40eb8d062734075857b1142223c230887b08de2864084819f187630dc61c863b11a515ee2da84c9881a13fc2bd85390a32194218bc887110621fc43c8561030e161c7f140eb91a2132407582330d4e18642fd89a684a72bec59e8205168d03ae084846f0d06273467f823304521a9c29789350f12173c3d1825303e203ac18b45818d4e08ca264c0050a7a132423781090882118404e809f0b02222467f81d10e6a161640e8c2a8b03132404f8461000a103423784410c56042411485810b0622b43f487831d761f622c1cc371a5e08146a94581904a30ac0cf887a89931324468457d81ce095224fc889093e21ca264c38f139a11bc08484610992284411986a70c321e242fb825319fe228c2da830489930e3c0848005081a401418288a3000a1034191838f0d0633fc06a80cf01ce0c14129825513be32bc78586430b4e25ac717436d92b6259a1b5c36d066b0dac114c4c904510c3619a830c8acf39cc20a4555800a14f21b6c36d0aa3034c03c436f93a60dbc46944079822101c5ff45079a1209a45e5436d86da141c177454984fa3f7a29dc7f71885148e0198a570f8d0db6069850705da404c1db85b50a5614c42db85b114a2014452b82f904520db4731824309761a1442281f11f7e369a290c0bd1b4d141e29a901289f317ec5cc86a309b20eaa278cd8704d6344a276c4ff0a5a206a1e1cba117262f1c1e18bc889d314d411944c9800a08aa17fc2bd05fe05ea262c5e51365084622784391ab9054e10885ee8293054c0a4817a86db1b4478983f106da1002260c2f509fe201c32d857a87e300cc1f844b9829e05140bd44b5958a32b2181c4191321039e0738302863b138c1d542a5854a1edc22c831c8963141c2a5864b0af5128678684e51419127e16e888c88f315442aa84cf05e911b62a8884288d726ac20d89ac8847217c211841b10b9119e20c89ae88c31a0445040b381662212224c78912490d0e1a1833713451116254840888831a8c335443d86d225da219cf8311c110a673d876c884b0dec802440f8bfa0dda0fec1fd10e5103626e84d50a710f6e6c9845317b50f563028607108a0f1c1d743d1917e220416d88b283fb07f444643cf855e274415543cb8942127c49143c19c0e1aba19dc33b13810efe1c9841680cf1a1403343bb80223a0a1d6c575173219421d4c6a70fc1037606e88f683a320940e843a38a46306a06ec33101b90e46002883c844f174c11341af87ea350a011c1af004503d62e980f4871b11d41f784d507a6007426b843082e706d40b94383867217221bdc5490f150dde7d2838c86e3212420e89ee86db05440a3870e838f37f40e38f9686b709ec13e8bc286830d041f38a80868335141ec8d48866b112419a430d90aa2a42182c30d06090cd622789e6866710dc2288bbc865b2004791432b9ae2356c22d8bca86430b7446242cf859e3e940f1431d888224546c6430d861a0f941f48d3c861b352469b83eb1a8d0c262e68466860b354c69d83e71a8d0c0e075817a860314a435384ed0e790bee5f4845b1b550ba634d8370859728044cf411982320d0215cc32113950a9674789091d361eda14dc0ed0f4109461a783aa8483180c1d5423f8986133a0f0c97303c225c20e8c1d11f3e260a11bcca1188607545a6423585560d3412b422786020942110c531036d084e04a809b0049083e1ee8b5684170d743e683548413044409041fd85b6222a0f6c5c51b85078619d88f283bf1a1c33640fd81f6))) (q (ReplayFast.packedGroup 6 0xfdc1ff83b90366136c0e48cad1b8e12d40308415075e37f400f87e31fb907262d784bf03922c240e98b1a839307640eb8c08836724ec6e382a082b315fc1a8865b1f8e112415040b982b23862047c203040a303a010ce290496140400080210a7a3a5c29b851b07723d0c16e40218496000404085e500420dcc0e440218496008404080b9054e172c03983350bf20654125802100e6020405c82a70b9617e404782c90496020401080b9054e01cc19a860b0c22172c2fc846d0a5a14047358233035a04e427181b28593000419a824b0c1618440108073010202e415385cb0bf211b429685e50592140401f83b106423d0c39483cd0b063afc167848310d90b261258501004201cc19a808105920b6417a8b9505ae23fa16cc5010c16184426242c981020084039824b0a02050405c8335054e0b842e5860b0c22152c2fc424b804202e40408e29055d050629e840d088a18aa047c22905b208ca038c44f08a22f0a010ce2901720004040802100e20bd47238331028101c604480eb066a357c0c18997035a391c6e684e504320c5c1ac815b05b9008603882c90042140473282a08043008416480710496020411982a11732023a164ce6b010202e40388e970a020aac398853d04960084164808f91ce023c2b088e885930cd4040834d045208cc10e80d501ce0ee412b806105920b1c430878f060a0ddc04e88d880e300040bf808100e20e5c28085df09620a821cbc9cd054308a411980cf044901c61258001004205fc05c8335010201c42f2828f06ca0a844d2835886cb08ac0a781450466087404d809513e90a86259886d106621041008cd680e314741258001004205fc05c833501020aac23789cd03d20d94150824d00c2017403888ca86cb08ac0a781450466087407387c304250a8629989cd08de020405c82ab0a3a0a841b28f970ed90d962ad83c7079206ce1dc8fdd03650a867e3824d879e1dea0f4c409127608cc2fb8f7503d2204a125c0010a06092c74b83208497140c000802102fe020412582dd1e86056c1fd82a1096d092e01f8503000200840bf80b9066a020428e853907620f341cb824b0c1617947a182cf0e52120c75f886d177e10ec6a6424b8a3a00fc28182ab08de2734150855b0bf2091c125824d1eea0d9425c8358872f140c28e8539076200fc79383f301161f04115814f043a27d2150c9cd08de0d442228f270ab50a2e2fc81958aa6155c0d640418f7a3cda010c0b9066a02042058511092a130427f846905160a8423789cd0992065427684e50a9a01041cb8020892b0a8418d86650b3501062968511032a13fc0208e9c8817000405c840b010111a60cc89e48817102c16e865f1f09102e19a84ff0a3a14e43d884c10a121ebc1cb89cd0772371c49d83ce879b3c2c230439786a23afc2bf4393811a0754541437f80760dfa1c5c33501c102e67948001066a0dd4039803b01c2055c0a1814b045208cc05c809513ea0b72070cf9b0d9a038406f88131e090de61bc8c38870720c4342840886eb0cd40804373919e1584469433f80c212d424485a280430084114816f044901066fe804086631404405853686430e5416e4317855624ec11a823301aa039a17bc56111bd04060aa803b142e040406780d5095d0ba60218eb285c313fc000833511fe38647328e970a32193c16ed007097e166461b4111842e044216dcf7508d10b5e325865504822382167ca2f085e004400e8019059e1dea0b0cc3916ba34c40ff8cd90aa613ba047cd57089e34f2020c233045204e405c83b9044a01841d74001910a220c43d8081000215ec2044001811e15fc4ad8041010209640b080c910fa221c20f8eeb16d61dac000871b0d760dcc38082e082c3256c42384ab10fa128c443408f84661e5444382d70ac20ee4047839710fe102c20d858702c2287c04f84a510cd010643d80cb0082220c43e8563083e16943b5871b1c4a21e2020c533108e01043ca82d68083020442383d704b2220c047887f083634dc2288d3712a630cc0208bba85af0ec41c588810bf603de04b8f8e81670834114408f92d22202040c08f1132023c059808f115622140cf80f7000a212c0408109186612fc20e8421186e237446c83fb05ee0ee20c6c27d1a5903de0478899011e22ac07b808f11cd03de07b808f016503de084818d033e023c16b8b7d046603dc437809f11b2107c61942d7833e08cc081809f11b2076c2b18c388417033c1e641db85ea40120c6c08f1109061e04480eb84363f2a047c18d010203ac0c3887503b621e416b887706d2023a0edc53508de273443c82d7066221dc49d831717362202047c08f1101061e0c380810a6a03ac0ed888111061e5443c8d6310fe12546f641db830e17640c680810a6a03ac44188790706221a0c3c683139a0634040852d0a6a14cc075879510ea220c43c86a10662061c0ed88870af60c420edce250e2e1d8438987570ac23bac1ba84bf1e05063643980eb82120204296853301d6076c305818d05b622220c6c18d0bba03a410542db83b61764075849f02120634040852d0a6a14cc3cb8897111a226c3618d63112a22442718c9b03590b6605c8da6841712c418841db939a03ac0408535112e127c4468d63112237b4449413987260612075c0810a6a03ac0408109031a04e40ed889f05b6227404788a683b7) (q (ReplayFast.packedGroup 6 0x18846e38020854f1f3c79b42918a761524634827f170507f60fe856a8357155c18581ab0f310a3e1f383dd1ab1094e20e891e849b08045d2424b8f1e3c12124c0e30f2103de4f5841d10c901de18580f6804f009c03b42419ab6359c1f08d6e846b055c052422b9e560c5472341fd9bf60e220b7c62906a5024e4c4841d10b1023e2ac8093101e0902041c379011e020a031c16d02de018a0f8c2571e6e2aba0f4c8ed036e134418441d78b9a10aa0b0cf0b05b5050678d81a482730d0469e8c971a6d04ae49789310abe24b207bc5570c69020628d897e800304ac7548081025616d427f800101d2050444c80f701020cd409585b5000213fc074814103ae22640b08391054213b4272854d02720b641dc8ea11b8e13e42bf8ebf01c20f3a0ebc12b039f16d411941c7902608ca0bec41701863b1a095c001111e04ac00080e903ae03de44985350762140c2fd8233007e03dc394407180e22edc2298d3e825738a4000888f02fa04ac0008893195e07f2095c1cf000203a419a8081077205f4095887282fb0ee40e68dc7195a00f40eb85330a5a073c00080e9066a224c6fe84650226071c7ee84e30ab608cc23f881282572d74803817d07ce09647aa8893074a0e744c5812b08a22df20ebc0011131073e0008195837222620b0c2d9139a13fc0cc81410a9e13b2088c155015104062818e9681af211416840218b3a0082037c94b08422142010c0c50449000671480210002238201ec2170451000600085b7007a0cd42d885c50b6a1404010800505f2234406b852b08fa06dc3c0860700de04446e3855b1b660ee2037c001066a001417c802111a216c42db803d0a02035c23e87810c0e171429581b7110a16d40408b5d045222d403787b30726156c1518db3020101be3038089043201bc1dc810107461a22037c2f91e8600fc33680a300de12e2080c3b902fa1174199405d8802022c3f7403d8042234400085b10b6e0cd401e8021010214c429588e100ba173c2d885b7066a001417c88b5137a15c4303831d086100f619a80210002001417c80810b6e16c446888e10a6214ac01e8241036e174c02ec2ab02020aa201ec02111c2234400085b50b6216dc19a80050102139402e83ab08da18943178e6908660ec401e8161055e056c182840106e226d20b0ce8509c10176000802111a214c447085b50b620014040868500ba0ee422e84e0825700ec07080fb0132009202ec4e505f203e401f8db30e52156c044807b0d1e14fc7428fdd05550086000800505f2020401085e70bbe182c18085350a521a9c00282f9066a1e0423684e30452105446587f91d4a3e0a01ec4b3080202a2010c0010d4e18642fd89cd08de1e241e88001004200f428886a70c32374c79485f70bf6004421440218002001417c80810042179c2ef834f0bca176419a86a70a6a14a43058301035a234c236854b032a186c27187b310f63cfc02e8161072615942d388c71f0610442008703091a2684102836e80bb0004040800505f20c0419a80210bce14d479f887b0a52177c1a781ad09c6186c2f285d906360a3c02e8dfd1a6a36fc1b7405d8c1614a4353800505f20cd41d5854b09c601745ae8253084e163a02ec1cf1eea072c10e84b911c9008600086a7000a0be4040868308de273430c852906021e242fb812b055e0aa40718257004200ec02e4021839600840f88ede8257000429a86a70c3217ec2fb89cd08de1e24040800505f20c0429786830202020400081d7055604ac1a582570022376c087412b855604ac01f810e83af00141a88101046a07260088f5682570d6412483590042017611481f10a41008600288e51249007e006900a80030084040801f00ba140474b85370a32000414881d68003020400080210256007c02e81e90a023a5c17a8b5d0392391c24b88b483d3140429b85191d2e0a3c0ebc2cd1169072604681d7004d017602e801f004206ce45a8caf11c101760408021003e3a5c282823d066a017415782a90076038c45a82330452071416380d5101901760408e971cd60bd438e850506ea0aac02e814f028a08ac45a821d0e7d017629e88e7116a23845cd88dd137621ba00fc12b00020cd40408e29003e01cc1c1805d0a02182c2ef81b316ba08a41c081ad054202240ca87090bf207ec28d88d306163b4c7c182f68367020402e85df0c22182c280812b003e0e0c0398e29066a14740db853908da0654114821f043a06b427181b31d7e08cc06a809b053612d47ed41b380420004259886d0ce22d440ec8c4480bb020400f8e2900420004157805d0366055c0e441b386fe0aba02ec01f045214740408e2905520abc01d8021066a08cc06a805d08c20f4202ec1c5058e1e3c207401f8042000419a808102fe007c2ef805d0a0208a41c081ad03060a8202ec5e50a0214741b285391cd614941ac401f82fe0cd423789cd06ea007c7148335054208a44cb82191c8e0724272815b062e0d6200fce2905562734237851d03d20d94126805d11ca007c4094159951a0f6a095c021000213fc714812b03b63a5c1ff81c8825738a427f833501020b6423789cd02b201cc15782a9028213b401d80e30a5a13942a7854d036604ac1ff83b9067e0722095c57f025624ec12b41b387fa0fe4220857e82b3020419a82d9139a11bc71484ff08d21324296850902b2) (ReplayFast.packedGroup 6 0x2fb47a68be1049e2f941ec840507121c7c3568de3148615bc5ce8fc5174d093e52c8bdd17da0a14045824e850b0dac80a8bf714b22f747a68be1050a295c5ce4285978600c427e83890e3e1b840ce81d31fd6254c1f6820104b209c412e82b1174e284c022424f87ae0f9c2398bf6844700cc7f741df9dca077c188420b846608a42c9822483d31a5c34f834683cb1a4c33f868d0b5a281a049c0930842106442d41cb8822088c20941078452041c0f782430d1a1a1c7d541b1860224a20b9c6850cfa05cc0e541af8cfa0afc1274109855200ec0ab8fe8820f007400781ef0f8d03d61428108812315b440982bb1cee03d410f84cf05d901b627d802b04ee07640d34045808a01b406481071a2e02440d88d1a812338a461481af167600ac0488c8f03aa01b4064804b1a42041c68b806b0d6a1ab4281820a80db01b40f28d1a820f38a46148091191e34840d78b3b09fa012c0ea80451ae6392412c83d707ca041c692406d80da345c28181af167634847148c290056024464781e91a0a297435a86ad0417290c6d98d1c83d3140c0228363150e03fc6938d250122323c7148c29035e2cec0ea8045142a343c33782050c8224c207fc3fd0b6a1092036c1af167634840488c8f1c5230a40ea8045150e01b44a98ec51fd6096438f86ad01fe1abc5218d0f0806347410289931a4d07960488c8f035e2cec7148c2903aa011454381e51a2e01b44a98feb04b203fc6878205039e349a0f2c0450363140c1d8900c835f0d0c0488c8f1c5230a40d781d3036106be02280d300da38a46148ec50e3e1b8435680351a4202446478feb00ae346c52187631a3a0834520822d199a08042da8d2680af034c1da805680db34841f283d91a4a06bc68e40459766011459d8a5908a2345a022c091191e38a461481d5009601141eb806d03ca345a036c04500da0fec692406d889a2eca022cbb300da34740228d170a061ca40078011089a10ec69284a11a4501160488c8f009638a461481d5176634842e3845703ca34941f38475008a349a036c091191e012c7148c2903aa34840368d1707b2079627e84ea80db0244647804b1c5230a40ea8bb31a42079468d8a4300da1cba03cc3b500f1071e17582ee83630dac68240918122295c59d409181222a1c0cb8229043e147410583251a4e38a46148217199a080444c40918452085c6668e2918522a1c0cb821f0a3a082c1928d27040206e454381970452087c28e820b064a349c10b8ccd1c5230a4100820d012211e42068d1d03221ba40d886b308e2345c1d88d211a36101418140918452082c2b68a87032e087c28e83251a4e071c26786170c1e38a4614802b042e33342a28201041a07a428185331a2e024468e81910dce11c2048c09109020f5c1fa89870efa124c69241c7950e071a0f4c20b150e08a410f8617032e14741928d27042e33347148c29040215b40f48892864b16d427f83250979082e52b800081ff055410580fe869b13d41f381fc8687296468b434180663d8c6fc80d10f190cfe6f58a70867b1f0c3bd427f843a09fa16bcf8305ad050627b8140867718a47b3420980e60822199c4fb04ee1d140d3433183fe25ba197ce7b04290c9e26b84d315250bae00282f90c1e08fc1d48354853711dc14d425f800a01e2086c25f0ae20bac086810483f307e41d5432586f6206a13acf0f04e90c861bd862a863f13fc51041a389f6068a189c3eb0ce9077e33f81de859f01e4000429d8f7a0a9a034c5b51d8639e40078a31050a142c510892102da18a42b4829d07fe085c167844100d20bb20e5c2c3039504ae1b6812a84f30b043ee81d081c3027c07041f98aae07e2092c3fd07f619ba08ac03f010e204a02fc05f0229037606e82790626049203bc5cf00ee0eaa18eca711e3e0eba0f0c52d0b3e133a0b8c65d0d51024604881e102e10aae2b382aa862f33ec1008c6883c312041e941d1843e245a093c1d1024e078218ac20d00290c4e4bc832711f109e613c8124861711ac20f846686070f742b742639316107c181426184c630941308c428613387c15f8ed2860b16dc2364301863e0ce44a142f78402336a107c20f16bd05460548151102d049e1a18126849f093c3f940c7810a031a170c72507710b761cf83be85b71f4c3a842238aa6088a0cdc19b102909fe0cb89f4823f065c08f40db8312036a0e0c68d038102fe1d080be84f30cf406e8325122109d607583aa84e706ac1d540ed9fba10ac2188a71043a03b2092c0dd133e04944b8422384463b9a138c27f04ea09c413c8b7e84e309cc1388b8a84ff16141ad8c3b04fe2df20c6c18d17de09cc13b8c42831b2fbc0c68c3284eb09d4137827717a1030e20a8cad01850396072868e85b305fc3e840bf817e105a13dc4f1189d093e1b3824e83471d140d140678486019c189426d8c9619544fd42638a0e09ec1318bae84cb09945e58d7104da342216bc42b0ed90846108895684cf040c4e240c388261044061876e84cb09945d7827f1a410996132826717d90b2e3bc810503c6038c16942b987c60ae419d82f1065e0f8a130c2651705046616582610e760462165c73b0596098205fc0bf0b850b4633f87a8859f19f427342cd989e32ac0ea8b58859313ec3a281a8842b295410a42b98572276210ac2151b2210dc6d742c798ae2d840ea8cb28557)))) (q (q (ReplayFast.packedGroup 6 0x1de19a8617050e133c1248629066a0a1c07181af027e09241848076839717842f481b683870cd41a0417d889e114406540bf817e367c1ef8da8818738a415640798c4229040e5404f8b2218840be404d809e2f142818f3f009e2f145e581c3009e2f1403c804d179609b45e78bc907ba030c1d88bc7080a235203cc04f178a140c6d9404d809e2f1401f804d00f2071e1f98fee80f3013c5e28bcb007e09b45e7804d17920f7403c83b107863d2c0e1c3fb097e2f3203cc04f1d9a2f12027c1c315d6295c0e18aeb006e2e4c03c8bc70a2a013c5bf81c70e3e1ab41cd41c7806209b40e38bce80f3070c575804d00f1071e72f8bca83870d0c0e1804d0465070e0ce802d00ca09b45e784f500e616842d885b7179600041f38e5f0e461d740e38ba102e6070c4a9825903c22a74307896283c308ac1d482ee838f08044ff4173866a096c10b801702e607e2080c33503d902de281851b076214e2026c26d179e01341eb8bcb07ce3cd45e2404d979603240698aeb1c522dfc0268bc5016e2e4c28e80d3000a000471a89c4809b071c0698aeb1c522dfc01580c907622f1c02681011726070c28a806b0d6a1ab414a8a430641040619a81c71c520ec45bf80d3000a09b45e781010a3a00041e681e1112608045d04321880616345e441c781a60c8400285030a1e140c00285111f6e14e40e1851b038d0c865e2833504da2f3c27a80d315d61d5439386df000a03247148b7f016e2e4c28784d50a021c740658ba100da08045da8f550122054a136c5b52026142400083350b6a0c8413689c4868738a45bf405b8b22016c69c426387de098a198c0d31d29080e1018ffc864f0014441431f85620bb218bc2ab04510c4e103876c82a3114c2268d76810f021c4098150861f01a41504305868a3b4c73943019bbe1bec2de822e85ef16dc30b87308407080c10282f68407304c1018c3c849b0c3c63340ff97d609345c1402981fe2e0c0148b0485970fec7ac4263871a1ca400780110941024e131800501250a56026839884a30224706413f827e17ca05fc3e70625006e00d80be835f1a340d7405980b22632034c00500d100e600282f9036a00e43528250849700ec05181fd82960cd43dc408f8332023a0fbc53509d903b61b480ec8027004c16541ab89ea07f2090c189024102fe00680be81af0cd4125405b8a36016a05cc3e707ca0f646d1406981a613fc76c82950002288406b8391060a153c18080b905c6133c3518629035607dc5188069013e003c00e883681730a545108305060214f409280b8860b08a4180854f01ae3b640cc821b000213fc5108651075a12a417640d781ae0b9400040d78602066418f85790aea0ecc1148ed90a9e066410d821701ae0b4c17786a3127618a4518801d0f210c062a79004852b153c0cc8a251db2192c32a8785070a12f213cc5b5049f404c0004223866a10920d3c52d1009045618b8dac81ff00ac0178aee81f31a844eb40cb9c522e2c0658bf701fe2f7407c822315ea04540d38feb06022e7411980c9016d069e07f8bdd0196093c5fb411583aa07645ce81151785032e75482231716000457a80f901fe2f7427e8a2b022a2e74212804b03aa0f5c0658e4881ff28ac14a80ff17ee0a5413c822315ea3b341d88be1009a03e42888b8b0ff6069c0658868852b088c0004279844600041118af50a222e2c0ea81151739071e06487ca834f08040d38ba681f32fb413c822315ea03e45ee802d0b6a2fdc72f87270dbe0f9c27a8295034a0c040e340f981f214445c540f9800a0c145d3803f1e960fec2da808917ee0f5c14a83f317ca150c1118af50b4219cc1028bd11e1e382c0518ec117ea2fb40758a2b0b6e1e0407c8be10396101430f40f98f0a0ec407c805b0c1e191a182cbed052a16d45fb854504462bd400285a10a222e2c10086730842213a14ac22315ea0a545e181d904f10a561118af5022a2e740ea82799c522e2a08ac22315ea065c28e8229042e087c13c8ba70b4216dc2da8bed17ee15147148b8b00560c0408a834d060a2f740b4850309760b0c176427984f20bc41118af51456085c10f8ba7068601141798bd1064a2fdc14a8b8b005604545f643258a3a065c1924279945609e45fb84ff0452087c198830484f308a42ae822315ea28ac1068217043e08741828ba70a8a38a45c5802b0ff608040f38ddf0daa06a412c8331064e054c11980d505de0b9430b8278866314740cb85370a7218b42674305842e2e9c10e821f0ada14741068a2b068638a45c5830517a20ab439c8330860b088c57a8e29171600ac00a8a2b09720c941a98bf70ff609642a282010352396c0f34115840215142b68a2b05e208a410f821d068601141798bd1060a12e41eb83e907ce02a45fa811517b90d0e15d86c506fa00643cc86170b6e3a5a182c4f714562f4425c835306b2096431b8ebd03510c0e1828478834f00ac515820517a2022401e8f0f045203ac5ce84cf041a07543b186e10daa069c12c82ee83c31f1438e82170186155c0f082f4838f2bd45158b9d000207547f589530b62081412c81c717a10c06100803d174d0a162678000849f0f9c5f64223844600dc5c5422394b22f745f680d3049e0f5c1ec822317c9093e0698079049e100c52c8bdd09fa00c45f086211d920e241e08b9c849f29645ee84fd0062) (q (ReplayFast.packedGroup 6 0x80c0ea89528433087465640e5803a03920fece8d0efd02fe2c987c6817302e405f41f98cf607f20b2c16503f1073e0698e008387134c0e7400f801e070a098c03f0261082629a85508037006400d41a78a66069a0fec687053507e60ba8208839f137c16e41c98176034c1ce85ab1e4e0ee20e3c069039d070e00e80890f8d0706126847b040a3bba0dbc4fb09ee36b2058c0d30151009601980b1170e07f401241b18ae20b820d5c5530aae0a120cdc52b044105b62d881b681a31a8c38c825a802f00140e1801704d63a2a00bc08b000a2aac36581ab0619003600b800d01a2034c7b1828a82630fec128402580e63a2404481430296066c0128839043209b202ac0551c2504be0108fcc825315dc127411d823a00142b6816502da0d9c000411d8ada093a077c005016d03b6069836681c302540f1837a80f72084475406380f6018c7668503072a3ccc04b8db3076e0ec401f80e101da0014000823d0a6e3a5c15b8283026101ee03185031e66027c04b83951b66001476683b7076200fc29680010c1e185c07080d5019e08a41068015038e0de4076811d06b20a0c13a8343025e0c62031c0630a12140c7998db3017a0be476683b1007e3c2c03d8fcf0112070423186cd054e030a03dc0990f921a3c272853f1fba3a140614063817a140c79983951b663b341db83b1007e018c04c84e900020be411482b701da126c12540639c5202f42818f33024a14241ca8db305f23b341db83b1007e03bc031886d00f633f444940ef94c203ba031c1b1090a04a428e8062838f1f247c7860f05e906c62448483003e03be21780c281db030c08e80ef1fba17542178eb71e16095a05ec2f91d9a0edc01f850305963d8c05e807b1f6a08cc29585b700022044141831906b102f607682f91d9a0edc01f8229017a0dec11985350a5600047af82b701e3022410540ed835600fc7b182cb05f23b341db8503003a0724555814f045208cc00e85350a56000413f82ed0fc60a0c15b890f01da03c20d5c03f038d032e0d8893f125101e66b780658c7635b2022cbbb008a2edc02bca590001011600080450b42404a022c26304aa2e7c03283e71c522df4018804515d20d347f5854103aa1c745c8404584aa2e7c7148b7d00620f9c03280890066034c789805700f206ac0658f550a82150c3918259008a2ee43ae892b1416131c2a884870c6e07e42f6406584aa2e7c0448279178238a45be8205176a0194574803301a603447b1836884ab38a45be82550402098e5e0901500ca2ba212ace2916fa00c413c8bc107ce15140d5415d81a638b42da8ec91bea1ec410f85810f110196032800082173d243b140cb89ea0e240ae810b01960f5c6e7415d821610e45de815d177e098c5dc83dd177505761f48bba82172edc1f38bba808b09c4022825905fa391c0448a1309ca057412a8ecf06fe0044085836d0de906b630681ad0bba178c1c0411f8a4e018408f41c59b5218f46d541b385aa07141a781b2838b0d3c45a8229038a294419a434f85aa0c3e0028535059d0b4e5cc830e828f051c04d809503c60db214ac42f195e38720ebc42d132a075c00c810b0ede0b4a058c0891e25023604680b084a7185417741f584a621320aec21903e9040600c834481d7178c075864b0cc201cc080857309520d92080c0eb0c961794351810101d617742f1815d045a027c5f840eb8bba178c14a80ea8677001417c834e81d703ac351864d0bca040214ac22902bb083400a838081d71a8c0ae833b095a39d431480891c0a03ac1b7800083bf034c000415d8c2a05740a581430002034c14a415d82ba295c135415d8c2a00040ef80d3073212b40ae820a8733034c70280850415077e30a80730bc6391c04484dd03be00042568e04835b195c326825a820306b4080439783a20bb219cc3390fc90e4e1bd8358836f140418881b683fb014c02881fc872300fc1fd81571f810ace3238c6a84bb0acc12e8d88824302ec090433585aa00020a8cdb9043e0a12026c151009909ae30a800082df19bc0b78666823b047434880ca808b257413580cb04d20112135c26b0d81021e19a8086834f0cd40d34325866a0c92181c3350605077e19a81de85370cd414d4091866a024213fc33504fd0bae19a82ea81c30cd4070433d866a0cf213ac33504e9082619a820885ff0cd417f41d1866a07420ebc33503ad0e3619a8826811f0cd40474383866a26121bfc3350af9020619a808081cf0cd40734149866a0522090c33502410df619a847886f70cd425c4379866a200a0fbc33503ed08fe19a823e86ef0cd43284373866a24720b5c33502d50dc619a886086df0cd430942db866a0b6a08fc335023d0db619a881281e70cd40794369866a1e9a1b3c3350e1d0d9619a84cc86c70cd43d0435b866a1e721a3c3350a190d1619a879886870cd43c94341866a1e3a190c3350b990c4619a85c486130cd41bd42bd866a1e02156c3350dfd053619a814c852b0cd43a3428b866a1a52142c335099d09ce19a8310835b0cd40d6426d866a12ba12dc335075505ee19a817a82ef046c0bb4249866a050c07e814b01e507e619a8199051507b673d83351f6217320f0c335050906be14b82ef066a0a5c01e860f0c2e09d4007813f80260b9203bc33501c60a1c0d7872d0c2e061c0b98273099e092403b82bd12f9) (ReplayFast.packedGroup 6 0x35e44bd8cab059a00bc004820d1a6e04b43b182050dc2356c36a81af0ffa2f5201ace29189e2d6401580071b0a00e46c3800319d200d42d085b10b6e01540368cab0002012c114820d00ea356c0d78bd50ffa1b54370831f037d01d627d82050c7a04b4265814080db000c01e8ce880ab2d640018ce91c52313c0ec82cd02e634da01ac00319d238a429b84d50e3a0b34442402f80062994674400999562d647148c4f00da1b54370800319d2042c6bc40078006071c6744003800636140038d5b0b6a00bc25e80031b0a16d4034803903ba00240ae80d3045a273411280c114a100be28c851706ee01d2004c00302aa3612003c0070c6e38a462780391b0e000c6c280691a6e09bc0ff831b03ba16d427f800911563a5c1548cab03a6068c2dd810c8013001c01c831b0006361400482d10b6a07742208329054100262da86371b0e01a469b8e29189e04a432c901303b62d6401581d9066616e42dd8d8105660682003c039000636142da857f07fe28246c140039c52313c0178055000e2d640048d5b01a600d469b826f03e2151410084f70c7a01fc6ef81eb000601f40d486db0db21c343ae8349201204cc1eb80a480ff18f438587590692402409983d7016100d60038b5900aa004c01a400986ea0152003c055005e15147148c4f040213dc01581791a6e07640d286d50dba377c35e81eb000e01f40048d5b14c62aaa004ce29189e0804017802b09ee05e469b81d9034a1b546ef80b30a8a079c2c486db0e1a1bec3708055154e09bc0f480091a26038c69b8e29189e09bc01584f703b2069436d870d0072361c084863d069204cc6da400984de07ac03f8009000e079c117823904ba0ad42e086f8821334dc7148c4f04de0c6c01584f703b2069436d870d1b0e18f41a48133021105e67148c4f005601542a2820109ee04446ad817904b20a1c14f81a91a26361c18086d482f307c402a81111ab6004c01d8e29189e00ac2a2874b04fa1b540f087351a25044614b80f4816738a4627802b00aa151410080b303b234dc01c8d871c52313c088817904b203d2088c6370c7a28cc6ad40b39c52313c0158055005e151410084f7034a050433986d507ae377c0f5807d064e044411a8d5b0c82360a02acbd5005e15147148c4f040200e46c3874d0daa377c05981e6805f38a4627820105e200bc01c81e51a6e01540fb8d811e6e07ec0ec81fd83a62d6452b8caa83f70ac47148c4f1b0e2f543a686db0e0234dc13b82de83ef361c2238bd480ab00ec0f28d371c52313c0fb81d903a62d6402a8caa821300ec6c38e29021229846c1843f1b0107de7148c4f040200e46c381e51a6e09dc3d686d90eba00bc2a281f7051a356c72e849d0212360a0fbce29189e080401c8d8703ca34dc13b892683cb00bc53680391b0e00bc1788e29189e08045ea874d03ee079479b84471b01079636a86fb1c5207941b582cc83ef2f5401c8d87005e0bc42238d811bd63cdc1718884805f00e47148c4f1a2607dc5ea802f040209a41798d5b05e2361c2de84591b06056c1ac8637059107de17983751ab507c601c8d8683cb0ac415d87bb1a2505f60be823b170107860ff8300834f0bf40204035806a007c70941a182fa361c2298bd4833705f41af417b835607ea053c5591b4d020e1dc853c80a300fc053403982f6002c00285b50b6e16c417c83110342066c01c8001034e00cc2ac805080a7003404140518776148c1144033800a1b442008a5100a6014401941a78016000400283f08343001400582ce82f7002c127403980ae002e00586150a020a2412982ed0bc223847858a710c0e1eac01c417989ee05e2005c49900e61854005415187aa0ee2005c501001624340a8853682db3d544a98205046d04ee71b813b041d05960f880c2825f146c0028229025e082a0abc4c303c1055600080698b6a01a411940f58026040a06ec0dd0c52049a034c0f5000a01a419282a081eb03d4438406f80de001463741518b6e05b201cc50100723a5a019c38d1e250036019800d1c25052e13082028287004c7444113864e08ca086c29d1b0103ee00282f90c1e0ea207ac1df01ea03ec33082990ecd03ee0ef80050612289428480f503be00143328223013e28ec18640f581f601cc0ef8005061203d40d38df505a503ee0ef810d0c2a03ea086c1df000a0c2431581df01f60014184807304461fb40fb40fb85de077a07ac1e5000a01d406984ff1baa078470c40f1843e03c401e81a106a608cc18385b705d6074417340f18576089c0a88e7681db09041478d6b07b2358206fcebb045102d613280f50521021607584c31c1501e61a981fd06b9017e03c8d70802703c404281550286052c01d860f022604340a5814301da03c404281570076004c0ba80df06b60b8c031805f07720c8c197401381e2183c01d810d0296050c042815702f60594009814b028605ec0aa8073007603ec24d80b50461059626f852d18d60ba410a4113846601cc0b28346821b052c078803b053e03ac2f8860d06b6004e1728059002503c6177815500e6050c01d80fb01e2027c04a8213056e0b6a078c233010b00ec11e810d047a044c002815500e6050c0a5803b05da17ec19e808504923e3a042c08501e1044e0aa807302963c2c0898341049108f647085351195088603183b884070704493408d811a))) (q (q (ReplayFast.packedGroup 6 0x15b409d87750a8d006603081df001200c400183e107ae002c0348005015600ec00c406183be0024018800307c20fac1eb800b00d200140098095007a0066030807f003100f60ef800b05f500c600181df00d2002c6d68031002631ca018c009093a01940c085a50ed21d4c34e400983be01a400581b7000600c41c487270dbe002403a80f50222096401e81a880eb077c00581a080bf077c06782e500be01c201ec19d03be01a40e0803d033a077c03480d302da257a038c1df01aa033c005806904520b941ae82ef0bfa011e351807902dd008e0ef80d5019e002c12c80b5037a0b9417f805f06a500260ef80d5019e01a400581b7019200244a98e491ed2096402380f5016a06f401182e505760bfc15f80db06a5015e07e8fc28087001c004c0d30106015c0348b6b01061444582838700ea2bbc0048043169a08144988071159e0a7c075810280eb08a4106801500d22dac0028089169a01d45b68ae1053206b40b3812a80eb02245a68069010614444398075026211645b4408981061444582806916d60814439408381a6000c01c844f16d9019600288970226001c1c38e2903be01a403281c10636044401c830d091a3a8c4604075944e2daa032c089000a225c0c380d303be01a416a8e290226001c0bf80750072183c30b82851abe05ec13a895f0c5a08dc1028c6908aa019203ec07d024d01d600288e680bf026c07040538796014601c866e806f00dc79d8c44806f112c01c8c488067004c4d8402f805e082444c402f84be00bc29582090b6a0edc29883b5006e06cc11487b50b6e16c4029808f027200cc46c402f84122382012cf8b0019006600c8ae2801b00340ca8e290b6a001401c8025038200bc04480b500be0e1c0288063000e0fec092802b805624e202fc00d032a00147148025005e00e42da80031926017c01c820506550096012800d0b6200e40028003017a01d2012c195001a00942da81111c5203fc01c845b0229017e634805588b62e0a012c00d007204440c185b1050a01540d0400d832a38a42da8039001a07040c68001004a082415788aa801b0034000402b8056017a038c045008624c2030c00317c6116c6d0405980260e2a00ec0f706721ffa00cc45b08862f9a008c36b00e21dcc008801d1cee1dec10f801900b219f4342860f072d016628e876d02c2029417b8e7a803b007418682c31e160b8c18982bd0105007628e80590eda0c3400e80b300c20b0c78580a5043e176c0eb801908ea104c0f6406181661db473b877b043e00640528a9d070500762db85b1014a0b0c30782e6802305f403481590eda0c340308527195a39146e387371ebe066c0e68059016200142db82bd08ee0d8c008801d138a0814444401d829203c2008c01d00220c34002818f0292028a058cdc7061a02c430b80b302e2063a059c61705dd02c62938059039a3d7c03087371b8e39140cb876d061a096c23b81f90162063c1b88149096502c60cd82ef114206843b6830d040e13641ce862d0162062421140b182320d5c4e240a58eda0c34190825b08ee0b5a038c1b502fa0754052807106d616a416340a582fa01c40ea836b0bad01961b0806480ff0df4786407d86360374417407986a6194c03c82ff03a23eaa03cc1ef04e9019600289d4808b000c0048509072219ba021c0430006001c0048509008a019402b8077853e03d2032c02b00ca35c2022c6371ade00ac03b8293008a3c9476980ca808b01146d440779b52147c022c4351b49010e1c88002804b034c012402f80d2050c0e0402b8c7e0712004c003000e002402b8043052e065c51d8105029a086407288808013000c00482a300c5002602b80090c1e3772004c043027d001e003800300ae002c03180f500ad001e0018511000629641148003005200ac8038007042e055401c8009065a00bc0228cd303b22caa022c4f30a06083410081a90daa377c0c8804503b236cc5b2404588a60112017cb8308a6001a015c02b005e2e0a03ac2eb05dd00be01c845318d100ae0018229005e00ac01c807503aa114c5b6407588a632fa036c03900ab018c177402f823a147410e821f042e140c034820d002a00bc74b850f016e183c1398285079a18b444983930381010615d8101037500be08e821d043e085c034802f037200e40248039006b001408e821d00c60dec078402f800a00e40e0806306f60b2c03c40078072001a015caef170607545cb400983e63522003cc6916da07646a54003800633a40cc8007005e002427f8a210ad23c5474c821b0c520342004c00319d200247148c4f1b0a00ac1028d5b006a077c5c3403580720682015cd850012000c6748007005e357c01c8d87005616f42dd8d131b0200d431e81a71ab500d67ee8041052a18cc17e8831113500ae01c8d871c52313c0048d3704ee00d416481a3005607f201ac00319d202247148c4f0072361c27d863d0c76356c6c1803d02b632ac7708b590eea06840648b86805f001c1878009800e000c6748199035600240b48e468013001c0348d85000633a40d580091c52313c38e8cab06d62d64166804b046603247ff40098072361c0018ce91c52313c140827b00ee2f52003c007110a00241b58d368013000c6748e29189e074c01e8caa800f001c6c28e29189e00e46c384fb000633a45ac802b006a1374289851b0a3a) (ReplayFast.packedGroup 6 0x417682ef001a028404c8013001600cc06180310b6e08a415f8245004602fa006c0010016000c002801b001a38a416a800f00260044025400f802e0004007800b0006001429a852b0a62006c0b18fc705da3e6c17080c30ae2181c0124017800204f40014005800614d4036800080070014001851d003a005c2d3401d845200040028003001a002c71482d5009e013408880350021001600182290b2600042b68005003a000428e85b70576010402182ec803b000400580c300390016009800500a500760008e2900160b5407a8153126e3b34008400380060034010801d0099008600180210002001c2d8835501f60bba010c0011c52002c0018063052e00aa00ec2290c42105428d80168007000401080430002000c17288cb067e15c2001c0210002183c15e85b10d4e002c714800700c6000c01485d106e6004c15c821080070004005806300420b8c2d8860f0d4e00342728303003a3e2c00180450026059200ec0010c1e0c0c0d5800b00c60b8c12c800d1c52001c2da83d7025e0c5c01e801d080e0234013402180020bbc176800b0092041c12180c30076017401c80208093000400582ef00c60bb400380491eca002c15f8287057a20fc087857108ee0c32024c2ed14e227b2001c0010016001c2da82b902c60d1446380c3000603b2022c01b00b500ce7148048804304d4033401b806614d4028800b05de38a41768b9b00aa006c186815b0245006e028800b00aa14d4176801b00660c3425980df096d006e298852b0b22006c3528021008a096c1148737082a031405340558a6a01b4028c5910036294400040338b22006c1988059000100967ee802d057900560ba821d129d003e004822900660bbc14182ed15c2014424780150b6e018c0078175043a0314012831d077100ce2c9853505d603ec01282e30555003e00482290b260dec16082c500aa003c13a4003800600ca02ec00302850076001801c806f00dc0a840578006031a02ac0030415014e00180d680a3000c3a8404d80061f9a025c00310a5011e00188e4808b00dc21e4043806e05a201fc037097500f600187fe806300dc066402d806e138a014c0370779008601b80ac803300dc0f14015800602a2004c003046500160c5800380420f5c00c818903be000c0028009013602540678555106a3e2c64d868b023e0a840c28031035636ec040400980420f5c00c81df05aa000c00280131c520024016815e801300841eb801500e6002200ac02107ae00640ef8003000a38a404d8013012a05ac114820d002a078c00482e50052057a01cc2b7006f0c54114403180320e9c09040218032027c010801903be0b540018005071e004c7148c6f00160042010c021013e0062010c1df003238a40098021000600140af82d5005b002c79a801080431914004c019031202540ef8013013602ec1148c9b082a188400d811f0426002401080e705ca0aac1a583048033077c16a8019005a0bbc714800b00c60e2c008402d8032077c03480d5019e08a40bf802d05ca17f4018835d035a011a018c1df005a03d411480191c5201a4005807d04ce3c9c01b841500620fec026403180060014185819f012500b60ef8e2900320e2c014c2d50016018c008401980060014089841f0006006403780050062057a00cc019005a00e4114841507ea0f1c11484151e4e03541c58029092202ec0ef81c308be0d0c15281cb070a0bba01cc0bb19363712016c02d000a044c00188f11262252420d80cf02ee00a44b089651fca0e74471402d8c6e0364016403183922552016c63700f60604002811303be0b5443980af10f100ae16a8010805300144678003000a2d0c16c802b0052027c4634029917200ac463888f012e027405d802d00520f140c98687006221ac72b81170916035415640318326077c034848d1d7225d4029402d90d605dc466402b883e000a014c0bb1fc9008e72385530455006600281130006106c43f4009819e026c0a380e11059001e00c8009000a001c00680a9094e0fd4472848d05f22a8c1148593082a1ffc3f281f510c60cdc08d813702ae03e200cc009039e14d4002800705f211f405483fb07ea239400082ed04520af420a860705c1002600384ad091e0004352800702b616d471984ad000a0be41148593007219a411f80251eca38bc20a40078b6a014400380050152001400482f90b6a02141a882ee801300bc0004007800e3b342da80390cde08a40038e0b03061a9433c805d080218840108527002d001e2da800505f211f401c8e0a800738a400481df001631a4001800700320152001c00901a638a458281df000600b4014802302220114009807b1885000e114820d1c5200240158003180d00ae1068015042e22140ef80d30016024401582e31b8e088443d402b9c52077c034805f01ea052a001c00901a62c140ef80050192012c03586b50dc21d8c62c800b016e31a422780028047034c0ef80770051006602c81de801300241c3800703be002c0778069036e032401f806301ea00641fd80870ada010c4bd8e15016a056c038401983be002c004806301ea0e1c00380690452083400a805f004619bc015400983be01a4032800300120f5c01883eb0ac603a40308fc7003202e401e808b00ae03d200cc065001200c42b181df01a60354034800b036e032400c83410116)) (q (ReplayFast.packedGroup 2 0xbbc176800b000e030c123833b048a0afc00680050a56006c2db82bd005a0d8c7c9804705c1001e001853500020bb400680050a5614c400d80070b6216dc023835905c2181c01f400d801a000400180050a6a14c400d85b50132028417680190772003c7b98145029e0dec0798057006e0052007c0030a6a) (ReplayFast.packedGroup 1 0x9000200bc1b58001801a000400180050a6a006c17680070076298400f81b0800f000c29880010a6a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25067 : (runProg 6 (evenMask 217) (s25067,get4 s25067 0) p25067).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h42 h44 h48 h70 h76 h84 h86 h88 h96 h104 h106 h116
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u48 (R u44 (R u42 Z2243 42) 44) 48)
  have u36 := (R u48 (R u44 (R u42 Z2253 42) 44) 48)
  have u60 := (R u48 (R u44 (R u42 Z2254 42) 44) 48)
  have u12 := (R u48 (R u44 (R u42 Z2255 42) 44) 48)
  have u112 := (R u48 Z2454 48)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s25067 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4334,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1083,Z6016,Z1083,Z1083⟩,⟨(R Z1971 u104 104),Z7178,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u127 Z3057 127)⟩,⟨⟨(R u1 Z211 1),(R (R (R (R Z4931 u12 12) u43 43) u76 76) u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1308,Z6410,Z1308,Z1308⟩,⟨Z2341,Z7299,Z2341,Z2341⟩,(R u127 Z3251 127)⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z5091 u96 96),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1480,Z6755,Z1480,Z1480⟩,⟨(R u116 (R u113 Z2569 113) 116),(R Z7571 u104 104),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,Z3585⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R (R (R Z5363 u36 36) u86 86) u96 96),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7043,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2804 u86 86),(R Z7748 u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4490 u43 43),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1168,Z6146,Z1168,Z1168⟩,⟨(R u48 Z2045 48),Z7216,(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R u63 Z3140 63)⟩,⟨⟨(R u70 Z291 70),(R (R (R Z4969 u12 12) u36 36) u76 76),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1332,Z6532,Z1332,Z1332⟩,⟨(R u48 (R u42 Z2361 42) 48),(R Z7346 u104 104),(R u48 (R u42 Z2361 42) 48),(R u48 (R u42 Z2361 42) 48)⟩,(R u63 (R u48 Z3274 48) 63)⟩,⟨⟨(R u79 Z646 79),(R Z5154 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1503,Z6781,Z1503,Z1503⟩,⟨(R u113 Z2633 113),(R Z7617 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3633⟩,⟨⟨Z877,Z5531,Z877,Z877⟩,⟨Z1798,Z7071,Z1798,Z1798⟩,⟨Z2859,(R Z7802 u104 104),Z2859,Z2859⟩,(R (R (R Z4078 u12 12) u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4646,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1261,Z6194,Z1261,Z1261⟩,⟨(R u42 Z2143 42),Z7240,(R u42 Z2143 42),(R u42 Z2143 42)⟩,Z3197⟩,⟨⟨(R u79 Z343 79),(R (R (R Z5009 u12 12) u76 76) u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1375,(R Z6604 u104 104),Z1375,Z1375⟩,⟨(R u48 (R u44 Z2472 44) 48),Z7387,(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,Z3395⟩,⟨⟨(R Z697 u6 6),(R (R Z5248 u36 36) u84 84),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1519,Z6821,Z1519,Z1519⟩,⟨Z2700,Z7658,Z2700,Z2700⟩,Z3689⟩,⟨⟨Z940,(R (R Z5653 u36 36) u96 96),Z940,Z940⟩,⟨Z1894,Z7116,Z1894,Z1894⟩,(R u49 Z2930 49),(R Z4146 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4849 u36 36) u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1292,Z6262,Z1292,Z1292⟩,⟨Z2235,Z7270,Z2235,Z2235⟩,Z3221⟩,⟨⟨(R u65 Z437 65),(R (R (R (R Z5045 u12 12) u43 43) u60 60) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1420 u12 12) u60 60),Z6698,(R (R Z1420 u12 12) u60 60),(R (R Z1420 u12 12) u60 60)⟩,⟨(R u113 Z2532 113),(R Z7437 u104 104),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3498⟩,⟨⟨(R u15 Z728 15),(R Z5291 u84 84),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6847,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2768,Z7695,Z2768,Z2768⟩,Z3823⟩,⟨⟨Z1026,(R Z5756 u36 36),Z1026,Z1026⟩,⟨Z1930,Z7144,Z1930,Z1930⟩,Z2998,(R Z4258 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4370,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1100 u6 6) u24 24),Z6106,(R (R Z1100 u6 6) u24 24),(R (R Z1100 u6 6) u24 24)⟩,⟨(R Z2001 u47 47),Z7184,(R Z2001 u47 47),(R Z2001 u47 47)⟩,Z3068⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R (R (R Z4938 u12 12) u76 76) u86 86),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1318,Z6448,Z1318,Z1318⟩,⟨Z2345,Z7306,Z2345,Z2345⟩,(R u127 Z3255 127)⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5110,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1490,Z6760,Z1490,Z1490⟩,⟨(R u113 Z2573 113),(R Z7581 u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3595⟩,⟨⟨(R u79 Z786 79),(R Z5382 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1735 u36 36),Z7051,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u63 Z2815 63),Z7755,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4510,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),Z6162,(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z2121,Z7226,Z2121,Z2121⟩,(R u127 Z3154 127)⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R (R Z4976 u12 12) u76 76),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1336,(R Z6544 u104 104),Z1336,Z1336⟩,⟨Z2383,Z7354,Z2383,Z2383⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u79 Z657 79),(R (R Z5196 u84 84) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1507,Z6785,Z1507,Z1507⟩,⟨(R u116 Z2678 116),Z7634,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3642⟩,⟨⟨Z889,(R Z5548 u36 36),Z889,Z889⟩,⟨Z1812,Z7095,Z1812,Z1812⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z7828 u104 104),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,(R (R (R Z4098 u12 12) u43 43) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4742 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1267,Z6212,Z1267,Z1267⟩,⟨(R u44 (R u42 Z2147 42) 44),Z7247,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,Z3203⟩,⟨⟨Z353,(R (R (R Z5013 u12 12) u36 36) u76 76),Z353,Z353⟩,⟨Z1382,Z6624,Z1382,Z1382⟩,⟨(R u49 Z2511 49),Z7411,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3452⟩,⟨⟨Z707,(R (R Z5267 u84 84) u96 96),Z707,Z707⟩,⟨Z1525,Z6828,Z1525,Z1525⟩,⟨(R u113 Z2727 113),(R Z7671 u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3735⟩,⟨⟨(R Z964 u84 84),(R Z5667 u36 36),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1905,Z7120,Z1905,Z1905⟩,(R u113 Z2946 113),Z4186⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4910 u12 12) u76 76) u96 96),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1296,Z6280,Z1296,Z1296⟩,⟨(R Z2240 u108 108),(R Z7277 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3225⟩,⟨⟨(R u65 Z447 65),(R (R (R Z5056 u12 12) u60 60) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1443 u76 76) u96 96),Z6736,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2536 113),(R Z7446 u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3524⟩,⟨⟨(R u79 Z745 79),(R Z5314 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6865 u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2775,Z7708,Z2775,Z2775⟩,Z3831⟩,⟨⟨Z1046,(R (R Z5766 u36 36) u60 60),Z1046,Z1046⟩,⟨Z1938,(R Z7154 u104 104),Z1938,Z1938⟩,Z3009,(R (R Z4270 u86 86) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4410,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1142,Z6122,Z1142,Z1142⟩,⟨(R Z2024 u104 104),Z7191,(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u116 Z3108 116)⟩,⟨⟨(R u65 Z238 65),(R (R (R Z4944 u12 12) u76 76) u86 86),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1323,Z6480,Z1323,Z1323⟩,⟨(R u48 Z2350 48),Z7332,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u127 Z3260 127)⟩,⟨⟨(R u79 Z556 79),(R Z5127 u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1494,Z6768,Z1494,Z1494⟩,⟨(R u113 Z2577 113),Z7589,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5394 u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1761,Z7056,Z1761,Z1761⟩,⟨(R u127 Z2840 127),Z7765,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z4046⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4542 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z6174,(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2134 u106 106),Z7230,(R Z2134 u106 106),(R Z2134 u106 106)⟩,(R u127 Z3165 127)⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4981 u12 12) u36 36) u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1341,Z6556,Z1341,Z1341⟩,⟨(R (R Z2396 u106 106) u112 112),Z7360,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3325⟩,⟨⟨Z669,(R (R Z5207 u84 84) u86 86),Z669,Z669⟩,⟨Z1511,Z6791,Z1511,Z1511⟩,⟨(R u116 Z2685 116),Z7641,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3661⟩,⟨⟨(R Z914 u84 84),(R Z5587 u96 96),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 Z1847 116),Z7101,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 (R u88 Z2892 88) 116),Z7842,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩,(R (R (R Z4114 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4774 u36 36) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1283,Z6230,Z1283,Z1283⟩,⟨(R u44 (R u42 Z2151 42) 44),Z7251,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,Z3212⟩,⟨⟨(R u70 Z390 70),(R (R (R (R Z5019 u12 12) u36 36) u60 60) u76 76),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1392,(R Z6646 u104 104),Z1392,Z1392⟩,⟨(R u49 Z2524 49),Z7424,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3464⟩,⟨⟨(R u70 Z712 70),(R (R (R Z5275 u36 36) u60 60) u84 84),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1545,Z6835,Z1545,Z1545⟩,⟨(R u113 Z2738 113),Z7677,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3761⟩,⟨⟨Z969,(R (R Z5709 u36 36) u96 96),Z969,Z969⟩,⟨Z1920,Z7127,Z1920,Z1920⟩,(R u113 Z2955 113),(R (R Z4214 u36 36) u84 84)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4920 u12 12) u76 76),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨Z1300,Z6310,Z1300,Z1300⟩,⟨(R Z2319 u47 47),Z7288,(R Z2319 u47 47),(R Z2319 u47 47)⟩,Z3229⟩,⟨⟨Z455,(R Z5072 u84 84),Z455,Z455⟩,⟨Z1447,Z6742,Z1447,Z1447⟩,⟨Z2541,(R Z7454 u104 104),Z2541,Z2541⟩,Z3536⟩,⟨⟨(R u79 Z749 79),(R (R Z5329 u86 86) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1629,Z6873,Z1629,Z1629⟩,⟨Z2779,(R Z7717 u104 104),Z2779,Z2779⟩,Z3854⟩,⟨⟨Z1064,(R Z5856 u43 43),Z1064,Z1064⟩,⟨Z1956,Z7161,Z1956,Z1956⟩,(R Z3016 u106 106),(R Z4282 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4466,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1158 88),Z6130,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u48 Z2032 48),(R Z7195 u104 104),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3120 u108 108)⟩,⟨⟨(R u70 Z282 70),(R (R (R (R Z4950 u12 12) u60 60) u76 76) u86 86),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨Z1327,Z6496,Z1327,Z1327⟩,⟨(R u42 Z2355 42),Z7339,(R u42 Z2355 42),(R u42 Z2355 42)⟩,(R u63 (R u48 Z3267 48) 63)⟩,⟨⟨(R u15 Z621 15),(R Z5139 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,(R Z6772 u104 104),Z1499,Z1499⟩,⟨(R u116 (R u113 Z2622 113) 116),Z7603,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5464 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),Z7062,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2849 127),(R Z7780 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R (R (R Z4060 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4590,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1256,Z6188,Z1256,Z1256⟩,⟨(R u44 (R u42 Z2139 42) 44),Z7236,(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,Z3186⟩,⟨⟨(R u79 Z334 79),(R (R (R (R Z5002 u12 12) u36 36) u76 76) u96 96),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1356,Z6580,Z1356,Z1356⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7370 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3353⟩,⟨⟨(R Z692 u6 6),(R Z5234 u84 84),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1515,Z6816,Z1515,Z1515⟩,⟨(R u116 (R Z2696 u84 84) 116),Z7646,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩,Z3675⟩,⟨⟨Z924,(R Z5599 u96 96),Z924,Z924⟩,⟨(R (R Z1866 u104 104) u108 108),Z7110,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2912,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4790 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1288,Z6246,Z1288,Z1288⟩,⟨(R u42 Z2155 42),(R Z7258 u104 104),(R u42 Z2155 42),(R u42 Z2155 42)⟩,Z3217⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5027 u12 12) u60 60) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1396,Z6660,Z1396,Z1396⟩,⟨(R u113 Z2528 113),Z7432,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3491⟩,⟨⟨Z716,(R (R Z5283 u60 60) u84 84),Z716,Z716⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z6841 u104 104),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u113 Z2745 113),Z7689,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3810⟩,⟨⟨Z984,(R (R Z5716 u36 36) u96 96),Z984,Z984⟩,⟨Z1925,Z7133,Z1925,Z1925⟩,Z2965,(R Z4242 u84 84)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R (R Z4926 u12 12) u76 76) u84 84) u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1304,Z6336,Z1304,Z1304⟩,⟨Z2329,Z7295,Z2329,Z2329⟩,(R u63 (R Z3247 u47 47) 63)⟩,⟨⟨(R Z480 u12 12),(R (R Z5077 u86 86) u96 96),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1470,Z6749,Z1470,Z1470⟩,⟨(R u49 Z2549 49),(R Z7472 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3543⟩,⟨⟨(R u79 Z755 79),(R (R Z5352 u86 86) u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7037,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2796,(R Z7734 u104 104),Z2796,Z2796⟩,Z3873⟩,⟨⟨(R Z1072 u86 86),Z5982,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1967,Z7173,Z1967,Z1967⟩,(R u127 Z3049 127),(R Z4310 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4338,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1085,Z6022,Z1085,Z1085⟩,⟨Z1977,Z7179,Z1977,Z1977⟩,(R u127 Z3061 127)⟩,⟨⟨(R u1 Z213 1),(R (R (R Z4934 u12 12) u76 76) u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1315,Z6436,Z1315,Z1315⟩,⟨Z2342,(R Z7300 u104 104),Z2342,Z2342⟩,(R u127 Z3252 127)⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5100 u60 60),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1481,Z6756,Z1481,Z1481⟩,⟨(R u116 (R u113 Z2570 113) 116),Z7576,(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,Z3589⟩,⟨⟨(R u15 Z766 15),(R (R Z5372 u86 86) u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7046 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2805 u86 86),(R Z7750 u104 104),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4494,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1171,Z6148,Z1171,Z1171⟩,⟨(R u48 Z2050 48),Z7217,(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R u127 Z3151 127)⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z4970 u12 12) u76 76),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨Z1333,Z6538,Z1333,Z1333⟩,⟨(R u48 Z2362 48),Z7349,(R u48 Z2362 48),(R u48 Z2362 48)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z647 79),(R Z5156 u36 36),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1504,Z6782,Z1504,Z1504⟩,⟨(R u113 Z2634 113),Z7622,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3635⟩,⟨⟨Z886,(R Z5541 u96 96),Z886,Z886⟩,⟨Z1799,Z7072,Z1799,Z1799⟩,⟨(R (R Z2881 u24 24) u52 52),Z7813,(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,(R (R (R Z4082 u12 12) u36 36) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4698,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1262,Z6202,Z1262,Z1262⟩,⟨(R u42 Z2144 42),(R Z7241 u104 104),(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3199⟩,⟨⟨(R u79 Z344 79),(R (R (R (R Z5010 u12 12) u60 60) u76 76) u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1376,Z6608,Z1376,Z1376⟩,⟨(R u48 (R Z2478 u47 47) 48),Z7393,(R u48 (R Z2478 u47 47) 48),(R u48 (R Z2478 u47 47) 48)⟩,Z3397⟩,⟨⟨(R u70 Z702 70),(R Z5257 u84 84),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1520,(R Z6822 u104 104),Z1520,Z1520⟩,⟨(R u49 Z2706 49),(R Z7660 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3690⟩,⟨⟨Z941,(R Z5654 u96 96),Z941,Z941⟩,⟨Z1896,Z7117,Z1896,Z1896⟩,(R u49 Z2932 49),Z4158⟩⟩,⟨⟨⟨Z139,(R Z4863 u36 36),Z139,Z139⟩,⟨Z1293,(R Z6266 u104 104),Z1293,Z1293⟩,⟨(R Z2236 u108 108),(R Z7272 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3222⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5046 u12 12) u43 43) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1424,Z6700,Z1424,Z1424⟩,⟨(R u113 Z2533 113),Z7440,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3505⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R (R (R Z5301 u43 43) u60 60) u84 84),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6854,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2769,Z7696,Z2769,Z2769⟩,Z3826⟩,⟨⟨Z1027,(R (R Z5759 u36 36) u60 60),Z1027,Z1027⟩,⟨Z1932,(R Z7145 u104 104),Z1932,Z1932⟩,Z3002,(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4374,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1102 u6 6) u24 24),Z6110,(R (R Z1102 u6 6) u24 24),(R (R Z1102 u6 6) u24 24)⟩,⟨(R Z2002 u47 47),Z7186,(R Z2002 u47 47),(R Z2002 u47 47)⟩,(R u116 Z3099 116)⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R (R Z4939 u12 12) u76 76) u86 86),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1319,Z6452,Z1319,Z1319⟩,⟨Z2347,Z7321,Z2347,Z2347⟩,(R u127 Z3256 127)⟩,⟨⟨(R u79 Z550 79),Z5114,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1491,Z6762,Z1491,Z1491⟩,⟨(R u113 Z2574 113),Z7584,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3598⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5387 u86 86),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1751,Z7052,Z1751,Z1751⟩,⟨(R u63 Z2826 63),Z7757,(R u63 Z2826 63),(R u63 Z2826 63)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4518 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),Z6166,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R Z2130 u106 106),Z7227,(R Z2130 u106 106),(R Z2130 u106 106)⟩,(R u127 Z3162 127)⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R (R (R Z4977 u12 12) u60 60) u76 76),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1338,Z6546,Z1338,Z1338⟩,⟨Z2384,(R Z7355 u104 104),Z2384,Z2384⟩,Z3317⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5197 u84 84) u86 86) u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1508,(R Z6786 u104 104),Z1508,Z1508⟩,⟨(R u116 Z2679 116),Z7635,(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3644⟩,⟨⟨(R (R Z911 u84 84) u86 86),Z5551,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1814,Z7096,Z1814,Z1814⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z7829 u104 104),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,(R (R (R Z4100 u12 12) u43 43) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4749 u12 12) u60 60) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1268,Z6218,Z1268,Z1268⟩,⟨(R u44 (R u42 Z2148 42) 44),Z7248,(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,Z3208⟩,⟨⟨(R (R Z377 u6 6) u24 24),(R (R (R (R Z5015 u12 12) u36 36) u43 43) u76 76),(R (R Z377 u6 6) u24 24),(R (R Z377 u6 6) u24 24)⟩,⟨Z1388,Z6628,Z1388,Z1388⟩,⟨(R u49 Z2514 49),Z7413,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3456⟩,⟨⟨(R u70 Z708 70),(R (R Z5268 u36 36) u84 84),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1532,Z6829,Z1532,Z1532⟩,⟨(R u113 Z2731 113),(R Z7672 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3739⟩,⟨⟨(R Z965 u84 84),(R Z5671 u36 36),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1906,(R Z7121 u104 104),Z1906,Z1906⟩,(R u113 Z2947 113),(R (R Z4190 u84 84) u86 86)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R (R Z4911 u12 12) u36 36) u76 76),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1297,Z6286,Z1297,Z1297⟩,⟨Z2295,Z7279,Z2295,Z2295⟩,Z3226⟩,⟨⟨(R u65 Z449 65),(R (R Z5057 u84 84) u86 86),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1444 u76 76) u84 84),Z6737,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u113 Z2537 113),Z7449,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3527⟩,⟨⟨(R u79 Z746 79),(R Z5315 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6867 u104 104),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2776,Z7710,Z2776,Z2776⟩,Z3832⟩,⟨⟨Z1048,(R Z5767 u36 36),Z1048,Z1048⟩,⟨Z1941,(R Z7156 u104 104),Z1941,Z1941⟩,(R Z3012 u106 106),(R (R Z4274 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4422,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1153 u24 24),Z6124,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2025 u104 104),Z7192,(R Z2025 u104 104),(R Z2025 u104 104)⟩,Z3110⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z4946 u12 12) u43 43) u76 76) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1324,Z6486,Z1324,Z1324⟩,⟨(R u48 Z2351 48),Z7333,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u127 Z3261 127)⟩,⟨⟨(R u79 Z557 79),(R Z5128 u36 36),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1495,Z6769,Z1495,Z1495⟩,⟨Z2594,(R Z7590 u104 104),Z2594,Z2594⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5418,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1762 u106 106),Z7057,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2841 127),Z7768,(R u127 Z2841 127),(R u127 Z2841 127)⟩,(R (R Z4050 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z4550 u96 96),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),Z6182,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2135,(R Z7231 u104 104),Z2135,Z2135⟩,(R u127 Z3166 127)⟩,⟨⟨(R u15 Z320 15),(R (R (R Z4985 u12 12) u43 43) u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,Z6562,Z1343,Z1343⟩,⟨(R (R Z2397 u106 106) u112 112),Z7361,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3326⟩,⟨⟨Z671,(R (R Z5212 u36 36) u84 84),Z671,Z671⟩,⟨Z1512,Z6792,Z1512,Z1512⟩,⟨(R u116 Z2687 116),Z7642,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3663⟩,⟨⟨(R Z915 u86 86),Z5589,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1848,Z7106,Z1848,Z1848⟩,(R u116 Z2896 116),(R (R (R Z4116 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4775 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1285,Z6232,Z1285,Z1285⟩,⟨(R u44 (R u42 Z2152 42) 44),Z7253,(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,Z3213⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R (R (R Z5020 u12 12) u36 36) u76 76),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1393,(R Z6648 u104 104),Z1393,Z1393⟩,⟨(R u113 Z2525 113),(R Z7427 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3465⟩,⟨⟨Z713,(R Z5277 u84 84),Z713,Z713⟩,⟨(R (R Z1547 u86 86) u96 96),Z6837,(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u113 Z2739 113),Z7683,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3762⟩,⟨⟨Z972,(R (R (R Z5711 u36 36) u43 43) u96 96),Z972,Z972⟩,⟨Z1922,Z7129,Z1922,Z1922⟩,(R u113 Z2956 113),(R Z4218 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R (R Z4921 u12 12) u76 76) u84 84) u86 86),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1301,Z6314,Z1301,Z1301⟩,⟨(R Z2321 u47 47),Z7289,(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R u63 Z3232 63)⟩,⟨⟨Z459,(R Z5074 u86 86),Z459,Z459⟩,⟨Z1452,Z6746,Z1452,Z1452⟩,⟨(R u49 Z2546 49),Z7459,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3538⟩,⟨⟨(R u79 Z750 79),(R Z5339 u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1630 u24 24),Z6879,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2781,Z7722,Z2781,Z2781⟩,Z3861⟩,⟨⟨Z1069,Z5962,Z1069,Z1069⟩,⟨(R u70 Z1957 70),Z7162,(R u70 Z1957 70),(R u70 Z1957 70)⟩,(R Z3017 u106 106),(R (R Z4290 u43 43) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4470 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1159 88),Z6132,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u48 Z2038 48),Z7198,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3124⟩,⟨⟨(R u70 Z284 70),(R (R (R Z4951 u12 12) u76 76) u86 86),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1328,Z6512,Z1328,Z1328⟩,⟨Z2358,Z7341,Z2358,Z2358⟩,(R u63 Z3268 63)⟩,⟨⟨(R u15 Z622 15),(R (R Z5146 u60 60) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,Z6775,Z1500,Z1500⟩,⟨(R u116 (R u113 Z2623 113) 116),Z7604,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5509,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1789 u36 36) u43 43),Z7066,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨(R u127 Z2850 127),Z7792,(R u127 Z2850 127),(R u127 Z2850 127)⟩,(R (R Z4066 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4610,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1257,Z6190,Z1257,Z1257⟩,⟨(R u44 (R u42 Z2140 42) 44),Z7237,(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,Z3194⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5003 u12 12) u76 76) u96 96),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,Z6588,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7375,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3355⟩,⟨⟨Z694,(R Z5235 u84 84),Z694,Z694⟩,⟨Z1516,Z6817,Z1516,Z1516⟩,⟨(R u116 (R Z2697 u84 84) 116),Z7648,(R u116 (R Z2697 u84 84) 116),(R u116 (R Z2697 u84 84) 116)⟩,Z3680⟩,⟨⟨Z934,(R (R Z5606 u60 60) u96 96),Z934,Z934⟩,⟨Z1871,(R Z7111 u104 104),Z1871,Z1871⟩,(R u49 Z2920 49),Z4130⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4791 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1289,Z6250,Z1289,Z1289⟩,⟨(R u42 Z2156 42),Z7263,(R u42 Z2156 42),(R u42 Z2156 42)⟩,Z3218⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5030 u12 12) u43 43) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1399,Z6670,Z1399,Z1399⟩,⟨(R u113 Z2529 113),Z7434,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3493⟩,⟨⟨(R u70 Z717 70),(R Z5284 u84 84),(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1551 u86 86),Z6842,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2750,(R Z7690 u104 104),Z2750,Z2750⟩,Z3811⟩,⟨⟨(R (R Z992 u24 24) u52 52),(R Z5724 u96 96),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1926,Z7135,Z1926,Z1926⟩,(R Z2987 u60 60),(R (R Z4246 u60 60) u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R (R Z4927 u12 12) u36 36) u76 76) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1305,Z6342,Z1305,Z1305⟩,⟨Z2330,Z7296,Z2330,Z2330⟩,(R u127 Z3248 127)⟩,⟨⟨Z491,(R (R Z5078 u36 36) u86 86),Z491,Z491⟩,⟨Z1471,Z6752,Z1471,Z1471⟩,⟨(R u49 Z2550 49),(R Z7473 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3553⟩,⟨⟨(R u79 Z757 79),(R (R Z5353 u36 36) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7040,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2801 u86 86),Z7739,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3874⟩,⟨⟨(R Z1074 u86 86),Z5990,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u70 Z1968 70),Z7175,(R u70 Z1968 70),(R u70 Z1968 70)⟩,(R u127 Z3050 127),Z4314⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4350,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1094,Z6102,Z1094,Z1094⟩,⟨Z1978,Z7180,Z1978,Z1978⟩,(R u127 Z3062 127)⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R (R (R Z4935 u12 12) u60 60) u76 76) u84 84),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1316,Z6442,Z1316,Z1316⟩,⟨Z2343,Z7303,Z2343,Z2343⟩,(R u127 Z3253 127)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5103,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1482,(R Z6757 u104 104),Z1482,Z1482⟩,⟨(R u116 (R u113 Z2571 113) 116),Z7577,(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,Z3591⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z5374 u36 36) u86 86),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7047,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2806,(R Z7752 u104 104),Z2806,Z2806⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4502,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1181,Z6154,Z1181,Z1181⟩,⟨(R Z2053 u36 36),(R Z7220 u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u127 Z3152 127)⟩,⟨⟨(R u70 Z295 70),(R (R Z4971 u12 12) u76 76),(R u70 Z295 70),(R u70 Z295 70)⟩,⟨Z1334,Z6540,Z1334,Z1334⟩,⟨(R u48 Z2364 48),Z7351,(R u48 Z2364 48),(R u48 Z2364 48)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z648 79),Z5167,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1505,Z6783,Z1505,Z1505⟩,⟨(R u113 Z2635 113),Z7629,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3639⟩,⟨⟨Z887,(R Z5543 u36 36),Z887,Z887⟩,⟨Z1800,(R Z7075 u104 104),Z1800,Z1800⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z7821 u104 104),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,(R (R Z4086 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4726,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1264,(R Z6206 u104 104),Z1264,Z1264⟩,⟨(R u42 Z2145 42),Z7244,(R u42 Z2145 42),(R u42 Z2145 42)⟩,Z3200⟩,⟨⟨(R u79 Z346 79),(R (R (R Z5011 u12 12) u76 76) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1377,Z6616,Z1377,Z1377⟩,⟨(R u49 Z2509 49),Z7394,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3418⟩,⟨⟨(R u70 Z705 70),(R (R (R Z5258 u36 36) u84 84) u96 96),(R u70 Z705 70),(R u70 Z705 70)⟩,⟨Z1521,Z6825,Z1521,Z1521⟩,⟨(R u49 Z2707 49),Z7665,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3691⟩,⟨⟨Z960,(R Z5662 u96 96),Z960,Z960⟩,⟨Z1899,Z7118,Z1899,Z1899⟩,(R u113 Z2940 113),Z4170⟩⟩,⟨⟨⟨Z141,(R Z4867 u36 36),Z141,Z141⟩,⟨Z1294,Z6270,Z1294,Z1294⟩,⟨(R Z2237 u108 108),(R Z7274 u104 104),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3223⟩,⟨⟨(R u65 Z441 65),(R (R Z5050 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),Z6731,(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2534 113),Z7442,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3510⟩,⟨⟨(R u79 Z743 79),(R Z5306 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6856 u104 104),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2773,Z7703,Z2773,Z2773⟩,Z3829⟩,⟨⟨Z1044,(R (R Z5762 u36 36) u43 43),Z1044,Z1044⟩,⟨Z1935,Z7151,Z1935,Z1935⟩,Z3004,(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4378 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1129,Z6118,Z1129,Z1129⟩,⟨(R Z2003 u47 47),Z7187,(R Z2003 u47 47),(R Z2003 u47 47)⟩,Z3101⟩,⟨⟨(R u65 Z232 65),(R (R (R (R Z4941 u12 12) u76 76) u86 86) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1320,Z6454,Z1320,Z1320⟩,⟨Z2348,(R Z7325 u104 104),Z2348,Z2348⟩,(R u127 Z3257 127)⟩,⟨⟨(R u79 Z551 79),Z5118,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,Z6763,Z1492,Z1492⟩,⟨(R u113 Z2575 113),Z7586,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3602⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5389 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1759 u106 106),Z7053,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u127 Z2834 127),Z7758,(R u127 Z2834 127),(R u127 Z2834 127)⟩,(R Z4010 u36 36)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4522 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z6168,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R Z2131 u106 106),Z7228,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u127 Z3163 127)⟩,⟨⟨(R (R u70 Z299 70) u86 86),(R (R Z4978 u12 12) u76 76),(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1339,Z6548,Z1339,Z1339⟩,⟨Z2394,Z7356,Z2394,Z2394⟩,Z3318⟩,⟨⟨(R u79 Z659 79),(R (R Z5199 u84 84) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1509,Z6787,Z1509,Z1509⟩,⟨(R u116 Z2681 116),(R Z7636 u104 104),(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3645⟩,⟨⟨(R (R Z912 u84 84) u86 86),Z5556,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1815,Z7097,Z1815,Z1815⟩,⟨(R u116 Z2886 116),(R Z7832 u104 104),(R u116 Z2886 116),(R u116 Z2886 116)⟩,(R (R Z4102 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4758 u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1271,Z6220,Z1271,Z1271⟩,⟨(R u44 (R u42 Z2149 42) 44),Z7249,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,Z3210⟩,⟨⟨(R Z378 u24 24),(R (R (R Z5016 u12 12) u36 36) u76 76),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1389,(R Z6632 u104 104),Z1389,Z1389⟩,⟨(R u49 Z2515 49),Z7422,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3458⟩,⟨⟨Z709,(R (R Z5269 u36 36) u84 84),Z709,Z709⟩,⟨Z1533,(R Z6832 u104 104),Z1533,Z1533⟩,⟨(R u113 Z2732 113),Z7674,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3756⟩,⟨⟨(R Z966 u84 84),Z5679,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1918,Z7124,Z1918,Z1918⟩,(R u113 Z2952 113),(R Z4206 u84 84)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4916 u12 12) u76 76),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1298,Z6290,Z1298,Z1298⟩,⟨Z2300,Z7281,Z2300,Z2300⟩,Z3227⟩,⟨⟨(R u65 Z450 65),(R (R Z5062 u84 84) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),Z6738,(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2538 113),Z7451,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3528⟩,⟨⟨(R u79 Z747 79),(R Z5327 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1627 u24 24),(R Z6868 u104 104),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2777,(R Z7714 u104 104),Z2777,Z2777⟩,Z3847⟩,⟨⟨Z1049,(R (R (R Z5777 u36 36) u43 43) u60 60),Z1049,Z1049⟩,⟨(R Z1946 u6 6),(R Z7157 u104 104),(R Z1946 u6 6),(R Z1946 u6 6)⟩,(R Z3014 u106 106),(R (R Z4276 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4426 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1154 u24 24),Z6126,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2027 u104 104),Z7193,(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u116 Z3112 116)⟩,⟨⟨(R u70 Z275 70),(R (R (R Z4947 u12 12) u76 76) u86 86),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1325,Z6492,Z1325,Z1325⟩,⟨(R u48 Z2352 48),Z7335,(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z562 u76 76),Z5137,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1496,Z6770,Z1496,Z1496⟩,⟨(R u49 Z2610 49),Z7595,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3616⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5419,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1763 u106 106),Z7058,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u127 Z2846 127),(R Z7769 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R (R (R Z4054 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4554 u36 36),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1235,Z6184,Z1235,Z1235⟩,⟨(R u44 (R u42 Z2137 42) 44),Z7232,(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,Z3175⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4989 u12 12) u60 60) u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1345,Z6566,Z1345,Z1345⟩,⟨(R Z2398 u112 112),(R Z7363 u104 104),(R Z2398 u112 112),(R Z2398 u112 112)⟩,Z3351⟩,⟨⟨Z683,(R Z5223 u84 84),Z683,Z683⟩,⟨Z1513,Z6807,Z1513,Z1513⟩,⟨(R u116 Z2690 116),Z7644,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3668⟩,⟨⟨Z917,(R Z5596 u60 60),Z917,Z917⟩,⟨(R u116 Z1854 116),Z7107,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u116 (R u88 Z2898 88) 116),(R (R Z4118 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4776 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1286,Z6234,Z1286,Z1286⟩,⟨(R u42 Z2153 42),Z7255,(R u42 Z2153 42),(R u42 Z2153 42)⟩,Z3214⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R (R Z5021 u12 12) u76 76),(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1394,(R Z6652 u104 104),Z1394,Z1394⟩,⟨(R u113 Z2526 113),Z7428,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3488⟩,⟨⟨(R u70 Z714 70),(R (R Z5279 u43 43) u84 84),(R u70 Z714 70),(R u70 Z714 70)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6839,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u113 Z2743 113),Z7684,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3763⟩,⟨⟨Z973,(R (R Z5714 u36 36) u96 96),Z973,Z973⟩,⟨Z1923,(R Z7130 u104 104),Z1923,Z1923⟩,(R u113 Z2958 113),(R Z4222 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z4923 u12 12) u76 76) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1302,Z6318,Z1302,Z1302⟩,⟨Z2326,Z7292,Z2326,Z2326⟩,(R u63 Z3234 63)⟩,⟨⟨(R u42 Z469 42),(R Z5075 u86 86),(R u42 Z469 42),(R u42 Z469 42)⟩,⟨Z1464,Z6747,Z1464,Z1464⟩,⟨(R u49 Z2547 49),Z7466,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3540⟩,⟨⟨(R u79 Z751 79),(R Z5340 u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1631 u24 24),Z6880,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2787,Z7728,Z2787,Z2787⟩,Z3866⟩,⟨⟨(R Z1070 u86 86),Z5966,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u70 Z1959 70),Z7169,(R u70 Z1959 70),(R u70 Z1959 70)⟩,Z3018,(R Z4294 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4478,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1161 88),Z6138,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u48 Z2039 48),Z7200,(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u63 Z3127 63)⟩,⟨⟨(R u70 Z286 70),(R (R Z4966 u12 12) u76 76),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1329,Z6520,Z1329,Z1329⟩,⟨(R u48 (R u42 Z2359 42) 48),Z7342,(R u48 (R u42 Z2359 42) 48),(R u48 (R u42 Z2359 42) 48)⟩,(R u63 (R u48 Z3272 48) 63)⟩,⟨⟨(R u15 Z634 15),(R Z5147 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1501,Z6777,Z1501,Z1501⟩,⟨(R u116 (R u113 Z2624 113) 116),Z7611,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,Z3620⟩,⟨⟨Z864,(R Z5510 u96 96),Z864,Z864⟩,⟨Z1796,Z7067,Z1796,Z1796⟩,⟨(R u127 Z2852 127),(R Z7799 u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,(R (R Z4070 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4630,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1259,Z6192,Z1259,Z1259⟩,⟨(R u42 Z2141 42),Z7238,(R u42 Z2141 42),(R u42 Z2141 42)⟩,Z3195⟩,⟨⟨(R u79 Z340 79),(R (R (R Z5004 u12 12) u76 76) u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1370,Z6594,Z1370,Z1370⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7381 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3357⟩,⟨⟨(R Z695 u6 6),(R (R Z5237 u36 36) u84 84),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1517,Z6818,Z1517,Z1517⟩,⟨(R u116 (R Z2698 u84 84) 116),Z7650,(R u116 (R Z2698 u84 84) 116),(R u116 (R Z2698 u84 84) 116)⟩,Z3682⟩,⟨⟨Z935,(R Z5608 u36 36),Z935,Z935⟩,⟨Z1873,Z7112,Z1873,Z1873⟩,(R u49 Z2921 49),Z4138⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4818,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1290,Z6254,Z1290,Z1290⟩,⟨Z2229,(R Z7265 u104 104),Z2229,Z2229⟩,Z3219⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5034 u12 12) u60 60) u76 76),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1405,Z6672,Z1405,Z1405⟩,⟨(R u113 Z2530 113),Z7435,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3495⟩,⟨⟨Z720,(R Z5287 u84 84),Z720,Z720⟩,⟨(R (R Z1552 u86 86) u96 96),Z6844,(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨Z2753,Z7691,Z2753,Z2753⟩,Z3813⟩,⟨⟨Z1023,(R Z5753 u36 36),Z1023,Z1023⟩,⟨Z1927,Z7136,Z1927,Z1927⟩,Z2992,(R Z4250 u84 84)⟩⟩,⟨⟨⟨Z194,(R (R (R Z4928 u12 12) u76 76) u84 84),Z194,Z194⟩,⟨Z1306,Z6404,Z1306,Z1306⟩,⟨Z2338,Z7297,Z2338,Z2338⟩,(R u127 Z3249 127)⟩,⟨⟨Z502,(R Z5087 u86 86),Z502,Z502⟩,⟨Z1478,Z6753,Z1478,Z1478⟩,⟨(R u49 Z2551 49),Z7484,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3560⟩,⟨⟨(R u15 Z760 15),(R Z5354 u86 86),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7041,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2802 u86 86),Z7744,(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3875⟩,⟨⟨Z1075,(R Z6002 u104 104),Z1075,Z1075⟩,⟨(R u70 Z1969 70),Z7176,(R u70 Z1969 70),(R u70 Z1969 70)⟩,(R u127 Z3051 127),Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4366,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z1097 u6 6) u24 24),Z6104,(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨Z1981,(R Z7181 u104 104),Z1981,Z1981⟩,(R u127 Z3063 127)⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R (R (R Z4936 u12 12) u76 76) u84 84),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1317,Z6446,Z1317,Z1317⟩,⟨Z2344,Z7305,Z2344,Z2344⟩,(R u127 Z3254 127)⟩,⟨⟨(R Z510 u106 106),(R Z5104 u96 96),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1483,Z6758,Z1483,Z1483⟩,⟨(R u113 Z2572 113),Z7578,(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3594⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z5377 u36 36) u86 86),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1712,Z7049,Z1712,Z1712⟩,⟨(R u63 Z2814 63),(R Z7753 u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3927⟩⟩,⟨⟨⟨Z35,(R Z4506 u60 60),Z35,Z35⟩,⟨(R u88 Z1218 88),Z6156,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2083,Z7225,Z2083,Z2083⟩,(R u127 Z3153 127)⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R (R (R Z4973 u12 12) u43 43) u76 76),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨Z1335,(R Z6541 u104 104),Z1335,Z1335⟩,⟨Z2382,Z7353,Z2382,Z2382⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z656 79),(R (R Z5194 u84 84) u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1506,Z6784,Z1506,Z1506⟩,⟨(R u113 Z2636 113),Z7632,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩,⟨⟨Z888,(R (R Z5545 u36 36) u43 43),Z888,Z888⟩,⟨Z1809,Z7081,Z1809,Z1809⟩,⟨(R Z2883 u24 24),(R Z7822 u104 104),(R Z2883 u24 24),(R Z2883 u24 24)⟩,(R (R Z4090 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4734 u12 12) u76 76) u84 84),Z88,Z88⟩,⟨Z1265,Z6210,Z1265,Z1265⟩,⟨(R u42 Z2146 42),Z7246,(R u42 Z2146 42),(R u42 Z2146 42)⟩,Z3201⟩,⟨⟨Z349,(R (R (R Z5012 u12 12) u36 36) u76 76),Z349,Z349⟩,⟨Z1381,Z6622,Z1381,Z1381⟩,⟨(R u49 Z2510 49),Z7397,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3451⟩,⟨⟨(R u70 Z706 70),(R (R Z5260 u84 84) u96 96),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1522,Z6827,Z1522,Z1522⟩,⟨(R u49 Z2719 49),(R Z7669 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3696⟩,⟨⟨Z961,(R Z5663 u36 36),Z961,Z961⟩,⟨Z1900,Z7119,Z1900,Z1900⟩,(R u113 Z2943 113),Z4178⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4904 u12 12) u76 76) u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1295,Z6278,Z1295,Z1295⟩,⟨(R Z2238 u108 108),(R Z7276 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3224⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5054 u12 12) u60 60) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1442 u84 84) u96 96),Z6733,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R u113 Z2535 113),Z7445,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3517⟩,⟨⟨(R u79 Z744 79),(R Z5311 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6861,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2774,(R Z7705 u104 104),Z2774,Z2774⟩,Z3830⟩,⟨⟨Z1045,(R Z5763 u36 36),Z1045,Z1045⟩,⟨Z1936,(R Z7152 u104 104),Z1936,Z1936⟩,Z3006,(R Z4267 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4390,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,Z6120,Z1141,Z1141⟩,⟨Z2016,Z7190,Z2016,Z2016⟩,(R u116 Z3106 116)⟩,⟨⟨(R u65 Z237 65),(R (R (R (R Z4942 u12 12) u36 36) u76 76) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1321,Z6472,Z1321,Z1321⟩,⟨(R u48 (R u42 Z2349 42) 48),Z7331,(R u48 (R u42 Z2349 42) 48),(R u48 (R u42 Z2349 42) 48)⟩,(R u127 Z3259 127)⟩,⟨⟨(R u79 Z555 79),(R Z5125 u60 60),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,Z6764,Z1493,Z1493⟩,⟨(R u113 Z2576 113),Z7587,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z5391 u43 43) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1760 u106 106),Z7055,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 Z2837 127),Z7764,(R u127 Z2837 127),(R u127 Z2837 127)⟩,(R Z4042 u60 60)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4534 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z6170,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R Z2133 u106 106),Z7229,(R Z2133 u106 106),(R Z2133 u106 106)⟩,(R u127 Z3164 127)⟩,⟨⟨Z300,(R (R (R Z4980 u12 12) u76 76) u96 96),Z300,Z300⟩,⟨Z1340,Z6554,Z1340,Z1340⟩,⟨(R (R Z2395 u106 106) u112 112),Z7358,(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,Z3320⟩,⟨⟨(R u79 Z660 79),(R (R Z5205 u84 84) u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1510,Z6789,Z1510,Z1510⟩,⟨(R u116 Z2684 116),Z7639,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3651⟩,⟨⟨(R (R Z913 u84 84) u86 86),Z5563,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1817,(R Z7100 u104 104),Z1817,Z1817⟩,⟨(R u88 Z2889 88),Z7839,(R u88 Z2889 88),(R u88 Z2889 88)⟩,(R (R Z4110 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4768 u84 84) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1282,Z6226,Z1282,Z1282⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z7250 u104 104),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,Z3211⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R (R Z5018 u12 12) u36 36) u76 76),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨Z1390,(R Z6640 u104 104),Z1390,Z1390⟩,⟨(R u49 Z2518 49),Z7423,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3460⟩,⟨⟨(R u70 Z711 70),(R (R Z5274 u36 36) u84 84),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1536,Z6833,Z1536,Z1536⟩,⟨(R u113 Z2733 113),Z7676,(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3758⟩,⟨⟨(R Z967 u84 84),(R (R Z5708 u36 36) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1919,Z7126,Z1919,Z1919⟩,(R u113 Z2953 113),(R (R Z4210 u84 84) u96 96)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R (R (R Z4919 u12 12) u60 60) u76 76),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1299,Z6306,Z1299,Z1299⟩,⟨(R Z2316 u47 47),Z7282,(R Z2316 u47 47),(R Z2316 u47 47)⟩,Z3228⟩,⟨⟨(R u65 Z452 65),(R Z5065 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R Z6741 u104 104),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R u113 Z2540 113),Z7452,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3531⟩,⟨⟨(R u79 Z748 79),(R Z5328 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1628 u24 24),Z6872,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2778,(R Z7716 u104 104),Z2778,Z2778⟩,Z3848⟩,⟨⟨Z1063,(R Z5794 u60 60),Z1063,Z1063⟩,⟨Z1955,Z7159,Z1955,Z1955⟩,(R Z3015 u106 106),(R Z4278 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4450,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1156 88),Z6128,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2028 u104 104),Z7194,(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u116 Z3115 116)⟩,⟨⟨(R u70 Z277 70),(R (R (R Z4949 u12 12) u76 76) u86 86),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1326,Z6494,Z1326,Z1326⟩,⟨(R u42 Z2353 42),(R Z7336 u104 104),(R u42 Z2353 42),(R u42 Z2353 42)⟩,(R u63 Z3266 63)⟩,⟨⟨Z618,(R (R Z5138 u36 36) u96 96),Z618,Z618⟩,⟨Z1497,Z6771,Z1497,Z1497⟩,⟨(R u116 (R u113 Z2621 113) 116),Z7596,(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5438,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,(R Z7061 u104 104),Z1765,Z1765⟩,⟨(R u127 Z2847 127),Z7774,(R u127 Z2847 127),(R u127 Z2847 127)⟩,(R (R (R Z4058 u12 12) u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4578 u36 36),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1236,Z6186,Z1236,Z1236⟩,⟨(R u44 (R u42 Z2138 42) 44),Z7234,(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,Z3177⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4996 u12 12) u43 43) u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1355,Z6568,Z1355,Z1355⟩,⟨(R (R Z2400 u106 106) u112 112),Z7368,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,Z3352⟩,⟨⟨Z690,(R (R Z5225 u36 36) u84 84),Z690,Z690⟩,⟨Z1514,(R Z6811 u104 104),Z1514,Z1514⟩,⟨(R u116 (R Z2695 u84 84) 116),(R Z7645 u104 104),(R u116 (R Z2695 u84 84) 116),(R u116 (R Z2695 u84 84) 116)⟩,Z3671⟩,⟨⟨Z922,Z5597,Z922,Z922⟩,⟨(R u116 Z1860 116),Z7108,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u116 (R u88 Z2903 88) 116),(R Z4122 u84 84)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4789 u36 36) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1287,Z6242,Z1287,Z1287⟩,⟨(R u42 Z2154 42),Z7256,(R u42 Z2154 42),(R u42 Z2154 42)⟩,Z3216⟩,⟨⟨Z406,(R (R (R Z5023 u12 12) u43 43) u76 76),Z406,Z406⟩,⟨Z1395,Z6658,Z1395,Z1395⟩,⟨(R u113 Z2527 113),Z7430,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3489⟩,⟨⟨(R u70 Z715 70),(R Z5282 u84 84),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R Z1549 u96 96),Z6840,(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2744 113),Z7687,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3774⟩,⟨⟨Z978,(R (R (R Z5715 u36 36) u60 60) u96 96),Z978,Z978⟩,⟨Z1924,Z7131,Z1924,Z1924⟩,Z2961,(R Z4234 u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z4924 u12 12) u76 76) u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1303,(R Z6322 u104 104),Z1303,Z1303⟩,⟨Z2327,Z7294,Z2327,Z2327⟩,(R u63 Z3238 63)⟩,⟨⟨(R u42 Z478 42),(R Z5076 u86 86),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1465,Z6748,Z1465,Z1465⟩,⟨(R u49 Z2548 49),(R Z7470 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3542⟩,⟨⟨(R u79 Z753 79),(R (R Z5341 u86 86) u96 96),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6883,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2793,Z7729,Z2793,Z2793⟩,Z3868⟩,⟨⟨(R Z1071 u86 86),Z5970,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u70 Z1960 70),Z7172,(R u70 Z1960 70),(R u70 Z1960 70)⟩,(R u127 Z3045 127),(R Z4302 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4482,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 Z1162 88),(R Z6142 u104 104),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u48 Z2044 48),Z7215,(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R u63 Z3128 63)⟩,⟨⟨(R u70 Z288 70),(R (R (R Z4968 u12 12) u76 76) u96 96),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1330,Z6526,Z1330,Z1330⟩,⟨(R u48 (R u42 Z2360 42) 48),Z7343,(R u48 (R u42 Z2360 42) 48),(R u48 (R u42 Z2360 42) 48)⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z645 79),(R Z5149 u36 36),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1502,Z6780,Z1502,Z1502⟩,⟨(R u113 Z2632 113),(R Z7616 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3632⟩,⟨⟨Z875,(R Z5521 u96 96),Z875,Z875⟩,⟨Z1797,Z7070,Z1797,Z1797⟩,⟨Z2855,(R Z7801 u104 104),Z2855,Z2855⟩,(R (R Z4074 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4638,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1260,Z6193,Z1260,Z1260⟩,⟨(R u42 Z2142 42),Z7239,(R u42 Z2142 42),(R u42 Z2142 42)⟩,Z3196⟩,⟨⟨(R u79 Z341 79),(R (R (R (R Z5006 u12 12) u43 43) u76 76) u96 96),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1371,Z6600,Z1371,Z1371⟩,⟨(R u48 (R u44 Z2465 44) 48),(R Z7382 u104 104),(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,Z3359⟩,⟨⟨(R Z696 u6 6),(R (R Z5247 u84 84) u96 96),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1518,Z6819,Z1518,Z1518⟩,⟨(R u116 (R Z2699 u84 84) 116),Z7651,(R u116 (R Z2699 u84 84) 116),(R u116 (R Z2699 u84 84) 116)⟩,Z3686⟩,⟨⟨Z938,(R (R Z5615 u36 36) u60 60),Z938,Z938⟩,⟨Z1875,Z7114,Z1875,Z1875⟩,(R u49 Z2927 49),Z4142⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4823,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1291,Z6258,Z1291,Z1291⟩,⟨Z2230,Z7268,Z2230,Z2230⟩,Z3220⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5044 u12 12) u43 43) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1418 u12 12) u60 60),Z6696,(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨(R u113 Z2531 113),Z7436,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3496⟩,⟨⟨(R u15 Z726 15),(R Z5289 u84 84),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1553,Z6846,Z1553,Z1553⟩,⟨Z2767,Z7693,Z2767,Z2767⟩,Z3816⟩,⟨⟨Z1025,(R (R Z5755 u36 36) u43 43),Z1025,Z1025⟩,⟨Z1929,Z7143,Z1929,Z1929⟩,Z2995,(R Z4254 u86 86)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R (R Z4929 u12 12) u76 76) u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1307,Z6408,Z1307,Z1307⟩,⟨Z2339,Z7298,Z2339,Z2339⟩,(R u127 Z3250 127)⟩,⟨⟨(R Z506 u76 76),Z5089,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1479,Z6754,Z1479,Z1479⟩,⟨(R u116 (R u113 Z2568 113) 116),Z7567,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,Z3561⟩,⟨⟨(R u15 Z761 15),(R Z5358 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7042,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2803 u86 86),Z7746,(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3881⟩,⟨⟨Z1081,Z6006,Z1081,Z1081⟩,⟨(R u70 Z1970 70),Z7177,(R u70 Z1970 70),(R u70 Z1970 70)⟩,(R u127 Z3056 127),(R Z4326 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25067 ok25067)
