import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s36371 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 141304224719085) (lf 8117306057544056471560) (lf 90117)) (node (lf 86441664369572614215221262) (lf 113260637044760) (lf 9002857875967457067046) (lf 86441664369572614215221262)) (node (lf 33539064487979) (lf 113263388508184) (lf 33539064487979) (lf 33539064487979)) (node (lf 140752589668512) (lf 8855446081551400173658) (lf 140752589668512) (lf 140752589668512))) (node (node (lf 22541666230281) (lf 3318163) (lf 1044909887320686600) (lf 22541666230281)) (node (lf 1035927981061849222) (lf 1135006073083625524) (lf 8707908135768241799218) (lf 1035927981061849222)) (node (lf 1728707) (lf 9298086840443081441308) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 81370236518420) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1140973581) (lf 3359035) (lf 9002749779680795328532) (lf 1140973581)) (node (lf 1974417) (lf 1117010368419266646) (lf 1098987168514900038) (lf 1974417)) (node (lf 131405532717199) (lf 1008918478394753070) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040911055) (lf 122607492595762) (lf 16040911055) (lf 16040911055))) (node (node (lf 84628054252200188107210772) (lf 3178869) (lf 9002812838871671652388) (lf 84628054252200188107210772)) (node (lf 134702591025301) (lf 927853683088670736) (lf 134702591025301) (lf 134702591025301)) (node (lf 51133398278219) (lf 8265123232001670463546) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130791) (lf 1004418179181199434) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1597575) (lf 1056879) (lf 765686708007419912) (lf 1597575)) (node (lf 2214830097) (lf 107212853215260) (lf 8707854085975643488294) (lf 2214830097)) (node (lf 9224227824150620029098) (lf 1117015860944044056) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892515) (lf 1004384089891045384) (lf 1892515) (lf 1892515))) (node (node (lf 2885804043) (lf 3277077) (lf 6789140486433576091660) (lf 2885804043)) (node (lf 1400875) (lf 112162669617210) (lf 1098979471933341752) (lf 1400875)) (node (lf 4765294601) (lf 837769590141796392) (lf 4765294601) (lf 4765294601)) (node (lf 7449960491) (lf 1004411579561197604) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422773267) (lf 3227973) (lf 801722103438393364) (lf 3422773267)) (node (lf 102816485367955) (lf 79167521751056) (lf 102816485367955) (lf 102816485367955)) (node (lf 1728595) (lf 1135006070465888308) (lf 1728595) (lf 1728595)) (node (lf 8255348851) (lf 1044940129259290680) (lf 8255348851) (lf 8255348851))) (node (node (lf 12550627467) (lf 3391869) (lf 90165859614756) (lf 12550627467)) (node (lf 65424633258023) (lf 8855446040869469945872) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 1008923970718318656) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 113643749955258445145505848) (lf 127556167467096) (lf 113643749955258445145505848) (lf 113643749955258445145505848)))) (node (node (node (lf 4630683653) (lf 2056383) (lf 828737102790721544) (lf 4630683653)) (node (lf 352291) (lf 4496818216) (lf 9002857878166480322602) (lf 352291)) (node (lf 11658900736126696767540) (lf 6862999529118679597084) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7852564517) (lf 1044940126038065160) (lf 7852564517) (lf 7852564517))) (node (node (lf 86321394720907) (lf 3490079) (lf 8560054939110678544396) (lf 86321394720907)) (node (lf 12684976293) (lf 123156241842240) (lf 909830484728037436) (lf 12684976293)) (node (lf 7047159817) (lf 131948912050216) (lf 7047159817) (lf 7047159817)) (node (lf 1639371844329750628) (lf 1004406082137194534) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 29139004465157) (lf 3490135) (lf 1062930883168206868) (lf 29139004465157)) (node (lf 64325524299827) (lf 702640711002193936) (lf 64325524299827) (lf 64325524299827)) (node (lf 16376365266) (lf 9298167918430513791028) (lf 16376365266) (lf 16376365266)) (node (lf 2007157) (lf 111063492804676) (lf 2007157) (lf 2007157))) (node (node (lf 85837127663780156267462668) (lf 102265520676922) (lf 6567806593440074252326) (lf 85837127663780156267462668)) (node (lf 9076653869361651826838) (lf 4295295000) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139103053766861) (lf 1135020369486250062) (lf 139103053766861) (lf 139103053766861)) (node (lf 8389615731) (lf 6124949611188743929864) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 79187223900077411688054791) (lf 8657838145) (lf 891787497708224520) (lf 79187223900077411688054791)) (node (lf 1026919682161262724) (lf 112161864310830) (lf 846774592386596914) (lf 1026919682161262724)) (node (lf 1564859) (lf 9297996768450533867548) (lf 1564859) (lf 1564859)) (node (lf 108203214782563847118569510) (lf 860277698713649172) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 3154239499) (lf 3326251) (lf 1044912086343778316) (lf 3154239499)) (node (lf 61026049810471) (lf 131955086876784) (lf 111056580591684) (lf 61026049810471)) (node (lf 8634058123378647646346) (lf 1080983764853276712) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980484301) (lf 93464864260138) (lf 16980484301) (lf 16980484301))) (node (node (lf 3691175955) (lf 3309923) (lf 747687704002871332) (lf 3691175955)) (node (lf 93091568025198314593222676) (lf 7896017190651223769104) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1108007568553951430) (lf 8855364996966898057270) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712114405) (lf 129749620613188) (lf 16712114405) (lf 16712114405))) (node (node (lf 6936696433977169445004) (lf 963859940119330832) (lf 8707664934791293583398) (lf 6936696433977169445004)) (node (lf 31339638497305) (lf 100059853537304) (lf 31339638497305) (lf 31339638497305)) (node (lf 778331) (lf 8265105228598277226574) (lf 778331) (lf 778331)) (node (lf 2072701) (lf 6789068426640514777096) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 155655) (lf 141304224522429) (lf 6272640657369000624136) (lf 155655)) (node (lf 1564833) (lf 123158389325848) (lf 1044926379994939430) (lf 1564833)) (node (lf 94902964506261946789871642) (lf 131955086458904) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 942183) (lf 9298239996915272777818) (lf 942183) (lf 942183))) (node (node (lf 79790579942186610048679940) (lf 3211529) (lf 8707854069482969071624) (lf 79790579942186610048679940)) (node (lf 57727112241189) (lf 112162401181750) (lf 7453331383668640809016) (lf 57727112241189)) (node (lf 47834057990151) (lf 8855419025868775440412) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 1099000914557960212) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9731956877) (lf 3506491) (lf 747678906567671828) (lf 9731956877)) (node (lf 32439150206995) (lf 1008926176385433690) (lf 8707908158857985982556) (lf 32439150206995)) (node (lf 1071978770998018190) (lf 819754092523339828) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1974385) (lf 1099000916571226162) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 3342709) (lf 8117396144929766834212) (lf 1269787)) (node (lf 134702322458773) (lf 1080976070419546128) (lf 134702322458773) (lf 134702322458773)) (node (lf 104576584825608357357895706) (lf 9298276008120105762874) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577880247) (lf 1004423676739420234) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 1335443) (lf 974959) (lf 8560054936911655288840) (lf 1335443)) (node (lf 4362346521) (lf 963859940924637212) (lf 9003074048749571244070) (lf 4362346521)) (node (lf 1548349) (lf 837755296490520604) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 846751503112175624) (lf 1990851) (lf 1990851))) (node (node (lf 10403029131) (lf 3424537) (lf 6567788564747913576460) (lf 10403029131)) (node (lf 10994736881380318601250) (lf 1008908582051905594) (lf 1062950674377670712) (lf 10994736881380318601250)) (node (lf 7047159879) (lf 1008906378532012072) (lf 7047159879) (lf 7047159879)) (node (lf 16846266603) (lf 1004418176631062564) (lf 16846266603) (lf 16846266603))) (node (node (lf 10403094675) (lf 3162443) (lf 6936804515414115024916) (lf 10403094675)) (node (lf 6863008549520194945170) (lf 837748699420622864) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12470512451469747699730) (lf 1080976072835465268) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8255332403) (lf 1099000916973879352) (lf 8255332403) (lf 8255332403))) (node (node (lf 1286173) (lf 3359103) (lf 891802892078989348) (lf 1286173)) (node (lf 93696104730989123407855638) (lf 9298275985030361579536) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057755) (lf 1117012562409111616) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905775456441) (lf 129749620613208) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 11074084997) (lf 1958111) (lf 8117396129536604045320) (lf 11074084997)) (node (lf 1400995) (lf 119857706909736) (lf 1062942977796112426) (lf 1400995)) (node (lf 12685107357) (lf 8855247889082935050268) (lf 12685107357) (lf 12685107357)) (node (lf 15638241445) (lf 860277698176778252) (lf 15638241445) (lf 15638241445))) (node (node (lf 9731940485) (lf 3227941) (lf 828739301813977100) (lf 9731940485)) (node (lf 15906201741) (lf 136350381572160) (lf 1044938474623008828) (lf 15906201741)) (node (lf 12175328513094792527882) (lf 117661435084840) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 1004411579695415334) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 99516339626131) (lf 3473755) (lf 1062930883168370708) (lf 99516339626131)) (node (lf 33538930286629) (lf 837748699420753936) (lf 33538930286629) (lf 33538930286629)) (node (lf 134155184259220) (lf 837769590544482358) (lf 134155184259220) (lf 134155184259220)) (node (lf 112434676557187077582389300) (lf 115455096930372) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 121506572230805) (lf 89619861536784) (lf 7453250308979743342630) (lf 121506572230805)) (node (lf 31339772813353) (lf 123151745089560) (lf 31339772813353) (lf 31339772813353)) (node (lf 16980386013) (lf 1117010369023246422) (lf 16980386013) (lf 16980386013)) (node (lf 8255332411) (lf 630578719186059272) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 13355786375) (lf 17249018097) (lf 990866690986770440) (lf 13355786375)) (node (lf 56628003282983) (lf 981880387217866798) (lf 9002857882564526833714) (lf 56628003282983)) (node (lf 70922862567481) (lf 1116978477548437532) (lf 70922862567481) (lf 70922862567481)) (node (lf 15638257831) (lf 860285395295158292) (lf 15638257831) (lf 15638257831))) (node (node (lf 5301985295) (lf 3506479) (lf 1098955282677694476) (lf 5301985295)) (node (lf 11142328850567594852366) (lf 138552156643452) (lf 120952453791812) (lf 11142328850567594852366)) (node (lf 130305886871693) (lf 1117015860944044072) (lf 130305886871693) (lf 130305886871693)) (node (lf 7584211047) (lf 105014769680426) (lf 7584211047) (lf 7584211047))) (node (node (lf 14429642899) (lf 3178861) (lf 9002758795676143108132) (lf 14429642899)) (node (lf 134702591025331) (lf 9150395787665754980368) (lf 134702591025331) (lf 134702591025331)) (node (lf 9076798001593970114710) (lf 112162668806202) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 134155384815684) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 8117414155484147122316) (lf 1134996725959720976) (lf 828753596807315494) (lf 8117414155484147122316)) (node (lf 66524816023593) (lf 1116992771199516696) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827035) (lf 8265123242996786741326) (lf 1827035) (lf 1827035)) (node (lf 68727329366109) (lf 8117233999950018412552) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1106053) (lf 139104127525053) (lf 747672310840082440) (lf 1106053)) (node (lf 1826971) (lf 138549404860440) (lf 8117477210822571278374) (lf 1826971)) (node (lf 103916399648923) (lf 1008919572671741976) (lf 103916399648923) (lf 103916399648923)) (node (lf 1892581) (lf 9298276037806919712880) (lf 1892581) (lf 1892581))) (node (node (lf 9195012228) (lf 3260685) (lf 9003074032256896827400) (lf 9195012228)) (node (lf 31338833158153) (lf 1008906383028650038) (lf 8560136028093227171896) (lf 31338833158153)) (node (lf 1035945575865442498) (lf 9298239962830412316700) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 131957033582820) (lf 1004400584444756004) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 10805715081) (lf 3375425) (lf 8707610881700160389140) (lf 10805715081)) (node (lf 92484965266054652776169490) (lf 1117015863829921888) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 647185) (lf 837768491032854580) (lf 647185) (lf 647185)) (node (lf 16175194349) (lf 891817741928415288) (lf 16175194349) (lf 16175194349))) (node (node (lf 6107144219) (lf 3424633) (lf 846766894463025188) (lf 6107144219)) (node (lf 9002839869819446395028) (lf 8265069165716397735952) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733439131) (lf 123158993305664) (lf 121510733439131) (lf 121510733439131)) (node (lf 2039929) (lf 115455096979538) (lf 2039929) (lf 2039929)))) (node (node (node (lf 872488965) (lf 2105595) (lf 6936777487219280986120) (lf 872488965)) (node (lf 6510092321) (lf 1080953531236483100) (lf 6936804527508742930474) (lf 6510092321)) (node (lf 33539064504349) (lf 1008892084880736284) (lf 33539064504349) (lf 33539064504349)) (node (lf 7315726437) (lf 891817738707189768) (lf 7315726437) (lf 7315726437))) (node (node (lf 11476885643) (lf 3391773) (lf 7453232280287582666764) (lf 11476885643)) (node (lf 11745452171) (lf 13691543616) (lf 9003056044246666379320) (lf 11745452171)) (node (lf 860229) (lf 102258876825640) (lf 860229) (lf 860229)) (node (lf 16040943787) (lf 990896932388569124) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161207443) (lf 3342667) (lf 846758098370002964) (lf 14161207443)) (node (lf 8929061901273685835922) (lf 963849490866044944) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14430134419) (lf 8855364995867386429492) (lf 14430134419) (lf 14430134419)) (node (lf 16443662547) (lf 1004411581171810364) (lf 16443662547) (lf 16443662547))) (node (node (lf 33537050976269) (lf 3506559) (lf 1044925280483475492) (lf 33537050976269)) (node (lf 135802102669491) (lf 112160655245336) (lf 135802102669491) (lf 135802102669491)) (node (lf 1567320846489067610) (lf 1117024657037197376) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 141303956185273) (lf 134155384815704) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 738671712145571973) (lf 8658067569) (lf 846751501300236296) (lf 738671712145571973)) (node (lf 55528894308389) (lf 131954482479144) (lf 8707908131370195288106) (lf 55528894308389)) (node (lf 139100905971869) (lf 819740898383806492) (lf 139100905971869) (lf 139100905971869)) (node (lf 1099008067021611172) (lf 860290892316508172) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 10537246853) (lf 3162407) (lf 846753700323491852) (lf 10537246853)) (node (lf 1548429) (lf 113263389204558) (lf 8707854098070271393852) (lf 1548429)) (node (lf 113813212455051) (lf 136353133035560) (lf 113813212455051) (lf 113813212455051)) (node (lf 15906726093) (lf 122606687289382) (lf 15906726093) (lf 15906726093))) (node (node (lf 10537312389) (lf 3318163) (lf 9003074038853966594068) (lf 10537312389)) (node (lf 64325255864357) (lf 963849490866176016) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587159) (lf 1008906378532094006) (lf 48934106587159) (lf 48934106587159)) (node (lf 16712114419) (lf 14965997636) (lf 16712114419) (lf 16712114419))) (node (node (lf 103914654638229) (lf 810737552788455440) (lf 9002776811174164250662) (lf 103914654638229)) (node (lf 35737953558553) (lf 112161863352344) (lf 35737953558553) (lf 35737953558553)) (node (lf 139103322218653) (lf 1117012568046501978) (lf 139103322218653) (lf 139103322218653)) (node (lf 16980599003) (lf 8117197971152999383048) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 13355901063) (lf 3162371) (lf 891787498916200456) (lf 13355901063)) (node (lf 56628540137479) (lf 1135002774548742190) (lf 1044932977064706098) (lf 56628540137479)) (node (lf 11806492703664705601568) (lf 981896879422521372) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 1004406080929234964) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892722831) (lf 3277107) (lf 6272631656766815633428) (lf 13892722831)) (node (lf 16040452267) (lf 1080977171206242382) (lf 1044956066809086020) (lf 16040452267)) (node (lf 1062970472097464460) (lf 1135043453861691432) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449927727) (lf 860290894866645042) (lf 7449927727) (lf 7449927727))) (node (node (lf 963870385950048390) (lf 3342701) (lf 8560054952304818077732) (lf 963870385950048390)) (node (lf 99517816152213) (lf 9297996761853464100880) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901719) (lf 1135009369000771642) (lf 8120901719) (lf 8120901719)) (node (lf 2023543) (lf 108858027212870) (lf 2023543) (lf 2023543))) (node (node (lf 270351) (lf 98966985670680) (lf 9002839861568947552294) (lf 270351)) (node (lf 94300641436780481776877608) (lf 1135009369000722456) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 6510321753) (lf 9298239990318203011150) (lf 6510321753) (lf 6510321753)) (node (lf 114852675792889672658419804) (lf 6125057697579801018376) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 1597573) (lf 9445872513899808129212) (lf 9002758780282980319240) (lf 1597573)) (node (lf 1826959) (lf 810737553593761820) (lf 1044926379995103270) (lf 1826959)) (node (lf 138001260109995) (lf 1135024762163740696) (lf 138001260109995) (lf 138001260109995)) (node (lf 1876131) (lf 12818571332) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3457297) (lf 6567707499954620760076) (lf 1006739467)) (node (lf 10920724715757726105608) (lf 1116999922186387510) (lf 101160975892536) (lf 10920724715757726105608)) (node (lf 8486466157489704943750) (lf 98960341893160) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925227) (lf 105014366863396) (lf 1925227) (lf 1925227))) (node (node (lf 3422724115) (lf 3506497) (lf 9002776801278559600660) (lf 3422724115)) (node (lf 92487031319406406267060242) (lf 1135039058432458864) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 925793) (lf 112162266153012) (lf 925793) (lf 925793)) (node (lf 17248952557) (lf 1004418177973239864) (lf 17248952557) (lf 17248952557))) (node (node (lf 10537361547) (lf 3539321) (lf 8560136017098110894116) (lf 10537361547)) (node (lf 31339772796967) (lf 8265105194513416765456) (lf 31339772796967) (lf 31339772796967)) (node (lf 120410684874907) (lf 963883575726948416) (lf 120410684874907) (lf 120410684874907)) (node (lf 66527500640313) (lf 1098993770618060882) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1409392645) (lf 2105535) (lf 8560090965708674318344) (lf 1409392645)) (node (lf 123156108116112) (lf 98966985670696) (lf 7453331375972059414570) (lf 123156108116112)) (node (lf 68723839311925) (lf 6862972507520915324956) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852630117) (lf 105012487979016) (lf 7852630117) (lf 7852630117))) (node (node (lf 1155085) (lf 3359007) (lf 9002758782482003574796) (lf 1155085)) (node (lf 1400997) (lf 117658683621440) (lf 1062952873400762428) (lf 1400997)) (node (lf 7046995977) (lf 1135009369000722472) (lf 7046995977) (lf 7046995977)) (node (lf 9224444023324234301610) (lf 1098983323445657636) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7748434236364146507923) (lf 3277139) (lf 9002857866071852417044) (lf 7748434236364146507923)) (node (lf 31339638579221) (lf 1116971880478343184) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443482323) (lf 8855419039062914973748) (lf 16443482323) (lf 16443482323)) (node (lf 16846315731) (lf 1004423675799896124) (lf 16846315731) (lf 16846315731))) (node (node (lf 85835946946058649289785356) (lf 10939293736) (lf 9003001990056021557284) (lf 85835946946058649289785356)) (node (lf 135801968418983) (lf 1134992876326060056) (lf 135801968418983) (lf 135801968418983)) (node (lf 123709890977949) (lf 981897982155374670) (lf 123709890977949) (lf 123709890977949)) (node (lf 1121531563521933496) (lf 1099008064269221996) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 2617368583) (lf 8658034785) (lf 8117414143935113560072) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 819750800632234030) (lf 828760193877082162) (lf 88255274414891845003001860)) (node (lf 532543) (lf 7600896313666168111132) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 945860934504169484) (lf 7047274535) (lf 7047274535))) (node (node (lf 7526974222789667537028) (lf 3162411) (lf 8707709956493916209164) (lf 7526974222789667537028)) (node (lf 15906349197) (lf 119860458971226) (lf 108857557303364) (lf 15906349197)) (node (lf 120410416439435) (lf 1117005965339246632) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980517101) (lf 1004400584847409194) (lf 16980517101) (lf 16980517101))) (node (node (lf 1237015) (lf 3490145) (lf 6936723459416915230756) (lf 1237015)) (node (lf 64325524299797) (lf 1134986279256391696) (lf 64325524299797) (lf 64325524299797)) (node (lf 103367511432038939215052822) (lf 1008918478931623990) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443662517) (lf 127556167467076) (lf 16443662517) (lf 16443662517))) (node (node (lf 103914386137229) (lf 107212047908880) (lf 7453286337776762372134) (lf 103914386137229)) (node (lf 66524279136281) (lf 963869282075574296) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053652125) (lf 1135030265090900064) (lf 139103053652125) (lf 139103053652125)) (node (lf 16846250203) (lf 6051198663690790535176) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 22541129293831) (lf 3252619) (lf 909801897425715208) (lf 22541129293831)) (node (lf 127005875364007) (lf 112162266964020) (lf 8560181060790966075442) (lf 127005875364007)) (node (lf 614467) (lf 1135019266753396764) (lf 614467) (lf 614467)) (node (lf 62129454243881) (lf 1004411578487455764) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 13892706439) (lf 3424565) (lf 738671707312914452) (lf 13892706439)) (node (lf 131403384971431) (lf 1008923975214694486) (lf 1099008059235991620) (lf 131403384971431)) (node (lf 5302214727) (lf 112161863499822) (lf 5302214727) (lf 5302214727)) (node (lf 16175194319) (lf 1004411580500721714) (lf 16175194319) (lf 16175194319))) (node (node (lf 31337759285257) (lf 3441009) (lf 801730898189238308) (lf 31337759285257)) (node (lf 103916265447573) (lf 1008885487811166224) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510288921) (lf 1117004870257147962) (lf 6510288921) (lf 6510288921)) (node (lf 7986896951) (lf 1044943972181205062) (lf 7986896951) (lf 7986896951))) (node (node (lf 778267) (lf 10939269144) (lf 846767995316830246) (lf 778267)) (node (lf 136351858475188) (lf 123151745286168) (lf 136351858475188) (lf 136351858475188)) (node (lf 140752589668572) (lf 8855446079352376918102) (lf 140752589668572) (lf 140752589668572)) (node (lf 114852675792886373586534460) (lf 6936714436824497684488) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))))) (node (node (node (node (node (lf 155653) (lf 141304224719037) (lf 8560027915313891016712) (lf 155653)) (node (lf 1319067) (lf 117658683621400) (lf 945847186716393510) (lf 1319067)) (node (lf 32439015923739) (lf 117661435084824) (lf 32439015923739) (lf 32439015923739)) (node (lf 876645) (lf 9150593986731289870426) (lf 876645) (lf 876645))) (node (node (lf 1677860873) (lf 3326211) (lf 1062924286098604040) (lf 1677860873)) (node (lf 8486322024707295297670) (lf 837769597188259894) (lf 9003056040948131495986) (lf 8486322024707295297670)) (node (lf 1459221259480481796) (lf 8265105201110486532124) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7584161833) (lf 1004423673115541524) (lf 7584161833) (lf 7584161833))) (node (node (lf 1140957193) (lf 3391803) (lf 6272640663966070390804) (lf 1140957193)) (node (lf 16107552912) (lf 1135024764781297750) (lf 8707908146763358076998) (lf 16107552912)) (node (lf 1071978770998051014) (lf 8265123225404600696878) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911023) (lf 1004423675128807474) (lf 16040911023) (lf 16040911023))) (node (node (lf 84628054252196339615170568) (lf 3228021) (lf 6936804524210208047140) (lf 84628054252196339615170568)) (node (lf 103915996881045) (lf 963882480107700240) (lf 103915996881045) (lf 103915996881045)) (node (lf 67626072694859) (lf 9298167921729048674362) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130775) (lf 111063492919370) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1204363) (lf 1056863) (lf 7305676339897124077576) (lf 1204363)) (node (lf 4362346525) (lf 112161126055964) (lf 9003001991155533185062) (lf 4362346525)) (node (lf 9224227824150620029082) (lf 1135030259721961496) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 1004393985495842824) (lf 1990891) (lf 1990891))) (node (node (lf 5033287691) (lf 3293461) (lf 738667309266403340) (lf 5033287691)) (node (lf 32438747488267) (lf 927843788759089210) (lf 891813887195267128) (lf 32438747488267)) (node (lf 729159) (lf 100059853537320) (lf 729159) (lf 729159)) (node (lf 8255266859) (lf 909832139095752740) (lf 8255266859) (lf 8255266859))) (node (node (lf 5570256915) (lf 3260741) (lf 8560090972305744085012) (lf 5570256915)) (node (lf 133603213615283) (lf 783705503086870544) (lf 133603213615283) (lf 133603213615283)) (node (lf 50033618214931) (lf 927853685504589876) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 1044936275599810616) (lf 7852679251) (lf 7852679251))) (node (node (lf 14698111115) (lf 3416479) (lf 1044925280483311652) (lf 14698111115)) (node (lf 65424633258007) (lf 9150593946049359642640) (lf 65424633258007) (lf 65424633258007)) (node (lf 9224371956933029609626) (lf 1080981565829988416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 113643749955257345633878072) (lf 127550328922200) (lf 113643749955257345633878072) (lf 113643749955257345633878072)))) (node (node (node (lf 4630814725) (lf 2023663) (lf 7305739390291907379208) (lf 4630814725)) (node (lf 417827) (lf 13691543592) (lf 891806189405896746) (lf 417827)) (node (lf 11658900734477227950108) (lf 810733699129049116) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 6778560549) (lf 1044957718224109576) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731940491) (lf 3522847) (lf 6936777489418304241676) (lf 9731940491)) (node (lf 11476967565) (lf 123158389325888) (lf 8117477222917199183932) (lf 11476967565)) (node (lf 1663051) (lf 136347495432232) (lf 1663051) (lf 1663051)) (node (lf 1639378441600868458) (lf 105014501081126) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 83417800140907063963435012) (lf 3539287) (lf 1098959680724041748) (lf 83417800140907063963435012)) (node (lf 29140480991253) (lf 918820095554453520) (lf 29140480991253) (lf 29140480991253)) (node (lf 14765670548) (lf 9150666023434607001652) (lf 14765670548) (lf 14765670548)) (node (lf 68727597867061) (lf 111057050353732) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85837127663781805736230924) (lf 10939293760) (lf 6789167522324991524902) (lf 85837127663781805736230924)) (node (lf 9076653868811560468630) (lf 13690535960) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733389981) (lf 981902380201885782) (lf 121510733389981) (lf 121510733389981)) (node (lf 8389615723) (lf 6567671468958578475016) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 9597689991) (lf 17249050873) (lf 909801896486141960) (lf 9597689991)) (node (lf 1368103) (lf 112163273687086) (lf 8117414167024857743410) (lf 1368103)) (node (lf 1564855) (lf 112160655540252) (lf 1564855) (lf 1564855)) (node (lf 16040927463) (lf 1004392886789505044) (lf 16040927463) (lf 16040927463))) (node (node (lf 5301723147) (lf 3359023) (lf 1062926485121695756) (lf 5301723147)) (node (lf 61026049810447) (lf 131955087138928) (lf 1044946171204288580) (lf 61026049810447)) (node (lf 8634058124478159274122) (lf 1117012562409111592) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 9298240007368016167116) (lf 122606955561002) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 5838659591) (lf 3342691) (lf 8117315080136474017828) (lf 5838659591)) (node (lf 103916265447603) (lf 8043591143241168617488) (lf 103916265447603) (lf 103916265447603)) (node (lf 999917328870719638) (lf 8265123229802647207990) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905641205941) (lf 129757338239044) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 8117288054694580748428) (lf 1008895936393117712) (lf 9002812839971183280166) (lf 8117288054694580748428)) (node (lf 66524279119913) (lf 112162400288792) (lf 66524279119913) (lf 66524279119913)) (node (lf 778327) (lf 8855401038958056620110) (lf 778327) (lf 778327)) (node (lf 68727732084845) (lf 6936642379230459625480) (lf 68727732084845) (lf 68727732084845))))) (node (node (node (node (lf 155659) (lf 139104664527069) (lf 6789149491433807593480) (lf 155659)) (node (lf 1269911) (lf 131952334995480) (lf 1062940778772856870) (lf 1269911)) (node (lf 94905178124558541550665754) (lf 136353133035544) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 942187) (lf 9150666047623862812768) (lf 942187) (lf 942187))) (node (node (lf 79174032212100) (lf 3293449) (lf 9003001974662858768392) (lf 79174032212100)) (node (lf 31338833174537) (lf 112163273752630) (lf 7748479288848530505784) (lf 31338833174537)) (node (lf 56630687883271) (lf 8855446047466539712540) (lf 56630687883271) (lf 56630687883271)) (node (lf 136905372803301) (lf 1004393987374891044) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 9731956873) (lf 3522875) (lf 7748380189865518874644) (lf 9731956873)) (node (lf 63225878454323) (lf 1080983768276009050) (lf 9003074085033454960744) (lf 63225878454323)) (node (lf 8781650092016033906830) (lf 918834391621746740) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584194665) (lf 860290895269298232) (lf 7584194665) (lf 7584194665))) (node (node (lf 1946378259) (lf 3252619) (lf 8560118002699601379364) (lf 1946378259)) (node (lf 6936804533563976614036) (lf 1117004867438575632) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 104576584825607806998102042) (lf 113263388508224) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781975) (lf 1062972121162809418) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1597587) (lf 974943) (lf 8707628889501600137224) (lf 1597587)) (node (lf 6509830169) (lf 963877533110681628) (lf 6936777505910978658346) (lf 6509830169)) (node (lf 35738222026805) (lf 85766202261532) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990819) (lf 105012487815176) (lf 1990819) (lf 1990819))) (node (node (lf 11476770955) (lf 3490073) (lf 6789149493632830849036) (lf 11476770955)) (node (lf 10994736874783047434250) (lf 1080966176089964602) (lf 1098979471933505592) (lf 10994736874783047434250)) (node (lf 5973270537) (lf 1080963973643681832) (lf 5973270537) (lf 5973270537)) (node (lf 15906726091) (lf 105014367027236) (lf 15906726091) (lf 15906726091))) (node (node (lf 12013707411) (lf 3244363) (lf 828743699860488212) (lf 12013707411)) (node (lf 8929061901273753084066) (lf 79169132363792) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 12470512453668770955282) (lf 1117004869854494772) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 7718199347) (lf 105015977476156) (lf 7718199347) (lf 7718199347))) (node (node (lf 15944730714125) (lf 3383707) (lf 8560181053094384680996) (lf 15944730714125)) (node (lf 93696104730989123407757334) (lf 819740897712504856) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 53332555816989) (lf 1080987063388209216) (lf 53332555816989) (lf 53332555816989)) (node (lf 141303956283625) (lf 129757338239064) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 10000375941) (lf 1958079) (lf 8560117987306438590472) (lf 10000375941)) (node (lf 1466531) (lf 123156241842216) (lf 1098971775351947306) (lf 1466531)) (node (lf 16980091067) (lf 9150395794262824747036) (lf 16980091067) (lf 16980091067)) (node (lf 16443613413) (lf 1004393985764278284) (lf 16443613413) (lf 16443613413))) (node (node (lf 10537279629) (lf 3260709) (lf 828739303156154380) (lf 10537279629)) (node (lf 1548453) (lf 136352529055808) (lf 1062952873400926268) (lf 1548453)) (node (lf 12175328519691862294538) (lf 119860458373160) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 132507057873101) (lf 1004413778718703654) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10537312403) (lf 3490139) (lf 1098959680724205588) (lf 10537312403)) (node (lf 33538930286613) (lf 79169132494864) (lf 33538930286613) (lf 33538930286613)) (node (lf 16376365204) (lf 918836590779252790) (lf 16376365204) (lf 16376365204)) (node (lf 13724918087124272316468) (lf 122609640030276) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 121506572230797) (lf 734172510832263184) (lf 8117333095634495160358) (lf 121506572230797)) (node (lf 31339772813337) (lf 131948911853592) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101304989) (lf 1135024767532761174) (lf 15101304989) (lf 15101304989)) (node (lf 8255135803) (lf 7453115184498247565320) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 11208351879) (lf 17249018081) (lf 1044909887320522760) (lf 11208351879)) (node (lf 30239724199943) (lf 1008901984982138926) (lf 891810587452407858) (lf 30239724199943)) (node (lf 11806208975238779568160) (lf 1134992876326354972) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 1004400583371014164) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731956875) (lf 3522863) (lf 8560280119092047478796) (lf 9731956875)) (node (lf 11142328850567594819598) (lf 138552156905596) (lf 127550328864836) (lf 11142328850567594819598)) (node (lf 129757137707210) (lf 1135030259721961512) (lf 129757137707210) (lf 129757137707210)) (node (lf 7584211023) (lf 122606955724842) (lf 7584211023) (lf 7584211023))) (node (node (lf 12282159239) (lf 3244397) (lf 6567806592340562624548) (lf 12282159239)) (node (lf 103915996995749) (lf 9297969740255699828752) (lf 103915996995749) (lf 103915996995749)) (node (lf 6510288983) (lf 1008908577555349562) (lf 6510288983) (lf 6510288983)) (node (lf 16980549813) (lf 1004413780866187334) (lf 16980549813) (lf 16980549813))) (node (node (lf 8117414157133615890572) (lf 89620666875928) (lf 8117396146029278461990) (lf 8117414157133615890572)) (node (lf 66524816023577) (lf 1135007169977434136) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827031) (lf 8855446074954330406990) (lf 1827031) (lf 1827031)) (node (lf 68727329366077) (lf 8559955857719852957704) (lf 68727329366077) (lf 68727329366077))))) (node (node (node (node (lf 1138821) (lf 9445872513900345131228) (lf 8117315064743311228936) (lf 1138821)) (node (lf 1237135) (lf 89620666974236) (lf 8707773021182350671910) (lf 1237135)) (node (lf 138001394393267) (lf 1080977167783411736) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925349) (lf 105012756471820) (lf 1925349) (lf 1925349))) (node (node (lf 9664798854) (lf 3293453) (lf 6051198665889813790732) (lf 9664798854)) (node (lf 57728185999397) (lf 1008913531129298998) (lf 8707709980683172020280) (lf 57728185999397)) (node (lf 963883583311200390) (lf 9298275991627431346204) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080093924) (lf 860288694903832612) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 720655664502898824) (lf 3408193) (lf 9002758786880050085908) (lf 720655664502898824)) (node (lf 92487031319406406334308386) (lf 1117015865977405536) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 7584096335) (lf 918836590645035060) (lf 7584096335) (lf 7584096335)) (node (lf 16175194345) (lf 1004411580903374904) (lf 16175194345) (lf 16175194345))) (node (node (lf 6107127827) (lf 3449251) (lf 7453331372673524531236) (lf 6107127827)) (node (lf 9002857884217955877012) (lf 8855364976076177129488) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 138003542139083) (lf 131955086458944) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528306077785) (lf 122609640079442) (lf 66528306077785) (lf 66528306077785)))) (node (node (node (lf 1409359877) (lf 2105591) (lf 801715505026449416) (lf 1409359877)) (node (lf 10805813393) (lf 1116982328255512604) (lf 828755794488393770) (lf 10805813393)) (node (lf 68723570860085) (lf 1080949679992406044) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852597349) (lf 1004411577682149384) (lf 7852597349) (lf 7852597349))) (node (node (lf 13624369291) (lf 3440925) (lf 747674509863337996) (lf 13624369291)) (node (lf 12550758539) (lf 13691805760) (lf 891816085010546748) (lf 12550758539)) (node (lf 565257) (lf 112162668757032) (lf 565257) (lf 565257)) (node (lf 16846250187) (lf 1044940127917113380) (lf 16846250187) (lf 16846250187))) (node (node (lf 12013756563) (lf 3359055) (lf 7305757411287486660628) (lf 12013756563)) (node (lf 1482805) (lf 981863889643962384) (lf 1482805) (lf 1482805)) (node (lf 16309248211) (lf 9150512901047276126260) (lf 16309248211) (lf 16309248211)) (node (lf 16443662515) (lf 1004413780195098684) (lf 16443662515) (lf 16443662515))) (node (node (lf 51129237020685) (lf 3539327) (lf 1062939679261392932) (lf 51129237020685)) (node (lf 101717107859607) (lf 963856087935844376) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305051) (lf 1135039055815114816) (lf 15101305051) (lf 15101305051)) (node (lf 1153058410315284712) (lf 1062972122370768988) (lf 1153058410315284712) (lf 1153058410315284712)))) (node (node (node (lf 1105927) (lf 8658067553) (lf 7305757404690416893960) (lf 1105927)) (node (lf 10773132748219717271556) (lf 138549404860456) (lf 9003056036550084984874) (lf 10773132748219717271556)) (node (lf 16980091037) (lf 918834390011133980) (lf 16980091037) (lf 16980091037)) (node (lf 1892455) (lf 105012756250636) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093893) (lf 3326247) (lf 846753701665669132) (lf 112710479093893)) (node (lf 1941693) (lf 113263389466702) (lf 9003002003250161090620) (lf 1941693)) (node (lf 129207314784459) (lf 138552156323880) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091621) (lf 1004423674323501094) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 12147990677) (lf 3375457) (lf 6272640672762163413028) (lf 12147990677)) (node (lf 64325255864341) (lf 1008885487810969616) (lf 64325255864341) (lf 64325255864341)) (node (lf 47834326425623) (lf 1080963973643763766) (lf 47834326425623) (lf 47834326425623)) (node (lf 136905641320629) (lf 120959097602116) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 121506840682645) (lf 819744752043212816) (lf 6789203551122010554406) (lf 121506840682645)) (node (lf 66524816023607) (lf 819754091852234776) (lf 66524816023607) (lf 66524816023607)) (node (lf 16980353229) (lf 1135026966556016730) (lf 16980353229) (lf 16980353229)) (node (lf 16980598971) (lf 8559919828922833928200) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 8560181037701221892104) (lf 13356032135)) (node (lf 88859811120682653817520134) (lf 819754099167117364) (lf 1062947375842623538) (lf 88859811120682653817520134)) (node (lf 11806492703664705568800) (lf 1008918477186793500) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 105013293121556) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745222795) (lf 3309875) (lf 6567779561946705330196) (lf 11745222795)) (node (lf 11745419407) (lf 1117005968225271886) (lf 1062970465587003460) (lf 11745419407)) (node (lf 1062970472097464460) (lf 9150395804158429397038) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449731119) (lf 1004406082942500914) (lf 7449731119) (lf 7449731119))) (node (node (lf 13745439023113) (lf 3285391) (lf 9002776810074652622884) (lf 13745439023113)) (node (lf 134702322573477) (lf 112159850233872) (lf 134702322573477) (lf 134702322573477)) (node (lf 5973401625) (lf 963882482926272570) (lf 5973401625) (lf 5973401625)) (node (lf 8121147495) (lf 122608834773062) (lf 8121147495) (lf 8121147495))) (node (node (lf 778273) (lf 100066497314840) (lf 846767993974652966) (lf 778273)) (node (lf 136901614297269) (lf 13690732568) (lf 136901614297269) (lf 136901614297269)) (node (lf 8657838173) (lf 8265123247394833252438) (lf 8657838173) (lf 8657838173)) (node (lf 114852675792889672658419772) (lf 6272631650169745866760) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 1138823) (lf 9335178535360133824700) (lf 6567806576947399835656) (lf 1138823)) (node (lf 8191210140627507527822) (lf 819744752848519196) (lf 1062940778773020710) (lf 8191210140627507527822)) (node (lf 138001260109979) (lf 1008926169741606936) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925351) (lf 12818571352) (lf 1925351) (lf 1925351))) (node (node (lf 1812045835) (lf 3490065) (lf 6789068428839538032652) (lf 1812045835)) (node (lf 10920940896786378440740) (lf 1135007172595253302) (lf 990893079265837112) (lf 10920940896786378440740)) (node (lf 581701) (lf 112162266054696) (lf 581701) (lf 581701)) (node (lf 7449976939) (lf 90166329376804) (lf 7449976939) (lf 7449976939))) (node (node (lf 5570207763) (lf 3522881) (lf 6789203541226405904404) (lf 5570207763)) (node (lf 102816619602099) (lf 1135043456478969976) (lf 102816619602099) (lf 102816619602099)) (node (lf 794641) (lf 1008905279020466228) (lf 794641) (lf 794641)) (node (lf 17248952553) (lf 105015709204536) (lf 17248952553) (lf 17248952553))) (node (node (lf 12550643867) (lf 3187075) (lf 8707709969688055742500) (lf 12550643867)) (node (lf 31339772698647) (lf 9150548910053085855760) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003407790235) (lf 1008919572671742016) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955258445950943288) (lf 1099000918718709842) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 2483134469) (lf 2056439) (lf 8707664918298619166728) (lf 2483134469)) (node (lf 1335331) (lf 100066497314856) (lf 8117414162626811232298) (lf 1335331)) (node (lf 68723839311901) (lf 918829991964557340) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 74773166751752) (lf 7315693637) (lf 7315693637))) (node (node (lf 9887580933094851559428) (lf 3408159) (lf 6936741460621285212172) (lf 9887580933094851559428)) (node (lf 1548459) (lf 117660831105088) (lf 1098981670956597308) (lf 1548459)) (node (lf 860249) (lf 13690732584) (lf 860249) (lf 860249)) (node (lf 1941613) (lf 1099000915631702052) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 3342675) (lf 891794094777991188) (lf 1220629)) (node (lf 64325255864371) (lf 1134986279256260624) (lf 64325255864371) (lf 64325255864371)) (node (lf 14832787605) (lf 9150566944242804670516) (lf 14832787605) (lf 14832787605)) (node (lf 16846315699) (lf 108864469516356) (lf 16846315699) (lf 16846315699))) (node (node (lf 85837127537679366701088780) (lf 95668450910254) (lf 8707908128071660404772) (lf 85837127537679366701088780)) (node (lf 7010591510958326464662) (lf 98959536488472) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853197) (lf 1008919579919646798) (lf 14832853197) (lf 14832853197)) (node (lf 1153058410315186360) (lf 1099008066416705644) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 2617434119) (lf 8658034753) (lf 8560136001704948105224) (lf 2617434119)) (node (lf 10773348927598900822020) (lf 837765199141748782) (lf 8560118010396182773810) (lf 10773348927598900822020)) (node (lf 516155) (lf 8264979100320919928860) (lf 516155) (lf 516155)) (node (lf 7449927719) (lf 105012756414476) (lf 7449927719) (lf 7449927719))) (node (node (lf 1140973575) (lf 3244331) (lf 9002857861673805905932) (lf 1140973575)) (node (lf 1062952877562298508) (lf 119860459233370) (lf 1044943972181000260) (lf 1062952877562298508)) (node (lf 8634058124478226456770) (lf 1008923970718318632) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16175177933) (lf 860288695306485802) (lf 16175177933) (lf 16175177933))) (node (node (lf 1677910023) (lf 3514795) (lf 747687702660694052) (lf 1677910023)) (node (lf 64324987297813) (lf 810727102059282448) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164807) (lf 1080976072969682998) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 127550328922180) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 121506572181645) (lf 112161125957648) (lf 801731999043043366) (lf 121506572181645)) (node (lf 35737953542185) (lf 1008905279020367896) (lf 35737953542185) (lf 35737953542185)) (node (lf 9298167940976811278492) (lf 1117024662674407536) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16846250171) (lf 6124985639985762959368) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 22541666164743) (lf 3260675) (lf 8560199052099731406856) (lf 22541666164743)) (node (lf 819750800901554310) (lf 927840490224205876) (lf 1044932977064869938) (lf 819750800901554310)) (node (lf 680003) (lf 7896134290838605381660) (lf 680003) (lf 680003)) (node (lf 66527500754985) (lf 1004413777510744084) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 13892968591) (lf 3359031) (lf 738671708655091732) (lf 13892968591)) (node (lf 8781505959233624260750) (lf 1008923977362178134) (lf 990900775847395398) (lf 8781505959233624260750)) (node (lf 100949364644899552838074382) (lf 1008901980485582894) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194287) (lf 1004413779524010034) (lf 16175194287) (lf 16175194287))) (node (node (lf 48929945329673) (lf 3457393) (lf 7305712384087305895972) (lf 48929945329673)) (node (lf 134702859493557) (lf 1080943082922835984) (lf 134702859493557) (lf 134702859493557)) (node (lf 66526963769369) (lf 1135019268766662714) (lf 66526963769369) (lf 66526963769369)) (node (lf 7986798647) (lf 1044957722384859206) (lf 7986798647) (lf 7986798647))) (node (node (lf 188431) (lf 13086752792) (lf 8117414160427787976742) (lf 188431)) (node (lf 16644513974) (lf 131948912050200) (lf 16644513974) (lf 16644513974)) (node (lf 123709958095008) (lf 9150593984532266614870) (lf 123709958095008) (lf 123709958095008)) (node (lf 139105067245805) (lf 738665110243147784) (lf 139105067245805) (lf 139105067245805)))))) (node (node (node (node (node (lf 286725) (lf 141304224653533) (lf 8707601867903835865096) (lf 286725)) (node (lf 1319063) (lf 117660831105048) (lf 91265371242534) (lf 1319063)) (node (lf 67623924949035) (lf 119860458373144) (lf 67623924949035) (lf 67623924949035)) (node (lf 942181) (lf 9298167939321234718810) (lf 942181) (lf 942181))) (node (node (lf 2751602697) (lf 3350935) (lf 1098953083654438920) (lf 2751602697)) (node (lf 31338833174565) (lf 100066497396790) (lf 9003074055346641010738) (lf 31338833174565)) (node (lf 1630279) (lf 8855401011470265925660) (lf 1630279) (lf 1630279)) (node (lf 8121032745) (lf 1062972117538930708) (lf 8121032745) (lf 8121032745))) (node (node (lf 2214731789) (lf 3440955) (lf 6567788569145960087572) (lf 2214731789)) (node (lf 1466419) (lf 1135024766928781398) (lf 8560280153176907939914) (lf 1466419)) (node (lf 999912930287337614) (lf 9298167915131978907694) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040714415) (lf 1062972119552196658) (lf 16040714415) (lf 16040714415))) (node (node (lf 84628054252200188107210760) (lf 3277173) (lf 828752495953510436) (lf 84628054252200188107210760)) (node (lf 134702859460773) (lf 981896878617214992) (lf 134702859460773) (lf 134702859460773)) (node (lf 50033349713947) (lf 9150666026733141884986) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130743) (lf 111057050468426) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335435) (lf 1007727) (lf 765686709349597192) (lf 1335435)) (node (lf 6509830173) (lf 112163273539612) (lf 8707908129171172032550) (lf 6509830173)) (node (lf 9224227824150619963546) (lf 1117024657037197336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 846751500964691976) (lf 1925315) (lf 1925315))) (node (node (lf 5033517067) (lf 3326229) (lf 8560027917512914272268) (lf 5033517067)) (node (lf 58827831894059) (lf 963872585778118714) (lf 8560181064089500958776) (lf 58827831894059)) (node (lf 860231) (lf 112162400288808) (lf 860231) (lf 860231)) (node (lf 7181262891) (lf 1004413778584485924) (lf 7181262891) (lf 7181262891))) (node (node (lf 5570453523) (lf 3293509) (lf 8707664924895688933396) (lf 5570453523)) (node (lf 102816619585683) (lf 810727101253746704) (lf 102816619585683) (lf 102816619585683)) (node (lf 12470512453668972421186) (lf 963882482523619380) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 7852679219) (lf 1062954527768805432) (lf 7852679219) (lf 7852679219))) (node (node (lf 14698373275) (lf 3506557) (lf 1062939679261229092) (lf 14698373275)) (node (lf 65424633159703) (lf 9298167898639304491024) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956382669815962) (lf 1117010363385823296) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554793) (lf 127558314950744) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 9463472261) (lf 2023647) (lf 7453313342881852227592) (lf 9463472261)) (node (lf 1351843) (lf 113260637044776) (lf 93464394498090) (lf 1351843)) (node (lf 12685107381) (lf 918833290499489820) (lf 12685107381) (lf 12685107381)) (node (lf 15906709733) (lf 1099000913752653832) (lf 15906709733) (lf 15906709733))) (node (node (lf 10537246859) (lf 3178789) (lf 801717704049704972) (lf 10537246859)) (node (lf 12684976269) (lf 131952334995520) (lf 8560199080687033729084) (lf 12684976269)) (node (lf 12175328519692063694914) (lf 138546787123240) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1639378441399517284) (lf 91265841004582) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10182836929063844724740) (lf 3359067) (lf 8707754996888236507156) (lf 10182836929063844724740)) (node (lf 64324987412517) (lf 9297861653864642740240) (lf 64324987412517) (lf 64324987412517)) (node (lf 134155184259220) (lf 9298239976024551850036) (lf 134155184259220) (lf 134155184259220)) (node (lf 68727329300533) (lf 122609103093828) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 86322065875085) (lf 13691543619) (lf 6936741474914936373286) (lf 86322065875085)) (node (lf 1515577) (lf 113254932480024) (lf 1515577) (lf 1515577)) (node (lf 139103053766813) (lf 1008923977966157910) (lf 139103053766813) (lf 139103053766813)) (node (lf 8389615707) (lf 6789032397843495747592) (lf 8389615707) (lf 8389615707)))) (node (node (node (lf 10134560903) (lf 17249050865) (lf 945830694041976840) (lf 10134560903)) (node (lf 30239724216359) (lf 927837191689322542) (lf 8560136024794692288562) (lf 30239724216359)) (node (lf 1564847) (lf 1008892084880932892) (lf 1564847) (lf 1564847)) (node (lf 16577798375) (lf 1004393986301149204) (lf 16577798375) (lf 16577798375))) (node (node (lf 3154239495) (lf 3408175) (lf 1098955282677530636) (lf 3154239495)) (node (lf 11142112669538808283150) (lf 136353133387896) (lf 1062960569982206020) (lf 11142112669538808283150)) (node (lf 130306960629963) (lf 1135026961187029032) (lf 130306960629963) (lf 130306960629963)) (node (lf 1957999) (lf 1004411579963850794) (lf 1957999) (lf 1957999))) (node (node (lf 5838921751) (lf 3539303) (lf 8560036937906308562980) (lf 5838921751)) (node (lf 101716973740197) (lf 8264952072126085890064) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108007568553951382) (lf 8855446061760190873654) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712114357) (lf 134153237332036) (lf 16712114357) (lf 16712114357))) (node (node (lf 8117414157133615939732) (lf 1080953530431176720) (lf 6936804525309719674918) (lf 8117414157133615939732)) (node (lf 66524279119897) (lf 1008906378532012056) (lf 66524279119897) (lf 66524279119897)) (node (lf 778319) (lf 9150548944137946316878) (lf 778319) (lf 778319)) (node (lf 70926889558125) (lf 666607516205088776) (lf 70926889558125) (lf 70926889558125))))) (node (node (node (node (lf 548883) (lf 139104664527037) (lf 6936723444023752441864) (lf 548883)) (node (lf 1269903) (lf 136350381572120) (lf 1098969576328691750) (lf 1269903)) (node (lf 94905178124558541550600218) (lf 138552156323864) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942147) (lf 9298240000213807661152) (lf 942147) (lf 942147))) (node (node (lf 79174032212100) (lf 3178765) (lf 8707908112678497615880) (lf 79174032212100)) (node (lf 57728185999399) (lf 927841589735833654) (lf 846777890921480248) (lf 57728185999399)) (node (lf 127008023109831) (lf 9298167905236374257692) (lf 127008023109831) (lf 127008023109831)) (node (lf 1117024664621465828) (lf 860280998322323492) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 9731940489) (lf 3277117) (lf 8117315071340380995604) (lf 9731940489)) (node (lf 32439284424723) (lf 1135026963804553306) (lf 32439284424723) (lf 32439284424723)) (node (lf 794703) (lf 9150404814656219037748) (lf 794703) (lf 794703)) (node (lf 13577380161132323242088) (lf 1004406083345154104) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1946378251) (lf 3375481) (lf 8707691955289546227748) (lf 1946378251)) (node (lf 9002857885867424759972) (lf 1135019265948090384) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510733439179) (lf 117661435084864) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 1099000918181838922) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 7158066364012550996100) (lf 909407) (lf 9002776794681489833992) (lf 7158066364012550996100)) (node (lf 4362346513) (lf 981874339434151964) (lf 801734196724121642) (lf 4362346513)) (node (lf 35738222026781) (lf 112160655343644) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 74773166587912) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624254603) (lf 3522841) (lf 6936723446222775697420) (lf 13624254603)) (node (lf 10994736881380117200906) (lf 1116994973108994106) (lf 8560280143281303289912) (lf 10994736881380117200906)) (node (lf 7047012361) (lf 1116992771199516712) (lf 7047012361) (lf 7047012361)) (node (lf 15906726059) (lf 90166329540644) (lf 15906726059) (lf 15906726059))) (node (node (lf 14161191059) (lf 3260747) (lf 828743701202665492) (lf 14161191059)) (node (lf 8929043885775664726162) (lf 112159849906192) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14698602707) (lf 1135019268364009524) (lf 14698602707) (lf 14698602707)) (node (lf 16577896691) (lf 103360468910140) (lf 16577896691) (lf 16577896691))) (node (node (lf 18143888187405) (lf 3408255) (lf 8707755005684329529380) (lf 18143888187405)) (node (lf 101717107957927) (lf 837755296490422296) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 1117015860944044096) (lf 68725718605853) (lf 68725718605853)) (node (lf 141303956283577) (lf 134153237332056) (lf 141303956283577) (lf 141303956283577)))) (node (node (node (lf 11074117765) (lf 9445859000902036996286) (lf 8707691939896383438856) (lf 11074117765)) (node (lf 1351717) (lf 123158389325864) (lf 8560181056392919564330) (lf 1351717)) (node (lf 12685058205) (lf 9297969746852769595420) (lf 12685058205) (lf 12685058205)) (node (lf 15906676901) (lf 860285394758287372) (lf 15906676901) (lf 15906676901))) (node (node (lf 112710479126669) (lf 3309861) (lf 8560117989505461846028) (lf 112710479126669)) (node (lf 1351821) (lf 138549404860480) (lf 1098981670956761148) (lf 1351821)) (node (lf 120410416455883) (lf 123158993305640) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175177963) (lf 1004418176765280294) (lf 16175177963) (lf 16175177963))) (node (node (lf 12147925139) (lf 3539291) (lf 8707908119275567382548) (lf 12147925139)) (node (lf 64325524332597) (lf 112159850037264) (lf 64325524332597) (lf 64325524332597)) (node (lf 1761367) (lf 9297996782744185028662) (lf 1761367) (lf 1761367)) (node (lf 13724936101522781798452) (lf 12818513988) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 121508719730843) (lf 89619861667856) (lf 8560054953404329705510) (lf 121508719730843)) (node (lf 66524279136309) (lf 136347495235608) (lf 66524279136309) (lf 66524279136309)) (node (lf 139103322218701) (lf 1008926176989413466) (lf 139103322218701) (lf 139103322218701)) (node (lf 16980599027) (lf 7748263089678137262088) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 13355835527) (lf 17248952545) (lf 1062924286098440200) (lf 13355835527)) (node (lf 56628540203047) (lf 1080959579020197934) (lf 909824986230325298) (lf 56628540203047)) (node (lf 11806492703664705601592) (lf 927853683893977116) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 860288693830090772) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731956871) (lf 3162419) (lf 9003056020057410568204) (lf 9731956871)) (node (lf 11745452199) (lf 963883580894396494) (lf 129749620555844) (lf 11745452199)) (node (lf 120960038027404) (lf 1117024657037197352) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584210991) (lf 1098983323848310826) (lf 7584210991) (lf 7584210991))) (node (node (lf 14429642887) (lf 3260781) (lf 6936741473815424745508) (lf 14429642887)) (node (lf 103915996995733) (lf 837748699823554576) (lf 103915996995733) (lf 103915996995733)) (node (lf 66526963769431) (lf 1080966172667019322) (lf 66526963769431) (lf 66526963769431)) (node (lf 16443547829) (lf 1004418178912763974) (lf 16443547829) (lf 16443547829))) (node (node (lf 270363) (lf 10939072536) (lf 8560118003799113007142) (lf 270363)) (node (lf 66524279021593) (lf 102258876825624) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827023) (lf 9298167932724164952142) (lf 1827023) (lf 1827023)) (node (lf 68727329235005) (lf 8707529810309797806088) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 1204357) (lf 9445872513900345131196) (lf 8560036922513145774088) (lf 1204357)) (node (lf 1564823) (lf 85766403588124) (lf 9002920926362240368678) (lf 1564823)) (node (lf 138001394393243) (lf 1008923970718318616) (lf 138001394393243) (lf 138001394393243)) (node (lf 1990885) (lf 122606552866852) (lf 1990885) (lf 1990885))) (node (node (lf 9664798852) (lf 3326221) (lf 6124985642184786214924) (lf 9664798852)) (node (lf 57727112224777) (lf 1080963977066709046) (lf 9002857885863061717048) (lf 57727112224777)) (node (lf 1035941177349128326) (lf 837765192095219752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880550) (lf 860290893927120932) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1204243) (lf 3440961) (lf 6567806583544469602324) (lf 1204243)) (node (lf 92487031301390908245950482) (lf 1135030262339436640) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510206993) (lf 9150422829054728552500) (lf 6510206993) (lf 6510206993)) (node (lf 141303419347177) (lf 1004413779926663224) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 6107389979) (lf 3473785) (lf 846766895805202468) (lf 6107389979)) (node (lf 9002857885867424645268) (lf 9150512881256066826256) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 121510733373595) (lf 136353133035584) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528306077753) (lf 1004423677276291154) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 2483101701) (lf 2105583) (lf 7305712368694143107080) (lf 2483101701)) (node (lf 15100813469) (lf 1134996726765027356) (lf 828755795830571050) (lf 15100813469)) (node (lf 68723570860061) (lf 1116978477548240924) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 1004413776705437704) (lf 7047258181) (lf 7047258181))) (node (node (lf 13624500363) (lf 3490077) (lf 8117315066942334484492) (lf 13624500363)) (node (lf 15772115115) (lf 113260637044800) (lf 103359999148092) (lf 15772115115)) (node (lf 7047159877) (lf 1008908577555300392) (lf 7047159877) (lf 7047159877)) (node (lf 16846250155) (lf 1062954526426628132) (lf 16846250155) (lf 16846250155))) (node (node (lf 14161240211) (lf 3490127) (lf 846758099712180244) (lf 14161240211)) (node (lf 33538930286643) (lf 1008885487810838544) (lf 33538930286643) (lf 33538930286643)) (node (lf 14698569875) (lf 8855401024664405458996) (lf 14698569875) (lf 14698569875)) (node (lf 16577880275) (lf 1004418178241675324) (lf 16577880275) (lf 16577880275))) (node (node (lf 51131384569877) (lf 89619861889040) (lf 1098968476817227812) (lf 51131384569877)) (node (lf 135802102669479) (lf 1008892084880637976) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709890977997) (lf 1135043453861691456) (lf 123709890977997) (lf 123709890977997)) (node (lf 9445854497302812360888) (lf 1062977068226936936) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 2617319431) (lf 8658067521) (lf 7453331357280361742344) (lf 2617319431)) (node (lf 10773348927599102173218) (lf 138546787147816) (lf 6936804531906789441586) (lf 10773348927599102173218)) (node (lf 1135011022429913244) (lf 837755296893321244) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 7986815079) (lf 76972189843468) (lf 7986815079) (lf 7986815079))) (node (node (lf 13758472325) (lf 3424553) (lf 8117414146134136815628) (lf 13758472325)) (node (lf 1941645) (lf 117661435715670) (lf 8707908141265799938108) (lf 1941645)) (node (lf 120410282221707) (lf 1008919572671741992) (lf 120410282221707) (lf 120410282221707)) (node (lf 16175177957) (lf 1062972118746890278) (lf 16175177957) (lf 16175177957))) (node (node (lf 12147925125) (lf 3408225) (lf 6567788577942053109796) (lf 12147925125)) (node (lf 33538661720085) (lf 1080943082922639376) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426780905495) (lf 1116992771199598646) (lf 65426780905495) (lf 65426780905495)) (node (lf 16980549875) (lf 120952655151172) (lf 16980549875) (lf 16980549875))) (node (node (lf 121506840682637) (lf 837759150552727568) (lf 6936777503711955402790) (lf 121506840682637)) (node (lf 31339772715033) (lf 98960341893144) (lf 31339772715033) (lf 31339772715033)) (node (lf 14832738461) (lf 1080987069562355808) (lf 14832738461) (lf 14832738461)) (node (lf 16846315739) (lf 8707493781512778776584) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 7305658333200028598407) (lf 3219847) (lf 8707754990291166740488) (lf 7305658333200028598407)) (node (lf 88859811120685952352403462) (lf 837768497676632116) (lf 1098976173398458418) (lf 88859811120685952352403462)) (node (lf 565315) (lf 1080976071224852508) (lf 565315) (lf 565315)) (node (lf 9076870068535266164902) (lf 81370236354580) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892706443) (lf 3326259) (lf 6789140490831622602772) (lf 13892706443)) (node (lf 16040452263) (lf 1135020366734786638) (lf 1062977062656868420) (lf 16040452263)) (node (lf 129757137707148) (lf 6863008546213539004462) (lf 129757137707148) (lf 129757137707148)) (node (lf 16175194347) (lf 105015306387506) (lf 16175194347) (lf 16175194347))) (node (node (lf 48929945346057) (lf 3375473) (lf 6789203550022498926628) (lf 48929945346057)) (node (lf 134702322573461) (lf 927820693310537744) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882073) (lf 1008918479200059450) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147479) (lf 1004423676470984774) (lf 8121147479) (lf 8121147479))) (node (node (lf 221207) (lf 107214597963800) (lf 7453331373773036159014) (lf 221207)) (node (lf 12416630964) (lf 113254932676632) (lf 12416630964) (lf 12416630964)) (node (lf 6510321697) (lf 8855419057754612645974) (lf 6510321697) (lf 6510321697)) (node (lf 114852675792889672658288700) (lf 6567779555349635563528) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1204359) (lf 9445872510601273245884) (lf 6789167505832317108232) (lf 1204359)) (node (lf 1318945) (lf 837759151358033948) (lf 1098969576328855590) (lf 1318945)) (node (lf 138001260044443) (lf 1117012562409111576) (lf 138001260044443) (lf 138001260044443)) (node (lf 1990887) (lf 860264503768612872) (lf 1990887) (lf 1990887))) (node (node (lf 2885787659) (lf 3178773) (lf 666609715228344332) (lf 2885787659)) (node (lf 10920940896786378440712) (lf 102265520652346) (lf 1044936275599589432) (lf 10920940896786378440712)) (node (lf 5973270597) (lf 1008905279020367912) (lf 5973270597) (lf 5973270597)) (node (lf 7315742795) (lf 122606552907812) (lf 7315742795) (lf 7315742795))) (node (node (lf 3422740499) (lf 3547567) (lf 6936777493816350752788) (lf 3422740499)) (node (lf 100617462112403) (lf 1135043453861691459) (lf 100617462112403) (lf 100617462112403)) (node (lf 925713) (lf 1080962874132135988) (lf 925713) (lf 925713)) (node (lf 1153054011731837160) (lf 101161445818424) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14698127515) (lf 3219847) (lf 9002857874867945439268) (lf 14698127515)) (node (lf 65424767508519) (lf 8265123208911926280208) (lf 65424767508519) (lf 65424767508519)) (node (lf 9224371956933029675210) (lf 1080977167783411776) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955258445950812216) (lf 120959097602136) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 4630618117) (lf 2056431) (lf 9002812823478508863496) (lf 4630618117)) (node (lf 303139) (lf 102265520603176) (lf 8560136020396645777450) (lf 303139)) (node (lf 68723570810909) (lf 8264925057125391384604) (lf 68723570810909) (lf 68723570810909)) (node (lf 7315693605) (lf 122604674023432) (lf 7315693605) (lf 7315693605))) (node (node (lf 1206973497100812292) (lf 3440927) (lf 765688907030675468) (lf 1206973497100812292)) (node (lf 1400973) (lf 119857706909760) (lf 8117459208518689669180) (lf 1400973)) (node (lf 729097) (lf 113254932676648) (lf 729097) (lf 729097)) (node (lf 13429788193594314408036) (lf 1004400584578973734) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944596496389) (lf 3359063) (lf 81369766592532) (lf 15944596496389)) (node (lf 33538661834789) (lf 6641530507245635469328) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443400341) (lf 8855446060660679245876) (lf 16443400341) (lf 16443400341)) (node (lf 16309182643) (lf 108858027065412) (lf 16309182643) (lf 16309182643))) (node (node (lf 85837127663781805736280084) (lf 98966985793588) (lf 9003056033251550101540) (lf 85837127663781805736280084)) (node (lf 9076653869361651925158) (lf 100059182333976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353243) (lf 1080977173957705806) (lf 16980353243) (lf 16980353243)) (node (lf 1153058410180968632) (lf 5460866824533992112136) (lf 1153058410180968632) (lf 1153058410180968632)))) (node (node (node (lf 4764917767) (lf 8657969249) (lf 8707709954294892953608) (lf 4764917767)) (node (lf 12148056197) (lf 95668450885678) (lf 9002839868166017318962) (lf 12148056197)) (node (lf 516151) (lf 8855274910680699322396) (lf 516151) (lf 516151)) (node (lf 7986798631) (lf 1062954524816015372) (lf 7986798631) (lf 7986798631))) (node (node (lf 3154255887) (lf 3260715) (lf 891789696731480076) (lf 3154255887)) (node (lf 1433647) (lf 123158993854560) (lf 1062958370958917700) (lf 1433647)) (node (lf 8043708269824413548682) (lf 1080981565829988392) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980484325) (lf 846770194809847850) (lf 16980484325) (lf 16980484325))) (node (node (lf 3691192343) (lf 3162467) (lf 7453232293481722200100) (lf 3691192343)) (node (lf 93089501971846011145191444) (lf 918833289694183440) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 118211661586583) (lf 1117004869988712502) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980582645) (lf 127558314950724) (lf 16980582645) (lf 16980582645))) (node (node (lf 121508719730837) (lf 112163273441296) (lf 8117369124431514189862) (lf 121508719730837)) (node (lf 35737953542169) (lf 1080962874132037656) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826911) (lf 1135039061183922288) (lf 1826911) (lf 1826911)) (node (lf 16846119099) (lf 6272559592575707807752) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 1677795335) (lf 3285391) (lf 8707773004689676255240) (lf 1677795335)) (node (lf 1035927981531652258) (lf 963869287243235380) (lf 1062947375842787378) (lf 1035927981531652258)) (node (lf 1630403) (lf 8265069172313467502620) (lf 1630403) (lf 1630403)) (node (lf 62129454227497) (lf 1004418175557320724) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1187857) (lf 3424567) (lf 8560027921910960783380) (lf 1187857)) (node (lf 1433745) (lf 1080981569252753494) (lf 1044943972181147718) (lf 1433745)) (node (lf 131405532717255) (lf 1080959575597252654) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 1004418177570586674) (lf 16040943823) (lf 16040943823))) (node (node (lf 48932092846101) (lf 3482023) (lf 801730899531415588) (lf 48932092846101)) (node (lf 101716973625493) (lf 1116971880478670864) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901657) (lf 9298086856935755857978) (lf 8120901657) (lf 8120901657)) (node (lf 7986667575) (lf 1062972120894373958) (lf 7986667575) (lf 7986667575))) (node (node (lf 778263) (lf 13691543576) (lf 8560136018197622521894) (lf 778263)) (node (lf 16644513972) (lf 136347495432216) (lf 16644513972) (lf 16644513972)) (node (lf 1153045214564941984) (lf 9298167937122211463254) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067180253) (lf 7305649318299359805448) (lf 139105067180253) (lf 139105067180253)))))) (node (node (node (node (node (lf 548869) (lf 141304224653501) (lf 9002749773083725561864) (lf 548869)) (node (lf 1319055) (lf 123156241842200) (lf 990883183661187110) (lf 1319055)) (node (lf 67623924883483) (lf 123158993305624) (lf 67623924883483) (lf 67623924883483)) (node (lf 827459) (lf 9150666044325327929434) (lf 827459) (lf 827459))) (node (node (lf 2751668233) (lf 3408135) (lf 8560280116893024223240) (lf 2751668233)) (node (lf 22542605918217) (lf 107214598045750) (lf 846777889579302968) (lf 22542605918217)) (node (lf 5839118407) (lf 8265123215508996046876) (lf 5839118407) (lf 5839118407)) (node (lf 108807751488355205487820840) (lf 1098983322371915796) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 10035172900632860393480) (lf 3473723) (lf 6936723450620822208532) (lf 10035172900632860393480)) (node (lf 32439284441139) (lf 1008926174237950042) (lf 1099008059235991640) (lf 32439284441139)) (node (lf 1071978770998050958) (lf 6863008549512073887796) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8855513644349823500462) (lf 1098983324385181746) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84628054252200188107194376) (lf 3309941) (lf 828752497295687716) (lf 84628054252200188107194376)) (node (lf 134702859460757) (lf 1008918476381487120) (lf 134702859460757) (lf 134702859460757)) (node (lf 104576584825608357357961242) (lf 9298239979323086733370) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880279) (lf 122609103208522) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1597579) (lf 1007711) (lf 8117333079141820743688) (lf 1597579)) (node (lf 2214797329) (lf 927831143905607708) (lf 9003056034351061729318) (lf 2214797329)) (node (lf 9224227823600260169882) (lf 1135039055815114776) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 860290892048072712) (lf 1925283) (lf 1925283))) (node (node (lf 9597722763) (lf 3375385) (lf 6272640659568023879692) (lf 9597722763)) (node (lf 10994520702000933650442) (lf 981886984287633466) (lf 1044936275599753272) (lf 10994520702000933650442)) (node (lf 581641) (lf 927841584031383592) (lf 581641) (lf 581641)) (node (lf 16040960235) (lf 945860936114782244) (lf 16040960235) (lf 16040960235))) (node (node (lf 10134659219) (lf 3342661) (lf 9002812830075578630164) (lf 10134659219)) (node (lf 133603213631667) (lf 819734300642705424) (lf 133603213631667) (lf 133603213631667)) (node (lf 12470404365078690807826) (lf 1008918478797406260) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 7986896947) (lf 1098983324787834936) (lf 7986896947) (lf 7986896947))) (node (node (lf 8043618171440365453450) (lf 3539325) (lf 1098968476817063972) (lf 8043618171440365453450)) (node (lf 93696104730989123407855654) (lf 9150666003643397701648) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 1008926169741606976) (lf 1810525) (lf 1810525)) (node (lf 136905775554745) (lf 129755190755416) (lf 136905775554745) (lf 136905775554745)))) (node (node (node (lf 10000343173) (lf 2023615) (lf 828737104132898824) (lf 10000343173)) (node (lf 1368227) (lf 117658683621416) (lf 1044928579018194986) (lf 1368227)) (node (lf 103916399665309) (lf 8264952078723155656732) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443580645) (lf 860268902083624972) (lf 16443580645) (lf 16443580645))) (node (node (lf 13758472331) (lf 3195173) (lf 8560090967907697573900) (lf 13758472331)) (node (lf 15906349227) (lf 131954482479168) (lf 8560235109484052758588) (lf 15906349227)) (node (lf 12175256455500754599946) (lf 113263388508200) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1639378441600868452) (lf 122606687125542) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 10182836931262867980292) (lf 3391835) (lf 1044916484390453268) (lf 10182836931262867980292)) (node (lf 64324987412501) (lf 810727101253877776) (lf 64324987412501) (lf 64324987412501)) (node (lf 16376283284) (lf 9298276004821570879540) (lf 16376283284) (lf 16376283284)) (node (lf 13724936103172250681444) (lf 115461539381316) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 103914386186389) (lf 123156241842243) (lf 765703200681836582) (lf 103914386186389)) (node (lf 35737953558581) (lf 117653515862040) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101305037) (lf 1080981572004216918) (lf 15101305037) (lf 15101305037)) (node (lf 8389615675) (lf 6936606350433440595976) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 11208302727) (lf 17249050849) (lf 74772696825864) (lf 11208302727)) (node (lf 25841275035655) (lf 963865988708352046) (lf 8707709977384637136946) (lf 25841275035655)) (node (lf 35738222010401) (lf 1080949679992602652) (lf 35738222010401) (lf 35738222010401)) (node (lf 15638257863) (lf 1004396185324437524) (lf 15638257863) (lf 15638257863))) (node (node (lf 5301723143) (lf 3457327) (lf 891789697939456012) (lf 5301723143)) (node (lf 11142328850567594852390) (lf 136353133650040) (lf 1044950569250865220) (lf 11142328850567594852390)) (node (lf 121509793849485) (lf 1080987063388209192) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584211051) (lf 1004413778987139114) (lf 7584211051) (lf 7584211051))) (node (node (lf 12282159251) (lf 3211625) (lf 8707610890496253411364) (lf 12282159251)) (node (lf 101716973740181) (lf 8855247882485865283600) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568553853078) (lf 9298167919530025418806) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980549861) (lf 134148203995204) (lf 16980549861) (lf 16980549861))) (node (node (lf 8117414157133615939724) (lf 1116982327450206224) (lf 828753595465138214) (lf 8117414157133615939724)) (node (lf 35737953443865) (lf 1080963973643681816) (lf 35737953443865) (lf 35737953443865)) (node (lf 1843423) (lf 9298122896727891165262) (lf 1843423) (lf 1843423)) (node (lf 70926889558077) (lf 666607517547266056) (lf 70926889558077) (lf 70926889558077))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104664395965) (lf 747672309497905160) (lf 77978150488493595035746308)) (node (lf 1564827) (lf 136352529055768) (lf 7748542329347709157414) (lf 1564827)) (node (lf 103916399648939) (lf 963883575726948376) (lf 103916399648939) (lf 103916399648939)) (node (lf 106994141370981130044981282) (lf 9298276029010826690656) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 79174032212100) (lf 3244301) (lf 9003056017858387312648) (lf 79174032212100)) (node (lf 57727112241161) (lf 981884785264377910) (lf 8117414170323392626744) (lf 57727112241161)) (node (lf 118211393151111) (lf 9150666010240467468316) (lf 118211393151111) (lf 118211393151111)) (node (lf 1117024664621465828) (lf 1004396186398179364) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 10805715085) (lf 3350935) (lf 8560036929110215540756) (lf 10805715085)) (node (lf 63225878470707) (lf 1080987066810892384) (lf 63225878470707) (lf 63225878470707)) (node (lf 925775) (lf 9297978767246163886132) (lf 925775) (lf 925775)) (node (lf 132507192107241) (lf 105015709040696) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3959660571) (lf 3408249) (lf 9002839860469435924516) (lf 3959660571)) (node (lf 9002857885867424759956) (lf 8043708236831480463376) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 138003542139091) (lf 119860458373184) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577650871) (lf 115461539430482) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1089541) (lf 115457138689183988937637950) (lf 6789203534629336137736) (lf 1089541)) (node (lf 6509830161) (lf 1008895937198424092) (lf 9002812842170206535722) (lf 6509830161)) (node (lf 68723839311931) (lf 981870486713860124) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 122604673859592) (lf 1876069) (lf 1876069))) (node (node (lf 11476787339) (lf 3375389) (lf 747674508521160716) (lf 11476787339)) (node (lf 12550791339) (lf 1135009371618508858) (lf 8707908139066776682552) (lf 12550791339)) (node (lf 729157) (lf 1135007169977434152) (lf 729157) (lf 729157)) (node (lf 16040943819) (lf 122606553071652) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013723795) (lf 3293515) (lf 9002839851673342902292) (lf 12013723795)) (node (lf 8929061900174174208146) (lf 927820693310210064) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16309215443) (lf 8265069185507607035956) (lf 16309215443) (lf 16309215443)) (node (lf 16846332147) (lf 122608163520572) (lf 16846332147) (lf 16846332147))) (node (node (lf 33537319477261) (lf 3473791) (lf 9002902910864219226148) (lf 33537319477261)) (node (lf 101717107957911) (lf 85766202163224) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725987057693) (lf 1135030259721961536) (lf 68725987057693) (lf 68725987057693)) (node (lf 136905641238713) (lf 134148203995224) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 11074183301) (lf 8658067577) (lf 9002839845076273135624) (lf 11074183301)) (node (lf 29139809902597) (lf 131952334995496) (lf 1098971775352111146) (lf 29139809902597)) (node (lf 16980091061) (lf 6863008536317934354460) (lf 16980091061) (lf 16980091061)) (node (lf 16443547813) (lf 860288693293219852) (lf 16443547813) (lf 16443547813))) (node (node (lf 13758505101) (lf 3326245) (lf 9002839847275296391180) (lf 13758505101)) (node (lf 1941669) (lf 138551552344128) (lf 8560280145480326545468) (lf 1941669)) (node (lf 129206509478091) (lf 131955086458920) (lf 129206509478091) (lf 129206509478091)) (node (lf 16980484331) (lf 105014501244966) (lf 16980484331) (lf 16980484331))) (node (node (lf 99516339626117) (lf 3293533) (lf 9003056024455457079316) (lf 99516339626117)) (node (lf 31339638464533) (lf 927820693310341136) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106587207) (lf 112162400370742) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104933028083) (lf 6376063044) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 88521223348365) (lf 783715955024183312) (lf 8707628905994274553894) (lf 88521223348365)) (node (lf 35737953558569) (lf 138546786926616) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890863261) (lf 1080983771027472474) (lf 123709890863261) (lf 123709890863261)) (node (lf 16980599019) (lf 630578720528236552) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 11208417415) (lf 1157563659344281824) (lf 1098953083654275080) (lf 11208417415)) (node (lf 56628003266567) (lf 1116988376039227438) (lf 97862441009202) (lf 56628003266567)) (node (lf 96718788228421268288241696) (lf 963882480913006620) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 860290892853379092) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745239183) (lf 3227955) (lf 6125057704176870785044) (lf 11745239183)) (node (lf 11745452175) (lf 1008919577168183374) (lf 134148203937860) (lf 11745452175)) (node (lf 129756131049612) (lf 1135039055815114792) (lf 129756131049612) (lf 129756131049612)) (node (lf 7449960495) (lf 1099000916034355242) (lf 7449960495) (lf 7449960495))) (node (node (lf 14429905047) (lf 3309933) (lf 765702101170208804) (lf 14429905047)) (node (lf 134702859460787) (lf 918836588229115920) (lf 134702859460787) (lf 134702859460787)) (node (lf 53332287348761) (lf 1116994970222854202) (lf 53332287348761) (lf 53332287348761)) (node (lf 9298276040563618513076) (lf 108864469663814) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 270359) (lf 95668450738200) (lf 8707691956389057855526) (lf 270359)) (node (lf 94298575369917379513745432) (lf 112162668757016) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1843297) (lf 9150666037728258162766) (lf 1843297) (lf 1843297)) (node (lf 68726792364093) (lf 9002677715489687502856) (lf 68726792364093) (lf 68726792364093))))) (node (node (node (node (lf 1335429) (lf 9445872513900345000124) (lf 8707610875103090622472) (lf 1335429)) (node (lf 1564815) (lf 783715955829489692) (lf 9002956955159259398182) (lf 1564815)) (node (lf 102816351084699) (lf 1117010363385823256) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 122608163479612) (lf 1876163) (lf 1876163))) (node (node (lf 1138699) (lf 3408145) (lf 6272559594774731063308) (lf 1138699)) (node (lf 57728185999369) (lf 1116992774085738550) (lf 891813885987291192) (lf 57728185999369)) (node (lf 1035945575395639430) (lf 819754091852234792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355549880548) (lf 1004406082002976804) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1543675923) (lf 3473729) (lf 765693305077186580) (lf 1543675923)) (node (lf 92487031319405306755432466) (lf 1117024659922944112) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7583948817) (lf 9297996781644673400884) (lf 7583948817) (lf 7583948817)) (node (lf 16175177961) (lf 945860937456959544) (lf 16175177961) (lf 16175177961))) (node (node (lf 10537361555) (lf 3506553) (lf 8117414159328276348964) (lf 10537361555)) (node (lf 1499191) (lf 9298086833846011674640) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 138552156323904) (lf 138003407855819) (lf 138003407855819)) (node (lf 66528305946681) (lf 1062972121699680338) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 4630585349) (lf 2105567) (lf 801715506368626696) (lf 4630585349)) (node (lf 15100813457) (lf 95668450738216) (lf 8560118005998136262698) (lf 15100813457)) (node (lf 35738221977629) (lf 1134992876326158364) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047258149) (lf 945860934235734024) (lf 7047258149) (lf 7047258149))) (node (node (lf 7453250302387237781643) (lf 3522845) (lf 8560036924712169029644) (lf 7453250302387237781643)) (node (lf 8633913991695749628042) (lf 113262784528448) (lf 1044938474622844988) (lf 8633913991695749628042)) (node (lf 5973254153) (lf 1080966172666970152) (lf 5973254153) (lf 5973254153)) (node (lf 15772246187) (lf 1062972118612672548) (lf 15772246187) (lf 15772246187))) (node (node (lf 14161436819) (lf 3162451) (lf 8560136008302017871892) (lf 14161436819)) (node (lf 31339638579237) (lf 1080943082922508304) (lf 31339638579237) (lf 31339638579237)) (node (lf 8929206034056095482002) (lf 8265123228703135580212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880243) (lf 105015977639996) (lf 16577880243) (lf 16577880243))) (node (node (lf 51131384569869) (lf 89620667195420) (lf 8560280132286187012132) (lf 51131384569869)) (node (lf 100617327796375) (lf 1080949679992307736) (lf 100617327796375) (lf 100617327796375)) (node (lf 139103322218715) (lf 963883583645859918) (lf 139103322218715) (lf 139103322218715)) (node (lf 1153058410315284664) (lf 1099005865245966440) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 4764803079) (lf 8658034801) (lf 846751502642413576) (lf 4764803079)) (node (lf 10773348921001831055364) (lf 810743601377476654) (lf 828760192534904882) (lf 10773348921001831055364)) (node (lf 1564735) (lf 918836589034422300) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 1004411577950584844) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758603405) (lf 3457321) (lf 8560136003903971360780) (lf 13758603405)) (node (lf 15906349221) (lf 117661435977814) (lf 9003056046445689634876) (lf 15906349221)) (node (lf 129207314800843) (lf 1080977167783411752) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104396091597) (lf 1099000915765919782) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 810733704834072708) (lf 3440993) (lf 6789149506826970382372) (lf 810733704834072708)) (node (lf 64325524299813) (lf 1116971880478474256) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038939215151126) (lf 1135007169977516086) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139104664576181) (lf 122610311200836) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 121508719763613) (lf 89619861864464) (lf 801731997700866086) (lf 121508719763613)) (node (lf 66524279136297) (lf 112162266054680) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353181) (lf 1117015866581385312) (lf 16980353181) (lf 16980353181)) (node (lf 16846315707) (lf 9002641686692668473352) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1122313) (lf 3227907) (lf 9002902895471056437256) (lf 1122313)) (node (lf 100617059360903) (lf 98966985769012) (lf 891810588660383794) (lf 100617059360903)) (node (lf 581699) (lf 1117004868243882012) (lf 581699) (lf 581699)) (node (lf 1908841) (lf 122605479165972) (lf 1908841) (lf 1908841))) (node (node (lf 11745222791) (lf 3391797) (lf 6936714443421567451156) (lf 11745222791)) (node (lf 16040452239) (lf 981902377450422358) (lf 1099005860212703300) (lf 16040452239)) (node (lf 1695823) (lf 837765192497971246) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 122607492431922) (lf 16175194343) (lf 16175194343))) (node (node (lf 31338296188949) (lf 3408241) (lf 6936777502612443775012) (lf 31338296188949)) (node (lf 103916265447589) (lf 981863889644290064) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967257) (lf 1080976073238118458) (lf 8120967257) (lf 8120967257)) (node (lf 8121147447) (lf 1044943978019749958) (lf 8121147447) (lf 8121147447))) (node (node (lf 221199) (lf 102265520603160) (lf 7748479278952925855782) (lf 221199)) (node (lf 136351858475188) (lf 117653516058648) (lf 136351858475188) (lf 136351858475188)) (node (lf 106390194929471084095537184) (lf 9150566962934502342742) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 114852675792889672121417788) (lf 6789140484234552836104) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1335431) (lf 1056887) (lf 6936741458422261956616) (lf 1335431)) (node (lf 2214830105) (lf 89620667170844) (lf 8560280133385698639910) (lf 2214830105)) (node (lf 7010609527555859234970) (lf 1080987063388209176) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1892547) (lf 860268901815189512) (lf 1892547) (lf 1892547))) (node (node (lf 5033271307) (lf 3227925) (lf 6125057699778824273932) (lf 5033271307)) (node (lf 10920940896786378424328) (lf 107214866481210) (lf 1062950674377506872) (lf 10920940896786378424328)) (node (lf 7047012421) (lf 1080962874132037672) (lf 7047012421) (lf 7047012421)) (node (lf 7315742763) (lf 891817740586237988) (lf 7315742763) (lf 7315742763))) (node (node (lf 5570224147) (lf 3178821) (lf 801722102096216084) (lf 5570224147)) (node (lf 133602945179827) (lf 702640708586242064) (lf 133602945179827) (lf 133602945179827)) (node (lf 7584096273) (lf 1116991671687970868) (lf 7584096273) (lf 7584096273)) (node (lf 1990771) (lf 122607895248952) (lf 1990771) (lf 1990771))) (node (node (lf 12550627475) (lf 3375485) (lf 891802890871013412) (lf 12550627475)) (node (lf 30239992635415) (lf 9150566924451595370512) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 981902372551442496) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643491687329514818043960) (lf 122610311200856) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 2483200005) (lf 2056415) (lf 6936804508817045258248) (lf 2483200005)) (node (lf 319523) (lf 10939269160) (lf 8707709972986590625834) (lf 319523)) (node (lf 11658630518499585720348) (lf 6715425576528734748700) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7852564549) (lf 1004423672310235144) (lf 7852564549) (lf 7852564549))) (node (node (lf 1206980094170578948) (lf 3473695) (lf 765688908372852748) (lf 1206980094170578948)) (node (lf 1941675) (lf 119859854393408) (lf 8560181066288524214332) (lf 1941675)) (node (lf 860169) (lf 123151745286184) (lf 860169) (lf 860169)) (node (lf 13429788193594314408036) (lf 1004403883113906214) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 29139004497941) (lf 3424599) (lf 1044916484390289428) (lf 29139004497941)) (node (lf 33538661834773) (lf 6862891436130552741904) (lf 33538661834773) (lf 33538661834773)) (node (lf 16443482261) (lf 9150593965840568942644) (lf 16443482261) (lf 16443482261)) (node (lf 9224480056519836713138) (lf 122608834625604) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 85837127663781805736280076) (lf 100066497421366) (lf 9003074047650059616292) (lf 85837127663781805736280076)) (node (lf 9076653869361651925142) (lf 102258474024984) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 1117005970976735310) (lf 14832853149) (lf 14832853149)) (node (lf 2056315) (lf 6051162634893771505672) (lf 2056315) (lf 2056315)))) (node (node (node (lf 4765048839) (lf 8657969217) (lf 9002857859474782650376) (lf 4765048839)) (node (lf 15369412773) (lf 107214061174830) (lf 846774591044419634) (lf 15369412773)) (node (lf 516143) (lf 9150422815860589019164) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 1098983321835044876) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301739535) (lf 3309867) (lf 76971720081420) (lf 5301739535)) (node (lf 25841409253391) (lf 123158994116704) (lf 1098987168514752580) (lf 25841409253391)) (node (lf 8634004080183119200394) (lf 1008926169741606952) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906676941) (lf 105014769516586) (lf 15906676941) (lf 15906676941))) (node (node (lf 5838675991) (lf 3228003) (lf 7748380198661611896868) (lf 5838675991)) (node (lf 93091568025198314593337364) (lf 7600869285471334072336) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804116066455) (lf 8265069186607118663734) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028021) (lf 129755190755396) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 121508719730829) (lf 927831143100301328) (lf 8560090982201348735014) (lf 121508719730829)) (node (lf 66524816023605) (lf 1116991671687872536) (lf 66524816023605) (lf 66524816023605)) (node (lf 794719) (lf 8043744299713359953998) (lf 794719) (lf 794719)) (node (lf 9298289549712696230074) (lf 6567707497755597504520) (lf 9298289549712696230074) (lf 9298289549712696230074)))) (node (node (node (lf 22541129293829) (lf 3293443) (lf 990866690986934280) (lf 22541129293829)) (node (lf 1035923583015338118) (lf 1008905283517022260) (lf 1098976173398622258) (lf 1035923583015338118)) (node (lf 1663171) (lf 8855364982673246896156) (lf 1663171) (lf 1663171)) (node (lf 8121098345) (lf 105013293285396) (lf 8121098345) (lf 8121098345))) (node (node (lf 9346855575561) (lf 3277113) (lf 8707601874500905631764) (lf 9346855575561)) (node (lf 1974447) (lf 1117010366271782998) (lf 1062958370959065158) (lf 1974447)) (node (lf 113813078204559) (lf 1135002771931004974) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 105015306551346) (lf 16040943791) (lf 16040943791))) (node (node (lf 84626873552489231146975240) (lf 3539313) (lf 8707664933691781955620) (lf 84626873552489231146975240)) (node (lf 134702591025317) (lf 1134986279256588304) (lf 134702591025317) (lf 134702591025317)) (node (lf 1794139) (lf 9150548933142830039098) (lf 1794139) (lf 1794139)) (node (lf 16712130803) (lf 1099000917913403462) (lf 16712130803) (lf 16712130803))) (node (node (lf 516111) (lf 13691805720) (lf 8707709970787567370278) (lf 516111)) (node (lf 1531963) (lf 138546787123224) (lf 1531963) (lf 1531963)) (node (lf 1153045214564941984) (lf 9150666042126304673878) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067049149) (lf 738665111585325064) (lf 139105067049149) (lf 139105067049149)))))))
set_option maxRecDepth 524288 in
private def p36371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1082a10c6690d25507e37b86f50c5950764ab899193262642a0dd41b283a2f041e98bbca83b0fac1ec8ca2a8370fb41eb83e917c1506606581e89fd3416c7e981b11fd506ce0d98fe9036a06dc7de4fe99fd206c47e841b39fc63f1c0d99058a82f019c023808a995b20cc41d881297d332b45f44da590ca1b6440a4d7f9b4a10b46bf54158bbe21842fb93a708e1504e23f86b70c59108e23084229aab1a7c04e860f0556258c470c90f11c132b66aa83e707a232b26aaccc307aa35525f4cbe9179a0f3c5fe5411803a022aa07c6710cda213218ac243062950363e984229af3365463b842d1af1502e34f824126dd4e76432939c911725444455409878205ac0485407848e19a413e488581ba0baa139c65d0e4e0e843078273110a258a212c4610849501623087d30849500e0cd81e6a803213c3a187f4a7ff4ca49fec241013a0ab2300c86d0c014fee9fd92eb095a4b629fdc4b909424bf2994c9671119343699493fb27fa34241f58d0ca7fb0f441ec8d1ea7f74ca45ef8bd307a62f529fcc83b10621eea9fbcdcf1bba16a46ea53f590a21fd29a0c4790d4a4d049f853f3807a120a9f8c241014a0ab2241c63b090521ce31d869f08ea090404e803d10e524964a88924a7df4d7c0a248a392a2228a9f6c71b0e2621329f5c64b101a1dba452c90f11494fa630d861d0fbd4cc633993308a0f179c0788506a7cf1bb422f80dd05d125de4d089a312ed4f9642a846e903b035c06580c5103a01ac01653cf848a0e249e7533b859a4cea9f1c09d26fd4e4631c9390a7c318f434f8241013a4e2c15593df92ce23129eed3d311394f6e9df886310994f6623e85ed0bd612629ebc7a90f6221329eac17b02894f4e4cd88eca7a309141be93cf809e09829e6c0f102254f2e9e582910516456a9e5d1e7050e46129e4d3c90c8218f497c53c9a34a18e48d353c7826e14da1d4c45d07514e8e22c93a284ff091c03982f504fd4f161d69330a7872444471c9ab11c54f061048217022522c64d188b0a77f1f3c3e6862ca77b1abc38353bb848e09fa998c24726614ee635984df09b600943ea862ca76f191c3ae868ea76b191c3d7868ea7671f442e28818a76306442c453af8dda099417553478bda03ec9a353ad815a13829d5c45310354ea6359862ca74f24644acc95b12b14e9622e83cf274708c423953a18f960654205539f88c21f6c9cec6f510994e6e2f385cb0bf94e362f484610fba21329b9c75d102d07ae39e8137065907a60f4820303d54dbe307938d0d8926761a38119028d25ae1f383d51a9d222631b825891032674444440f8c5e4dbc95386490c8a191c8c392a925324aac021840f219625ac9b792a7119a220449292990c9211d48c3804326e51ef63e9884c8f731ef441987b8a7334dec4645397927a26ac4535395852a4c529c9c7e90d894dfe0188103017925ae9c3937e90f32484385887912d61b029c8c7eb0d894e3e307938d92d2266c4ae4255847a09529c5c23d0076096a9c4c69d0d814e1e11e938586ae096a9c1c47509054e0634f86c0a6ff0b44946537d92424dee4c5896aa6f30d5c46cc7eb0e9921f643e89850e99103e8c386bb00764aac11e862f0c32185423a865126f64de49b4825b24b244b4199835702560cbc94683ff081e48d404e869f10e70ab446c8873123e120a9bdc4750c5e2334440892509054de6121862f0c92191c8c392ab068a096a9bbc78f02de0efa9bac4b1254d4dce3178482a6e34a9c9b7c4b12531095e01e82410c86095a9b6c63f0082120a9b5c11b028d4da6320835b04b54d9e3c7816f0ac94d9611282010bee22e44d58952a6c711ec391811b0a554d860a3935f919622864b988a0a6bb02f49adc5170d8124a6494899b11194d663d287ab10994d5e0af8775030a4d563d093539156256c4cb40958fa21682049c0950022024a9a8c5e70c014d2e23f934a8d8f19a41d9806f05011b0e36386030d854d3e0938156a69b1a74362534b8d6e02d426f53498fb61082093c129024e086a9a3c7050a0d4c462f687050a1520760e281cf018a086c09393109037206c418881ca623091c06c802d038a073c988532784960dd499348d38bda141a442c88511a54d164cd8928a687001400183412685259e4cd88d8927321f449c487590ea259a9a1c4010e4a0c5a478c87d11e14d06264933f925e237a99ec929133625a299dc2cb21a124be440892ea67343e48c2837923214cde99b90a291a3266c46848ef91de236e4c588daa66f1924870489992fa226299ac16902da00b2999c16b02ce00b2998c07305014cbe2f484cd0a0d07fe0ff81f70f8e10343fb932d920226ac4cf447188b211c2177c0af05de0ada995c36702560cb2994d32926560f941e68be0a6574ca46aa83cb17f94ca61ef83c707ba2fa2993c12b0e660cb2992c2050416079a991cc0b1bae15bc6e4532183320674270531f840e08340f3531d893e12e425a9070a6370eb41fc531789764ada98ac23d04ad497692e9315262e467419b9268a4bb49741a683350692460298cc8391062066c211531786760d448bb5315a62a497692e834106ae45d292ed18f067a497298ad18324aa0d1494a5293a5221c2c94953138a32143c6dd531180de086a987d30f262200c401a9092a6234c3c7ec803b1f794c3e0198039007e3efa986c23108dd) (ReplayFast.packedGroup 6 0x516aa5ec8cf124d52ee23788ab030952e699983c0a96f1f742d254b58192030c01654b380960362a58c7f7295f22dc4d35499832a1f2c2065475a93234fca3a851b16d152b63aa8812a957169ca3154a98baa1502a53c1950b1151d61809474a94b130c26693731a75528e03393baa94319a49dd549f82be0612a4ec85508e1526e2e685f88ba308d42e885fea93334aca3a949790da51c2a44c19d0b4551d6a448d3f1a5651d46a1886f1012147ca308b68a92b19cc24b54899a565224a49c5cf292308d42fd548f841a044aa44cd4328ea219c6a38d2b106a10a46258d1f28de246448785c7291a2da428b8d330bf6081ca4488d2a91b171ca45c2370bf5522626184cd1a76521e0c885ad290b1f142c454838b4e17eaa40c2350b9617eaa3fc4cd0b4551f631e947ba88a4e64362547989a202daa3bc4cd268d07fe3e387f703fe267c47182e8a8eb350c69585190a3a34fc5b482370b8e17faa39c1a50fba168aa38c5c70bf151be111946d90be11c2a35c23726a151a64308470a8cf01241305465898613caa31c2d305a213d2a30c6e1019e13d2a2fc91b12fd51762d385f8a8b708dc2ff545980924f52a2bc3e708d5515611b85fca8a708d42ff48ab91562462a28c30116d1513e1808d42a89b1bcc175544b9272248aa24c7c50b0d50e60a3800b017d506e06681e2a813249445f53e5809e4f563248260a77325744a953b180c6019410d53a590fe22fa9cec6450d1d4e4e100895ea70f169c2a553798df21c729b9c7c513254da60b7878f26ce14bc1e18137065d4d9642993578b5e17da9a0c1370e7a0cba986c7f50c721fda40ec04b103935561208d5497d3177c9b249b388c65022139c23f04e526c62ba9356935f00cc9ea49ad8c824de24d5c639272526a623094388bfb179c2fe49a38f9e4e724d0c0a52681221622f8884933b506c5f4499b88b24f92241c4750905264e2f093b0931700fc9b449858c824e1a444c23d111125f643093a492b711fc9dc4951808226724a5c86326e50c46121831084a708f4129447388b211ca174c45f05d10aa612082a8855b090415642ab84820aaa1d5c45d075509d611f827485d7117c17542e588be0b92264c47909910e9e22e83a685cf117c1734259847a0962153c241054d096e11e825a8633090c18c431784860c5a189c2430625247622c930c88df1164237446d88b211b2235c45908d514a623d85288a4b11ec292452788f6149a2c4c5e10b1122e648e88b89237247448d490b923a242a475c91d11d522b648e88ac8403256c10048b592b622d249ac95b1269243e4ad894a9137256c44d48ab92b622aa007c90f001d233e48788ce912b243c44a48f5921e23d243fc95110fd253e4a8894e91272544449497b92fa25ea473c97d11cd235e4be88d691f3264c47c493f932624fa4b9c9a31341251e4d189469207268c48148f7934623da4aec9ab12b9220e4d58882928b26ac4a2493d935624f2499c9ab126524064d5890091f726ac47d496592e62612486c973121923fe4b988fe9257262c495488f9316223a461c99b118521c64cd8870926f266c49b482f935e20ba4b1c9b3105d25864d6882e92bf26c4417495d935220ba330c9650cc1183e4af860e9187257430748c192c6183a45fc9610c1d08064608200917b22fc10048b991860802443c8bd0401220e45c820080c3221c030400f9106003a43fc87f001d21ee43d800e90ef21dc007487190e2003aa23c4f509c14e1611e86392709102622d84088817116c205440d88b610322c5c5e10b15161e2f085868aaf178c2ab45598bc6156227dc5e509f5131e23c84c6899711e426544c588f21312295c47b0a5517de2ef85f6a85708c4a15542388c2508a04ac5e9012918062f38600a8270924a09540d88c250329e2c67327894e8e43093a2a7e31a949f853c78e7a4f1a9d6c47f27594db623a936ca88b18f49c55443846a4e6a9d0c45b27414d26230934885f7119417d4261848a0982285c5ed0a1516762f4859c89c711fc27144dd88fe137226dc47f09b54cae125932a8a0b17b428245038bda140a284c5ed0a110ef623183bc8783118c1e043c388c60f0a213c461084d10862308420883f118420f4281848e0a0213ec24704f90a0e123828285df0924177432984960ca2196c24b065914de240853684f7091c13d449788fa125a2b4c5eb0ad1159e2f585668acb17ac2b243bb88c60eea1dfc463077d0cc612583308657092c195432f84960cba15bc249056d126623e8498892b11f424a449188fa1242249c47d0925137e23f84de89c311fc27045618bd615822b1c5eb0ac5510637c932e8b4b17a42d245a18bd216822cfc5e90b3d168e2f485a2a64311fc99045fb8bce17ea2fcc5e70bf117fe2f385fea85f11f4a1753cf8c9e4f3a9b3c5eb26cd07ae12581eaa6ef118c9bb46c7848e1b1aa1fc18112ae22a64c988a8a87b19cc13f48bb91760802476c31511da266c4c0874a91ab264c46a494192b6250247ec99311f950ee3ee8d3aa8730abc20f543783360782a1ac925130d50ce4518986a86319c433487b4a85f01cc339849881ef092c3e987cd066103ce07b80f3005950b630f8021277550ae2ef88610bed17f62e485fc97570f9c1e78baaa853088c2169427831e06f2a12c6450d2522de48e88b6a82b08c4a0a54238fa6)) (q (ReplayFast.packedGroup 6 0x3c3aaafc871111a02ea7bbc4632ac9390623084631eca561477a4e31ab5238c47ac8f772abe128472040ab81560ada79dc09d017938c679d8e312abe38aa718d5a9093e557c7184f3bab5212b425c8f3aab7b118423295bb8d6e02d415b55b99282257aa95d3231b8a54ac60155b79146051aadac6a5099156ce60595adab5a3572ad8c33307e94c8e2a693230ada15d460355ad87a20f646ca49afab5a50cc4d755ad8c660d1cad655af8bca03a410048819102231c98a55ad8e4a565aad5c87f119956a62318465050719cc0398282ab4f118c2329406ab4b1aac9d65529813e54a405f55a380360362767d3832ad6249a761cecf1d854d7646288cd11924d14449937b26ba1322767c4af1d9d56864668893017d567e2c693acab3b01a424b559b814a1a9426555998666096aacbc7930e951d2646589650e91565622681e0ab2711842319591826e1cf4198558f8d561b8aac6c87d1195562e9bd86beab13094cac3cc4d017900060008003055a23bc18b55858e660caaac1c42d1a2d560604e80beaaff1004abec69f27f9313644788c89887310c620842f189955ee3338496aaf305f40a2557784b21d2c4b288caaaeb1184231832b0652185400a8260aacb55941fb55738e4a1d2aab8c6410e4a55be3a5956d931255ae467825aaad355a41e783d517a955a65dd83d11931559e23183f4aacb20e442387b2aac71d7422a55618092193c130555f88c61194aaec06704f554d62ba9534aab710e44cd555988b61f1c4ae555791f62442a6dc73b29b50f363bb8307079a0e9aaaac7c70fed554e01f82529a2334446b585c71ad155469a8820711a534463a085a72aa2315468895530a362db2aa9c3011ade08946b68cb10d022fb442c857b07da17dca0e87a29ae3082c2d24d118eba1d946b8843d1a2155462ea8d68aa9f033411981e6aa9b218caa5c75d0f6d552643587b6aa8f03ac076802caa8b172caa1c86b28a555060c787c7081550162259404aa7f173443386e108962062a9ec78d078554ee4359350aa731df40b283aaaa6f16bc0df553582be1dd42ab4d47886a351aa89d333005a0c741df4c7f8a32143463f4dfb931a063c21a87c72a2530566fd8c210ae230526fdc5730afa37eaa99c67f19e1305e2bc8c16aa6305bc2b4552f8456061260bc5770ad6305aa96c7750f3954ae2bd9322826304d4098821aaa5316b426555278336111c0f05525845210e442a83dd08dd548e230819b043554860cd8424972b2e54288851d1bdd2e565d3850f172953a604194e892171f1443081950b1225344a2891b1216267c48e93a106761fd2a8fc5d501a6065c01654c582ca1df4a628914aa3b1c1407d8508a8f303d4a3c44d582ca1352a8dc40d2a33240c48955179bb614646eb5515a7860ba2a34c23128d1544e480840c8d2f1f2ca5346958d2a184434b5511855e1092a87c52d0ac9543644388a902fd542e0418184aa1304fc10f81bcaa0f1f143fb550581ae1124a014197832e052c0f15503860e4e82a80c12b065153460b78566a96314b441d85a0a94b120423f859e89ab1df41d441a389aa068c2d15475803a055aa30c4cd106220d4a28c5a3289f0834469543ba95e06fa6a3c18f0f8e52c40df4d43841a168a69fc8a311bd34ae296936697bf22544934b6996d251445ef8d2b16d234cca1d4d3b90822062699c23529a12da66a18d2b17be34cc5b482330a3217ec69f4d339a562f7c28f94911a7d34ae69585d517bd347e3ed82b5084933ce02393b100592f7e6798d3b17be522c69f4bdf9a562f7c6a38d3b28c233ca625c5210a852f7e6958c4b1a3e088ca4e8919116a51d469d843b0b5e50546798d33017204340e1905902f62f7a699ccf3294a34cc289944ea94b312c68f8223293a246448785af1a7652942764d3b9a7634aaa7fc8a9122a11ca69dc5d31a75530e11b86009a7734ac6258d1f0446351ca4e891312e6246445a890f10aa10ec2d385bb1a7606443e281bd0fea161c09d87410a42151a679ccf329862da4a7f8d4310ca146c2fc8d3ea9ff147c69f94fd90ce17e2a3fc7d128fd530e6798b691a561734a1dc51b1a7d33ce6a38d2b16d253f428d8d3f19e6350c68ac86d0bf133cea7e851b1a7e312c68f8223293a246445a890f0a2e34cc67980b91a2a16b469d93e7899a17ec2fc82031062168a68ac43b044652940df94d50322530ca1d8d1499e7145c69994fd189633cc2d68d3b099a13b2679c5171a6653f46258d1f0446527448888e31232243c42a843b28ea52949a392c309e233cc35d93e7299a1f1c4d054fd8a3634fc2e38d2a8aa3243c0c887c5040215442c3519ba3fe0a1c8cd54fb90ce51529cdc23510da4e6aa7cc2350b9e5342a7bc47129eb06fca79c8b5123153c62e984f4a9df219ca4d45d190ce1742a76c04f04c153ae324869290f723c443d54d3831e534a0ccc197033200b2a69c43529a5530e0c48191298553a60ae8184a9cf086c1db82faa9cb065c0a581e4a9c720cc41d8818a9c322544b854df856e0b6aa6ec7871099536e39b884ca9b31bcc17454d78e4a230a45fc92f117d17f643385fca9ab063c21681bea93b10eca4e54d38f8e1032a68c86d0bfd533e42a94cd88e2532e3fb94c992e6244aa63c90f0b0d531649f8558a987168c69d54c1833a51fa069c0d302a2078aa5fc8670b9a) (q (ReplayFast.packedGroup 6 0x118c0becc531a9e10b46a54179895e3aaa055c8a112464e0a051c0a302f205f474c8e4903be0ccc0558eb906ea0dbc7308f9905aa398474a82bd1d1a3ad434f804108c24e0c4938921114a4dec0a386c5036a10ec21a8d111d6102ae051817d1c92345c051959302fa3a9c0bc8e4903be0ccc74c80ab2b52398444588d905b102ae68b862301563a3434f95931d4e1c8c199854d1cc20db474a87eb0e9a260c9bd93908a9b564c7538723066655b44c3874d0fd60b661688e9483bf564c74c846108c611941949501065604540118e610c461ccc15b8eb91d1a153470e845503be0b647098eb10fd23ad270eceb91d3239843f08e1385b23ad434f8997aada25bc362454d9d723a9c74c8e611d2a265c2a68d1785aa3ad24cbc84110721c8616a881482fb05f4aba454d808211841ac87eb11b2345c6908987085a56da0bec7210c0e05e4ac9833306d60d942a6817d1e1e39b478b8f0b11b2222eab6898682fb15341b587210c0e05e4ac9817d11160b34723488b8666222c166811b0082394446c898711465762445c2cd1cb115362a6887588c2118c399837306551c8616782cd1cb91a1e1b295748c0f118423183712a0105e605181790c7e3a640bec2cd1ca505e6051959308c2118c0bc86070e660cc4195837306ea0454753817d1cc1181e75c854d859a397a0bec0410c6a18ec30286071c6208fc23084630e663d4c198832b003a0ccc1b98eb31c923ad474995db1d1a05f444e89370a5214ac2a6857f09d23a8c052887100be55ec74f417d828a05f47554179860a3a6472083731ec9028e1828e310146190c3208e411eca0ccc1b483751e1e39cc142803f1f32554c46688a3028a05f47a640a3ab2638c4230846310ea265c021888b1db63964723811b0146397c3998f530662393c7928015003a0a1412c88cd114605140bc808d1c39028e4cb88750d0e222c76d8e472b26396408d8e1300861184231835b0e463bb412c80a3119a232c4518965028a051c3a5874d043e1c82776c35b2b2639647098e31047e3bb276dcedb1c6d3bb61428fb49db738c411f8edb26da249c467898a9db7010c2329383124e2484467937b1db63d4c16a8303057a3ee438493811dd93b6e0218edb1e4a0962ab6c92526d93c9e00a802301b13c96230846306660d3c19587331e4d3b6e0218e3108ca0a1416a83031e4a0af43848edb0d3e3ede9c1937d0d8138de2578e7e9c3f185430e86929117265c43a888b1c3e391a445ce312ada0a1407e8997008621d41a78259119a232c451888b12ca3edcaef8e371f3238c402180fd050a0d3c12c88cd11163edc45195e102893e6608a8f98abc304340be8e389c6f564c2308463021a38dc08d872326d605143a5874d02ee1c861ec83eb0e4210d46a447218e82564c182846108c60f641f58d49031e15242d381bf115e240420595410e421d32aefce3100860a141a78259119a228cac98e59023657660a2817d1cb555b64cb88752ada56962578f1aaadb564c7a9854681470d6c05182589c3f04342598e1e9f6b028c4c54f5388c2118c39983690655265e43a86872b260c147188e191ca63d1c739803f1f6a3d4caec95a501460964143956c81471c8c08d847b1c6208fc22b88c5119a232c49b88a312ca14a4295936b028a1d2c3a685750eea057c3e285ad0322087c42787a11362265c02a890f040221c40518588ab4b03f401f8e532b4a38c2aecc0fd060a3ed401f8e311c823d941b48f0f2b4b0a1412c88cd11163edcab6c10d1c553ede02a817901113ed6199835b1c813d4e16a8f5f1ea60b447954f53807e564c7a3846108c6096c46288cd119623244b388a312ca4dec46c8f650e660cc400a802326d606a40da80d91ea6139c7a08fb5057a3b7a7dac69f0d8a10d49f848d98e46236243ac6871c62118423193272b52540438f833306ce0db443a8e531e1e0a1412a88cb12ca3cac7b282d5135a3d7a463c3010d2121d623184612a020ccc021956d08c61184a808367066656a438f932710ea397c727874b0f2e396a43ac46308c254041b683672b52185430e932710ea1e444638fb51e161e5c79b4fb58e3e1e444d686150c3a0b543498fb4918f1a4c7db40ab88c21194055487588c64c9c2309501066656a438f874b095e3eb2343c687008638c41449315119a24949c14687860a1184231868706665404720835b1ce51a1eac98f4708f6394c7188659051208fc230846308ca1a1c1949501065604540118e730e3e188c01f82b711123b7c4628937118614ac34f86a50afe3d7c7a084e989d25692343ce310512095472984651196231c4b28875097e38ac16a86870e12043418146879ebe38c432c828908c2118c34395d91eca1ccc198801d008a5776086808cabb7118423286ad01555766ac98f470f2a1c8c7878363135a3caaae7d37b2b9d26ae34f89aaabaf160426555d584aa574e9cc86c0aba34deca9455cf899602fc2d6934caa534d3434e9528ab9b033c18155cb88020002ae4d57f2b8f237c4499580ab8b13e44d055c38fd24d32761c4011dbd38c676195a71c61570631182b69f33046c23084632b260cc43998f98ab7b027404f8edf2b7a3d027accf590c6e18d474c4f599eb2190c75955bf8c361b8a718ce311d8556a623084632b0b04ac1985353a6a60602ab4d569192d55963c88d0d07f2) (ReplayFast.packedGroup 6 0x47c7428e770c6a00f49c18927112a02fc0db82d31ce1086631b938a82471604709411f813e039c318869d1cee00f49c1891f124e24849a288952b9d02de05c80e70432084429e84c7016e13cc08f852b0d3e048c70b83ff27fa21cc46f8f4b1e8a3d5c497848a82471a7c318809d048214f405c812304ae3e047a28efb0e5600f49c1891f124e24dc71a425784ae3d2c2c0848b125a24e47098ef684af00f49c1891f124e24849a288952ba1048e47b8f56823f039c29e84c709e60274120811f1f3e3e547c48f5708f61a9431a803d2706247c4938967126e22ec70b8f03024a1cac294800f1186153c029865327b23dd208fc0e70a7a131c279809d048202e41088219016e20fc41b8845023e3e047c38f450c6a00f49c1891f124e24dc46788e10c1638d477d873306ea385c21282d727d63a943dd8257078a0a240914e358a7a3e0423d8f870bce17ac2f681251c2614a4007854f00a63dac9ec847d285e188476580551c6a011c01684ed02964c8c2f8875d18e616b46ec48e1926e259c23d809d048222ec70b8efb024a1cac294800f1186153c029865327b23daa08fc6a5023e3d2c2c0848b126224b447089391c263bdc45d8e16823f1a9404e8635007a4e0c48f892712ce4d1444a848b1176385c77e8e3f1d52047c05f880d070e06a422a4e3f85ae3cd420093f09c2f1ccc0958375065d22ee1ff93fc89e73b8c25a8eea898f14f405c85e70bd617a415f84f30a5622ec7a88f4b1e8a131c7ab48bb81ce22ec47bcf8908ea4fcc48f93450d3a1324490937b124e225401e863126b639a245dc47527e624849bd8927112a247c9a2803d01ce18c4a9482b91d4a0aec08f452b817213cc2f385eb0bd23e2c7d98fab1f2e131e2c08dc31b9a15bc602411f807618dc48f8927268a24dc44a88cf1c9a4c541498289052a131c04f80bf017a03f447b8f391e6a160408f44c79e660cf4091411f8e82384c08f81239d963c5477d83ad264d047e709809f098e02fc26580bd0c1603f411080df0a56047c09188bb11ef06dc71f94171da522ee2ee8e1706be23dc45d4f5d89ca4fba5efd58117be120a073c0e71eb9507611588590bee50743d0543f82be08ac2b78853287e17daaf5c3ed13613e9642c8be89ef701a49ec40e781ce3e9243ec87d1245039e073849d1ef557a6aef8540abcf188c29b4e379c6e249aaf2c5e90bda578e05a86b709c55786399832e9c8704ec2a340e78bd617b425b849300d2390a071c0e301ce21c2a64d4c90fe5577e2f585e91cad576e2f585e90bda1244249861b0036138aaecc75d07f9575e3b58816ab6f0514ad2d4330e99536607494d8ab3f02f44478876aadb217c2365553846221843e285a90872556ca98d4c90fe953de2f385eb29ee15c42bb8cdaa9ef3e9425f8e3ca99b019ca4ac0470121523e09685369caf12049e3464d8c9a519a725ce57285e392a9f7c5e90bda1aac26d53dd80d2124a3fcc8530ff14e3e3ba815f10b60fac2398915115224fc4c881850ab212b43d0536b8fba06942124bed887610d45f6536190aa1f14a664fb78c763eda9aec42b068e4e827dcc07329293ed643487ba8f7b21943de4f25a7ba0c5a78bc203291d3c1e435945a9de31a4434986f927ad3bb63348e469db70bb49dd448b813e575a030c8c3013a09044b393fd055611ec49b88710a5614a40b180e504de122c9d0890300c13b3e18b88ef2af93ae675c8345068e3f6275ccfdf06b63fd275ac09f0d3a4d72758c6670929224645088909d4f20f42ce4ea3875a0ca274fc8690f663a56421871c9d1b4e3c7274e8786b206c49b54e6f86aa06c49b0825a9cdb1adc2704e69813e02f204dc47b0246026c4384e5d8d3a393e38586c08993027c34e84c891b30d6446c81b1130e228c9b54e47875a0a0271bc8a5028938769f794449aff1da440a4d0f8f1e54c2683c01b09bd33fe01d80351f91181615981a1083d0b66092833d062e393c12d40018002181412a88c512ce4f4c16c40018626000447888cb04a5230601f840102320ab446e896711e2231418b860504b50fe6a25938285b30c4c188860b00160ab20bcc179014639747238d071a1e0b6419e83431cdd0b6616c84af1e6d0b666878e3108c6230416c83992b4a0fe43d784af09623e82460c0430c86096c46688a3118a233c6878e3708ea04640a38145036a23042578f9c91831dac3b293d3042a211c23285390aca35fc7c7872b062e0c542008435085a3ba44608cfe9aff11842be85731afd343e32180431cd23bc41aa8ece85b31184104820f08c60b62683ce1d1a950b6616c8d071a1207942eb842f1a1d39863218e4d8086096a723c1791cba028c1688e4d1c8e0d0c6a54e5f9a2e1e7270ece1d1cd20d6c7834e5d82f2028c7298e5d05a2394a72ecef51c6239cc72e83991e1e118c1fa83fb0eca0e4a72ec119068600fc16a8f5f05a20af431e8f2b1dbe096c20088c527a60c4272cc6410e4a0964728c3151c9f4f4c4624e49844653da70ec34506863a1a709c1250e5614aa460ce31047e1184232826d04d623044388699012e0ada6a6c00b062d352e32180431d9d345e48d899882f305e474c4c4f89ce567a47ac31711ea2302050c85b08e5016611f80a100b2003a61fc38708a9153623084631a92353421d8c4e85b311842318d071a1210b461f41df88c2)))) (q (q (ReplayFast.packedGroup 6 0x1407381630a965794733869f0b0218c423f85eb0bd239dc2a3847527e64f1c48f86531cd5058e002811f01ce22ec0b185391cfa11ecaf28e670d3e18c473b887927e5058e291811f1cc6193c45d80052bca399c34f80e70b0218c423f85eb0bd2058c73e93c70e6239ac29b80151cee11d49f98873123e1004738864d04c1058e625811f8a46039c0b180e7117618c400295e5023e14ec27982d71dc60b1c7a582410d3e11ec74642d781ce22ec002811f096a0b5a279c2d7096a13ca16bc53b05ae3e4c391853f1f6113ce29d8f4b0e4614fc7b442d79ea2579477584750c62090434f93f3123e230c32c86570e8d047e07395e509e6039c08f871f0a9e38249e7892f1f61047e49c80e70c6220fc41b8845279e204c3d98b1d1c260b5c08f4b1d8d3e090431882c71eae3da43f48b1d26dd384e23a869f0482384a704c69f048218c470484751356047c7ca87231c2750249f94e098d3e09043188f4b058e3d5c23d87e90e464dba49cd5e501ce24e43c98eeb1ea23e7c4d5c47513564df49f9493981ce24e47a8849f2bb63dca49cc0e7279e24be25a8f689177039c45d80048b0b0ccc1304523800a039c2918585117524b607e8f3a91c3008c0ab48bbabb63df42548faa8cf7225479d45858a46161434f809d0076039c31b8849106e1c74727896912de259c44982ab1e760b7407e83028bcf38242d58e0c8b0b001407395e509e5148e07384b10bd200142f686ab09c6025c7ae803b01ce18dc73b8f570a46224c46693150b0a0a2471794cd1d8d148e01d80bf036e0b4c79740db8256055a05bd3d30625001605b825701ce036c29185e711c200140b1ce9d096a3aba002c845106e1ecc0b1869d000a039c318853b047a19ec23c88c5119a24949c18f4b1ed20b1c39188c28cf7039c0b18631000a4c541448293047a1a7423c80b9109220dc38e892d09de4e1445d8723125e19ec33c8dda925f18c474648bb8a763cd445d8f18925b18c42958e5d09f225a49a284c891c302dc29f82568bcf00140b18ea50a7e039c7c688e10bce3cca470c53b1f021c8c31887eb270a0d5cac645e78a763e0407386310bce22ee41b884506f21ecc1fe45e79f1a1c8c0738f1505261e541a895768a4702dc12b80db01ce058c318853b0bce3e0429188e08bcf02dc12b80db02c61a7404f853b1176001407386310172179c2f49383124e248444a937b017e1b140d487e1125922ee07386311e8a0b1c7a58479279e3da439182cb05723cbc45d8ee2925b13bc2ed48e188f64f3c16582b91f1a3ccc773872311771faca054005807a3d1401d803d02c63a7434e8007000a039c318853b058e3d2c9e78f690e464dbc3f582cb1e5d161631b939482c7039c2588f6281b702dc12b80e711c2058c06d863511ed058e01e88f681b702dc12b88e1125a249c45d891f11ee248c4b2893701ce0b3c44a853f08ea14ec2d385dd1d223aec7548e151d4a090c092872b1c26027c2c2800f0a5202fc05e80db02c608844418eaf115e1e4c0de83410e9524b6470938311ef0b3c74e48e18a7614fc01d80e70c6e23847c68f69013e4e0c4938895119e02f498a80fd05120a5476b94171c89238601d80e70c6e22ec4709383124e233c10c8357068a0b4c77948e181ce18dc11e88bb1e8a3d2c1638ef708f21cac1a28219118a230c35282bf1dc522ee073883f0422577c095853f059e0afc1698425117608f431b803b11c22314466892527063d147b48f4b058e3b8c23c87230d4a230a470c03b0c6e4c5410c88e105260a241998f291d463b5a470c03b0c6e4c5410c829305120ccc1ab83291e1a0eb476048bb8bd617b474e8ebb1d523a9474784750c6a00f4391938304821a9448f88c30cb2195c745942f1d412226118886108e61fb69d3942a84af039c12b849f1ced194e12188c30e561c9473e85391d1119361b583851cd63a2412194d684af39dc0738e790bd617b425c849300d2388205bc0b704ae152a2c0c5eb0bda196432b8e65285e39e2291c5eb0bda196432b8ecb285e3daa244c523091221c2163c5eb0bda196432b8ec7285e3cfa12bc257016e039c41b85eb108a17b43d982c71e8a3da47a887930c9a16047a584a90a9e3cfc30e84908c9b3d442f385eb0bd237dc701856f18390b1e05b825701ce18d401e9383124e2484467937b0ca60b1c3ca87931f0e3c7c3f6864d1c7a0a3ca7b464d8c9a3abc1448889068a57a4780464d86fa1934ae18faa8fdb039c3a38ed1299a12b471e42c785ae0b1a3a3c5eb0bda3b44a178f728ca7039c25a8fb08c13019c04842d78c6a182432c86570a56150401e85eb0bd217b424093c72706248c4b287470e961fa43f68653285e3cc47be8ef905ae0d1475046539daa3b0475e82d7068a3a2a295c5eb0bda3b5ca178f7e858f00f431a84750bd617a41638f8d2706247c9a2852b0a8212049e38f090486230c34e86a51f760afc777454f8bd617a4a47452b8bd617a4305871f0916523c7cd42c7807a18d49c1891f124625941638540898f04ac19742c78c6a11d42f585e909024f1c09685370e3e18543a3874b0fd21fb419994ed098e08f41a288c31e0a3bec77986a5058e3b62263c63508ea3a9475b8e911d2e090c46186a5058e3a3a12bc0e71eae12d47cf411f8bd617b432c86571da650bc7ba40b781ce02dc7418e7b013e) (ReplayFast.packedGroup 6 0x4ebea5781bca74f1714a4444878106121a9cbd3530f394e563bb9558a71f0c6c9bb538b82de0f0a9adc83510861eca7a2c22b044e2d4a0e1c1c31e894d561988390a64701a4282531d8936468a981c31b072549ee10185a09c9708cc725448782be121c9cb81849df316bc21d8ef8890f15f40af8486a28f082c1e14487890e41ce3ba85589e674fec7995071897212b48cf4fbb80864e0a6cdc50f1b353ece3bb83d90f413ec63b6865082c708a409f843702c6060a7d5c13304353e7e323906e9f37010c01d90e29f2f05bc1e04f95808609627c9d08d25ea12849814f8dab1623227c5c20526a13e26882834522253ae68a3834324f535fe0998f309337088c4a3c43b133507be4a3891283db00ec79d8c4d2629070e1268eb91fde0d0c81e41c1838207b40e14187907a20d46bf4183830e07bc0c14f8783ea06f27c0c35b1a953dfe42d8f749efb0fb45fd4f7b80de0a027bbcbcb19820f446554f75845252ea7b6c34721e13dae9a083c29ed314c401645c18b82204a7b1cf63097a12bc7fd4f639ffe12cc8d04f5d8af22fea7abc1a5084d3d2e03993ba9b3b36742868daa9db31ddc9aa8ed89e8b3ae48034f3984523cd62378d170f413cce840931d20cd3cc6208832e9e5f004c00d80909e53213c790c77702ba4e4a78cc06700ca0f0a78ac34722a93c4e9be84829e1b14ec2b04f059e0a3c347fd849d1ff93c3625584b7233d3c260ee94529e0b3ffc8d084a123513c0e75293291e753c0624385589dfb04ac1964efb895a12e496e4ef9a8564e9c48e4ef780d23ac2779c23303c13bbe03484949dd71c9408c83169dcf04642f34e478c2a18441d68e47003a0cc240ec2471039022601a80889dcb18f4aea42d98e560b6270ec03b1c39230619f88c0921710e44854e898af23a22737c22d1cdd3b8e2b8938e9cb30d1472c48d98c72236276dc2252a6d3b6611394e89cfb198c73e4a05844a28123a3c5ab0e8d1ef623087bc9daf0e04ab34e8780723a1a76ac63b26993b4e22f95ae81a717540694ed1844e515a766c45f275d22061be888099ff010c67f4ecb886a5502764c7d32a7d3b1e2e385fa9d83088ca4e4ebf8b8251fa75ec5c329813aee23a93f2931708f44c5491d90c22472757ceaf1d6e2abc2168a349d6f10bc21d8a1c9d5f2a745668435143d3aa625284b1233d3a9604e869f05553a8e2c684e09d431e3ca684e9d8cc619944264e978cd23b6a747c5bf1d1d3a463bb83a89a670abc9b545b98b7234ca747c52d1d1b06742d04b8f971e146c2888de8971f2e742868b8e9d170d3c1a990069d13021c1ea952e9d0b01c42494ba1974212cc25392d8974341c424d90669727082c10281e297232e4c5c885110a3a37aa5c8cb931722143c5d04e838d5e138a73ec6a70c8a18b25c9c51b0a3214345c94e7b80da086a6ddce7b170e14446dd4e7b8a3614345c04e799cf2146c28c8b889cf32e1c28e8dd49cef14446cd4e719ce2448419e90fa9ce30d5419f917c9cdf11ac9e188849cc708cc076821a9cbb398c7378e5d094a41aa737ce6f1cc712cc7314e6f9cba4182735c3f304f9399e25391aa9ccb4b7c1a2926a9cc712fc25392da9cbb12c424d90729c9f38c414482851e4122069e793d10c923dda044c28711020222726d4db065d392e2f680f1043539161148180940b16ac2fb4a03940628143164e3f844608b41148b1e8bd315b42f44e3595fe15bc5884e21860e0d7a704c6fd0c5926262da93e6917720f44694879816616542704859906a20f4409484590c61eca41fc233019a4f3241bc7650f711d1e0c8864e8ca708940de464f844a06fa326c22329a9038e06f80e3111a02f22f4c8592a59179e3928314800b12a4002458186d20cb22a7c7310a6d14ae399876e8a4724f44c643858c9e0dfc13042c786f60ff2002c747000a130441f4257a6be23da002c0050ca6193416382d11e61001632682571d920b1c79883851d4218dc0338677000a148c7be82bb1dca027434f8e4f12d225c44b388cf0556086416e8343069e09ec45d83ad106d148e32682c705a63cc21c2c3852ac10b1e32682570cee148c3298005007206c41638ea1108a0b3c45d8f7d0572572477242c79c42187433b8637058d148e3268e210c360b342c08ea11ed618dc16a8f7d1cba25c446785e7007e0d5412d42c78a460b1c164c03f1cdd0b1e2f585e9022a046c29b887884af388430f852b058e193412b42c78bd617a4391872510f24f1c45d42579c6a3a8411e852b0c66388430e861b058e19dc7048989000a095c329854f0b0221e47b5847b11861a9434e8ee505923df24c4c52b1c6a3a841ad86330e8e565c4c488cf1c7d382631989810bce0d6c7044e3f847a262c2f34e359d92019c711c049012138867bd8f3f096a1d1a70ac11b2af1384e1bf95609c13565c3a34c4b99ce2c762868cd68bcf3b2433b800504ae179c32949398a6e151a497c3ad065a007472348bb8bd617b445d48f7807e0512163c6590cae1d1c25a82c691773be4a178ebc90f317ac2f68ecd285e3db2422c64f06e6519a41fc5eb0bda38cca178e22906f17ac2f68f13285e3afa329c5eb0bda392a326c5eb0bda4f722f3c10d282d16062f485ed015a138a254c4a9093e3d42279c3dd05af06040b1c8ab08dd047e2f38c90800b148c00280e7096223da002c11f1176)) (q (ReplayFast.packedGroup 6 0xf0ab57cbc319760f44652518dad624634b579004ad635ac4b578285202d5ac6826828723dd5abe148828b22cd5ab6840901105123ffab55d3e12049331e6668513198d5aa681493e11fa55a3eb47922523760a1c846568fad1e40141449016ad1f0a54b4756a7a08e12fc95356a5a8be58fa077c0ef02255a8e118822518555a860438184ad3f143c28c8cd49dc708a477155b5814a56d2809d01320020a24843569da14a0a1c85b569b85220a1c8f85699851645a29d2c05f27495a5e7e082891fa55a56852828f213d5a4e8db828f22c55a465e18cd107d632eab47d167051e46ea390c76b089e20f441a8720ad1b18dc9855685a3da5a148018ff1051a3fdab42d68505260a1480a5685ad0a412a8f6d1ed052e0a2c1489164a3db47b48ab828f231547b614a828723d95a2e31d863523755a2631b863d0c864bd2b43c66d27755a16144900aad073b9c8e856818e4a1d32b3fd02905124022b3ec7230e9959eeb3d905b1ff20a24806567bacf646641479158acf70a1c14a91fcacf31d7c349479f8d021e7ab3bc6632ceb19143485673996e10b46195671a08e461c14391e8acdf113cabb5651885a5942b36ccbf186210b465a566b95ba59a628c8ae0accf0fec1b1938aaccb1bf49d695feacc7143c6635661a3d24a9c1479046acbf597c2bb85791799597e5e4857d19d159763af8844acb71a143418ddaa2e345c4147829522a545c68b882872399590eb219021096240a2b21c4bf2c855966b2c905b09624142b2cc4bf09664adab2bc4fd27793eae1258faaab130274ac45655807e3f92af8c63b2791360e6c195f0aca7364c28c8d90aca3063c724564f8962129494b55f98f961622af8d5f92be11e7e42d879f08e55936118964b8452281a6cec1910b56194a6cdcd9d0a32366ab24c85f08e5591e1e983eb17c535966b283d1183d5916336862cac8712cc923564182a60e52b1fc85f0e1958f641a88432c771d7c3da56398ebe1edab1bc85f0e1a517ca365635840a084c08956338cfe1c326c1d5f90452088c5da4c5b9b0610bc21d8c5a9b07360c2168c8cac63033c27753af826e151a6c4c7c7031e4ebc3fb4c93aa1e176a62fcc93085e10ec62f4c93992610b46c45355a6aa0e52b17c453276558b659f8b7eac5716f44095629886635a2b13c91312e65552b12c7430f3e54925afc50d16bd1e7e68b879eac47240c7654b6d88a620f441a85d916d958860a981e8a977054ca5d5357909e15ec9ab4b6d8dc2206259fcb3f168210d45b6532da65a534ab0fc2050bfd58762e4881698d710c42198c6aac371e8c60a4b3f885e10ec59f55d7907a20d42e495d6ac331a9c3715617888a1092b0ac6a72be71b743164fab9f5600b20c3c83d2be61b640c3941e8b6f16dc4095613ac2658545be83e5165558561ee83df1671584e5b48b5b07d62c929aac44526a9573e18d95cf084558463bb83d31e69061e2278186ac1f11341c6560d891e01d2980c4a126012e5e2868b96927316ec49c4e779cee2de2ad1c017004a0362a56c7ef08854f6600895a2a62b20f441a94ac9e6320f442193d8982300ec98a484b8a32143c60848499096212442183c304363eac7984605888a0c6c30247578eae0c7c1c64fab909621240978faaac17217c237560981ca21c2b03c85b08dd53b623e94ec9ad731946b584351b5d58162178c569afb10b46be5603907a20d42de95d6a2ff3be461350ffa1fe0d1c8bf56018e660cb2a76c47f29da57fe0788504a24b0d148924f3590b63cd2076c0ed00e93ce642d8f38abfb14c42b255fb9bba16bc63a55f9846208941158bae9d733ae48d855f78d620adaafacea118294f9e33584909adb36cc63384351ad9305e9f38c06982b305c60a55f3889e1d5c6d247a3a8ae1e8a630c42b086e10e463055f197f2087c63255ef80360adaae1c7332b8557b6af695ef162557b62bb95ecabdf15ac58055ed8ae22beaaf4c5ad1b9957963b38858abbf088c21b954129e606e2a7ac223086e53d4aa054ed8c3e53b2aedc6af09bd029e05480a704355756036849489ab0c1c26a55d1860a4e82ae7c20b077d570ea1785469ed312047b455af82de50bc1e155978492092c55e8f57153956367c38a84a65b4cb4aaa5397827e087c4278743272d562e0ac83c297d316ac0c88be89283250448c5353a6a61e82abcc571178d348e2878d22aaef1dac40a55618cc61a42aa0c223086e11baa9fc61d0c461c1a0c0c13f086e087c2378915123222a445a8180a72f05743bb9396aa6f0f745b45535840a1592a96d559122153a61df83bd02d64eea193c83d10860c9ca7483c29cbf0faca9287431cbd54a62978564812b082c04a54f78eca5522a76c6250e0d53a61058426a9af1484a9a54d58a6613342ce54d18096055a223c19b088e530618d8422a97717540f44f87848e092c1de41819f0e0602a57c6630d1938263808e08890f15d41138486a93b0c8c21142d787ba08a416b548f907a210c29787590e7d0b5e09f843705ad51fe29794678aca15840b68494a8af120423e8560a85f092c240873d0c59505e18f83bea8174d9c1fa540986b246d29fdc34722f9126624c93f380e20f0a9f7c7cb032a161a98ac63d26294fae39e85468f474cd42b3479f8f46207c3cf53e78afa375a9ecc5a5041615a2744c15d1d114f1e3e281910fea) (q (ReplayFast.packedGroup 6 0x3d9c0968527096212bc7d14527825a3d6c262c4bb1e9d04b609684c51e7a128c7a744c5825a192474d84c51e9216c473a85271276233c4c545b1825a16c471684bd1e9d16c603494948a4b02b401644c5825a3d3c25e8e2d00d21314a4a8e74898b04b43248e9b131604b43228f610bc2177c46684c5129e16c47aa44c58c9204b474d803f06b619147b08f4f097a38b4309862f118a233446588c9268a224c4b2937b098a3d0c6278e550a4a1fac7968ead2ade15f470e800b017a03f40494ead825a19147b0862f0c161b0428e8f3b05763b82292c74d0c1651ea096c6490c5e12cc257849b1f5e38ec7b88ead1dee010c2928f9127061844b7c80691c36186430b85e10bba177c48f8927268a233c2628f8509fe262c7408047025a00b405984d109b2086c6e68237011914962f085e30e46149424145b18fd216c27d7c6451f511496a258524898b17942f0869d09893d9e7d78f668a4f17842f1811b0a4d377e2848ddeae4721b49bc4faf895e3eba044c0550a3a0222b90c72b06295b5e2ec96d6ae3f1fac31c86be816f0a141cc82530002231430580b6ae3b118c3c2884c9db315f476c55eb844e0204af54fb38afa3eca736c0b51cd95c6e039971c88a3114440d57178d161a243165243ae2e0d6c1a2911ea0e3490c92384ad2041399eb8d90711ccd5c763398494ae37400c7fd849f1ff95c663c58566ae2f43e41a39178ae2b186c3098692aadf1904ab75037a06e40d424e90328e6b1ce439a884cae2719a414057118e5e1cb442654d58faa5352b87c7d3084d5c360a5815101e55136074944c9e3f10ec6ce4f1b9e3e3c6c10d570b90c208c4239891513221dd433f87a0ae131e043bf862c91570f9c45555f38d9e57cab83c7750aea1e82b82c5c90bf15c0e3c187b2ae03084c28449299cd224a4264552f922a4e8a455c0812a5e22ac9d1507382be15d4839550b844e542a40fc81f08e545ae26c850a9edb3db48b556ff804a1382b7ec74f10895bee92c92ab068a461ab7cc55d00e2125ab7bc7830acd5bd621d8e48ade718fc4a887252b49058e1ee8162ade321ac2fc56ef8d56138ab76c49127ce5bae337884cadd33a743465301a5de4c0484256e790d617fab72c67f193d5b8e12382fa8a9f152c2a78542adc301b42495399845a11c29afd3992701096601f825926be050ab6fd6db0a055b7624896db892e01b446956d980d2023a3cfc3e90f3d5b5e22996d58dc2206ab69c6b309b55b46418883b0f6d5b3e2eb881a9ed705bc75093671e963daab66c76b10355b263af968b889e206ab3cc75d108959be3458689277d593e00d84e0800b001407355ab8cce1a4211ec23d050e0154ad58252985310bc614563d88fa5b22b0dc3e7079e2f926b5cc2b198a10d46584c91885e324262dcc5b1ad50be617c95d6ac07380470685ad191557c667585ad18615626b27929d09364a9246cc03911b1068615981a0aa53190cb4554ed8d7657c2a73c7872a514e9e435946a9f571f449d34f978f1e3e5a7a5c6731e9515462f0855081c70264071448988ee122247ac24311e93bc62f68ef08ed31194a73427facde0b3c13f9603089e1da4b1e86d9021a20d4a3596c31e5e0ccc07e88430216044417e82bf2bae53b43b58395071a011c7d589b300d22674b0d95888ed320f441a86632cee20543b49678a3d34a9c8c3828923d159de3879676ad975b2c149828d22c15b2e8d8828524315b26335862cad235a44b6596c91b295b2e1f483ed17e556268c391e921964a9c91a803b05125622b64c3e71815580e1809602ad8f005400e80909c6b5b1471a8a0cad8b5b14503857515f15b162bd856d1405580eb01966ead6f0a74b49c8d5122932ce6598c2cacbb364c6bb842d18e932ce659842d1975580eb49870504fe575c38086dd0dc2113c42196772cba1a9c79783fb2b5e580cb5b55afab5e4d9ab49c6e1106a51ac989d693262614346de56c3802e007c04856c1a59212c495a56bf8d025a92383c6630e0d580eb0184e0a3f34b248fc828923295ade380959d2bfd5a4e9898dd4a57f126c25892beac2b0614455846aabaf019cb435577841616822ccc0b30b32069a0d0c1a12c2d505e96b92010512467213fc30104fd30861f48c2084ff113caeb827ea43f08dc9e65013850e443a526c42d1ae91c868099693052a0a1c90f427f889e20f441a9577149a59dc13f8721108658d417e94ed059e5a14123866d2d7a505cb0a427f907a20d4227876b102e210cb3b965d07f61b8436e86a70e420bf4a76827f0e0e19ac7508c152d7d09feb5b824704fd5afe383866b1e6509fe41e88430e0209fcb5b566f907a20d4b3756bd8cda09f2b5dc2af2c2d5a96b529648ad7335441ea8bf8ac8b354c1ea8bfa989747e482b8287232929468f2903f050e460a526c44f107a20d4abb82cf089e20f441a95770ed62944b3b86e10dba1a9c227838d049658f45268721108658d4625899d0782505cb224c4b9086312c380942f0aca3054b534ca5994a0f445e14a51889e20f441a96b92aed2936528851914995ae6b3b88432cba0bf437086dd0d4e0fec3b594ed089e1c8441e88351086205c62587012d6e091c13fc27f2d0e0eb470495ff00363a8c39f4c4ba626312ab5bd63510861c041fd83c3063e092c3165673ace63302b5ac6632d67192434856b186d2) (ReplayFast.packedGroup 6 0x15a43988dc28ad33de438a808d0bc2177c2b48501160e2c247048509042637342678e2c8ad304b43238db88a033de42ef85e1011a2c1c5848715025a15a428097250a061cc470445019ef202342f085df025a20ac41185010eb21d543a88d371c0a380c60d857d1cbe369a280cf79011a15a42ef85e1160e2c2470485008ad304b42f085df0c9613ac6e645018bbe02347bc85e10e2a12342808b07161204b42ee88d3042e03c44268b9d0f0614746e68e011e7a18b4365971526f114067bc85df0bc202345838b090e2a04b441e872f11a6140c078848d173a14746e68e011e7a18b435484ea811b1c54046852d296d023638a8f79099a02341068501296215a2046c4cd09ae1c547bc812d0bbe3794046872f15ba11fc0968f850c59023638a812d0a5a16841058f61011a3e163238f5a811b023438acfa31ef2177c2f18af915f617846f9812d0e2a3e14a6a84cd09d6192c704944f26a53e167bc8f849ae3192c37147158bc2177c2f18df31ae217842ef85e31be61c546a153538faa18b426b85a29f53133436d84ea9f473de42f185df0bc24d4c6f94f79a8d6024c45d4f71899a13aa7b3c1a50fba108a7a7c6672b393cf632586470e39345e2398d170f353ab641d855b1bbd15a6078821704261774426856908fa123409685df15ba1f5432586470e3a39e22b4c5690b2e140a6f3c96927013796380848d0a1136e67568f789b331394b7f41f9ae221cc40fc408d8a12123c24688d309ae133423f812d0bba177c6dc808d0c5a36640fcc72d042a1592046c5df002e07e456e94c3011a22ea6dcc47f0e62163431685f915b907e656e8ae128d614744ed412d9b7204b40fc8ed89b331f5442688d30f0e135c31641f983f204b46dc8c7b906616cca8782050bf5131630e8621091a38ea0fcc12d1b7217942f181f9098a21ac6f289891b91303e2d985fa898b04b476c8db883f304b46dc84c51ece20b42f281f903e6208c2f18f3d1b3216cc7b485f92922379c607886d18f60fac6f1843b08de2464b1b88b50fd206f409d854a9e7b04b46dc85e3131216cc2fc85fb10da08dc5c1851d1b8d3b662d985f8825b2e6409687158cce3d6a096c12d1dde22ea096cdb9025a14b438a4e3b9c12140c28484d7042638b6b8c862c97332e647a7849b1ee12e6625184af1e791c566dc8f85099a1c547ad86672b3a22ea38ac5e30bbe2e62096cdb90bc6177c09687151ae313346e248bb91763d3c2598e3a917712f42578e2c8e2b36e4a5b85e30bbe04b49a9455f8416084c45d85a4825b36e46e1812d108620f427e8d710ac904b66dc8ed90426234c09685930a8104b67ad8dc31db2157c6dc821311a6133424693670bba0854426812d0e2a21a43484715898a04b47b381f30bbe1a3443287151bb2364460b8d591f521facb088dd69db33d6c6e1848d025a15943c186929bbf083427f85a49b87158c2b08213108614226dccddf1b7217842ef85e31be64d9c6b184c51b86380c76c85469bd317842ef8e030bca37a437c94af183615f47d14faf84664f3276cc5e10bbe04ec60d83d91f5d390e1ec8ed89b87377c7218dc30bbe36e42f084af097a377c2f18df30f0615940b68547292a38b26e1cdb90bc2177c6ef85e31be61e0c2b2816d1d023d3c25994951c7536e66dc8ddf1b86171c2a04dc38bc617846e154cbaa761e0ca9a53a9a99611ba6dcd3a92e56377c2b2820526a221b441a953b042636e2b95cddf0aca081476353a99066210c2fc9351040e4ea446985c72e5d4ea66ef883326a208142b1847d0bf251ac3c587830f0e210c09685e10b8e5bfc35593a92e595c16a79846eadff5bfc31653a98d261c727d7c57d1f5d3da643397049bbf3da409685e50bc2178cb9593a90b8e17e42fd883510d621b41028f5b0d1a199cb8c8ddea7533da4b9593a9106a21ac4368db9825a17942f08f5b0d1a199c2848db89eb713147ad53a99ed25cac240812d0bc217742f1946b26a25cb4104972f0df21cd446985091b862b642ad848d27522132b97c5e50bc236e2b96cb850a3a373a7adcfa3095e3d6ab95c2070bf64d4443685c72e5617942f0851d1b7203c45c2572b8bc2373a7b4c481025a17942f085e30bbe37cc6f48b072e56123c246972d01e203d427f8b9d0a3a37347008f692e5e18b436580d509dd3da62ef85e1160e178c7b48df2ae5b17842ef8dcd0bca17842ef8de92e5a234c2f18df32e5612345838481025a133c297862cae5f17842ef85e30a5e37cab96c5e10bbe178c6f98b070bca37a4240812d2e595cae2ef85e1160e17946f485e31be61204096972b0a125cb62978e08ae57177c2f08b070bca37a42f18df3025a084cb8c856710861e1c28197298c5a133c6e65727899e18b2b92c5030a0a210cb7cc2130ad1575610685a49733140caff86f9173214746fc4d438a06141441e8d42a96f16742cf883d289d3ad675a9444a8970694a5b53538b763712798cf310a051f563ea87d90c594d3637c88d29f5f20ac0f981fd10464d4a7bccf7909363d6a7c8c0f10a113e162f185df1b893d8642184fd0ad13d560348e229e9319943c3862c9e87199c3494f2d85da3d2a770c2fd1e953ab625284bb1ee13a6e1ab8d4a9ceb1c4442644c58962131272ac8690e3938764349702929f21acb81493b89fe57522d8c9692699149e3cb956e825b))))) (q (q (q (ReplayFast.packedGroup 6 0x118c23080011dea56447a3847b066a3a64051803b2b7a119c1998e31047e386422b8f0f050a094c46288cd1196259c449890d054e0ab417082df0d46000c135839d073621fc04d811506621ccc7b2800b035e08044af84690fce1102005c443017610fc3f3822d2725000e19a8e991c623c3c142846108c63282000c46706660cd474c8e310016000c78782850732095430180008007002c23383351d3211940018969011200ec01a8e5302f238ac16a810d07023d7c1818f650d3e1c24b8f408988ce0ccc19a8e9908c6096c4c28f591eca1ebc1fd400388ce0ccc19a8e9927a60484301860b04b6000c18b400b88ce0ccc19a8e991c6223144b393d3016e3c3c09080890c160c5c189800b04ca0a9a05bc399016e000c1884089918a0484301808882434f4c4b3846706660cd49fe82ad02f2002c1c0872f062d02261e288c527a6259c23383331c3238c423084570c161a84351869f062e0c4c0058161023204841d082a705be32c40448bbf04525432044c46119623d7c16a8e53066a3a6470c8e3108ae022465b830102062d22044c85f12be0804114808888cf119c19a8e990d0e0d0c1a283371ce63d9476b8f0e8d0f119c19a8e991c62118cab38f0f050a0e6464b4467866a3a6423084631dea39040519501065600ec739871f06b65594ab7436b822a1184231959106520db47a3811b1ce50cd61b58ef50d0e3864718846108ae118c4118f0f07320b3472982cb059e0ae44158f2b1ebe3b7c6a483352afe119c23482e105be237447883110626048408e87290e4e4e4a411c36b1dea2204739811910460ccc1bf8f650e4a0dac77a82cf05720b344158f5f1dbe3b3c7294823910239cc1b58ef508c2082410782cb059a20ac79581e11ca60cfc0d88c408d0f22ec41186871de9208e45d82cb1e56220473984610412083c23282cd1056208c72948bb91760dac77a882b85960ae47618f2a86d7028c1678f5f105655d41b58f2a91773c3c230846308ca33d467b83cf1929224601c81b1017d20b631e95d3182120ae23084632b2221d43038f471eca23647394827886a35a2411c1e1036230e2293c46108c60ca41ba95a91eca1c7c293479d88c2118c1b383288e5f1c947b2472d87323bd238ac229045a2cd2365d5f31029177634f86c48483090404e88708ad322440a2455f847e4e92292cbcb186604fc64f45019e9603ecb8d44c58f061582223c7610ea218b20fec2330196079a0f9c667092104b60228524811b023445d8f5b1dee2e62069d43b0fe90236365808d1066157ca2b812d03fa034c41a84c5088e15a42ee808d1066157ca2b81fd098a04b40698835106207cc2ef88690a5a3a3c695950f0a02082c26b94130c5a092c5888ac1140e15f45488f5b084e3adc33b96108bbb0234419855f28ae07f4262812d01a620d441885df0bba219458a852d0c5a135c28045dd888e0234419855f28ae07f4262812d01a620d42b4d66b0c5a135c46980f11cf1111e046844703f9157e0fe808d088e178c2ef812d1b89111e2dd9460825b07f44c4808d10ce21b42f184470abe371c6c68dcb0b6604b43a0882703e6208c2f19491180631bc1f5843b0ad25324b03455f888e07f44c4808d10d6178c6e4444783fa31ec04641fd811a157c3c881fd10da1a547ad41fd8bbe17842af81fd1836177c2f083ed19bd07f62ee855f011a17842ef871503fa38144328da70ad238020fec55f0e5a266448d898d11f6177404688310bc207cc0fe85df1b4e111cb0347158abe1cb44ca897b0bba02340968741105a209c2f081f303fa208c2ef87152c66380238ac8651c0a1c546d3472d825a1d0441588230f3a12ec3cd4715906226344c7899911f625cc48d87f3088f556c214843b085e34dc6438d812632111c1828e911ac517762af808d105a17840f985e310da17746cf8df50ad219fcb5245dd811a21b42af87910d962e647ad848d0d1915a60968741105607cc411870b1a2d157e04685690bba157a2b4c08d0ad2034c41a85e10bbe2c245838e0310d23804365851d1b9a2e740788de52e4e234a2eec5e110d636a460e83e719c515a62f085e30bbe37cc4358df68abf157c0468839106a20c409685e10bba177c70193590f5a3c8c25d8f1c8abf02342f0886b10da381c28e8dd1291a2e7a069c08d01a621b4435861d0c2a1a347ad40d38abe04b4398862b0c52023441a88330bc2178c2ef8df30ad215949b3820b040a084c6b18c1b11a6134499a87590eaa1d440698d371c0a380c64383e50afa4e5a2b4c5df0abe17846e6455f825a1cc4046883510621404266855f0b42080c10585fb0bc6177ca738dc48abf02344188835025a1cc428084cd0bbe16cc29f85bf0eb21d446398c071a4e305c09f8e808a03140c6ef88d283f35be4284408d825a3de438a808d0e621cb428081f90abe15920fcc12d0c2a17743a881f91eb619dc6f44501825a023439887150bba07e427e8dc2811b1b2c38a85010e5e02347bc85dd0bbe15a42dd8adc8e5f120423f847d1e6115a670484c51c761f5431684d711a6085c756884c8a03023438a8f79025a17842ee85df16122c1c29c8dc3091a3d6c3658e090c5a14043c197148a031594109821511a61acc426408d8e2a3de409685e10bba177c0468b09160e14042b4848d09fa07e4b9486cb9f0a04b22b4c715025a) (ReplayFast.packedGroup 6 0xb26ae3957c858b01ac38f42c18c924f42137c6b30b26138211fc5932da5085e1a2835706b64472104c20906860d549344209a2720cf489340bf831e10d40df40a38df2123c2844059988631846358c5480a7035c0f3400f8002003c7d382cf001e3e9c1698f371d56014c77f833d1a9501561a28d4a80a7118423180531f5a352c199835b2a0239fa029c0a30c86118423187411c2e1ccc73f832b1f320dbc1648f36801f1184231800f1f5a014c77f88750e663aac19583331a95014e02c88bb00b202e40298ee90c7609340218179017e096c465890d00aa06a40ec81db1e6e3e7420094ac80ab014c774863b008602fc12d88c926f6016405c824d02f2003c7d685dd0fc2082479b840100a908262308c3e817f016405c824d02f2003c7d68215042e082410783371dae3c6a02cc0531dd21a7c31d84751c62396c01e809d00b23aac05f81a92b0222344498967119a55f4752823f04b502fe0298ee91cb6016475580bf1e6e027401e869f0c7611d471882c112ce55f4752823f288a2334464889326f602f428e86c0847f08fc1858309118609bc43842c188c223144b4825b0bba0ccc3f08454817f55fc19e8967118a511202cce5b00a63ba41658f37080221ca029c053007a010c72d82c31d55014e15d8f3708ca1184add8f83001e3eb431d8053057a396c02c82b91d55016604f869d067a5114a3d88cd112602fc21a80558a7a0b647c7405385763cdc23284612b763e0c73f8119067e014c05c82c302f1014e31d84751c6208fc72d809f036202fc446889310e22334029805504b638e47118eaa801f18ec23a846108ca016477495bb1f061a741628e5b007a3aec04f891f124e248c9a288a5119e259426584c909ee003c73f898b1d56115c1ac82c11e6d115e49b869d1c6208fc70d845703263bfcac98f8f0e46046c294967d0b061224461874b028a1dd483987e50cb656e20c9d3d3047e1c9408c88c310e209c42f3400f919e38c411f8e1b08ae1f9c755804f0c0e3bfc39288c30cbe196432e865b1ede3e8477b8e3900aa003c09281930b0a1d2c3a6884f0fc61fa4a63895e8b0b19242c247e788c2118ca228333068a1f9a162c2c505863cdc74d8eaa80b3016447d88811f1d016634f863b1c3638c422b8e7f11fe3aec41180591d5620ac77f48ff9cfe1a7c31d8e1b1c62115c0518eff26da01661a381190e4a010423a823f123e249c49193d31186229402c89650bce0c5c32d8951028a1d2c3a6818f080a087c79448fb91fe23ec72d48ff935614ec7ce48fb904622ee1668eaa9103208c755882b1dfe1c9409288811d760b3472d48818d3e18ec23a8e31047e247c4b388c3059a396c04e8ea504de00f4438482b8d3e18ec23a8e31047e181cac980a31cfe3e3c01e809d1d76046c391891f10e2259c461826f1d49208e23084631a960ccc1ad83451cfe1f9ea808efe8e5f439c24d90de8e5b17aca6e47298c2a1b8a393c54b1d46151a38fc6690d430bcc9dd4687815a141c41a946a8c6b1114699460d88ba057445c454d8416108a293c855032216b472444698f120f041e1831f07f9119e216946f031e546a221c7d7293911061f493a2887f1e143dd41158c7a04521f8d59d1f210fbe30d8623065e53a21cecab3156200b21cdc9ff13fa00b21b5c7752ab22634b834335830608a4a7f4315824a5c82189c6ab09c10c465f98d4f07963462153d2b7094a4aca135c249048a0b6a12cc4ed2dde13d2129c24d248649d41a19142847b190c31b929c835f18ec31a863f261505de01d825b189a02ea0b0c3e91ef9048661283e71b61045601d8eb4816f186c309868e8137188430c868e8113189c30c86e280c30924b71400d9d423d2c7cb400b8f0a0efa004c31d0775000e41e84228003118c22b8e311c3208fc19a8e9908ce0ccc0008f2b05760b44169844d089e3b7c7298f5f2b7a00ec34f944527c2231446682e112ce4f4c156800b1eca00240018f0f06f239cc08c85e7074209ac132887f142a290452a81ad08d61f94a9640038d3e51144628967055a23249bd88cb11fe233444993d327c20b7c170863d00760a14001400980163d9419a8e9900023cac1688e5308ce0ccc1698f5f288a231431e82bb1dbe1a7c01d95bd1c6208fc23084631dea56441b58f4708f61c8c11e806080071a7c20184050e4a0e6418a800d0012047413980030112088c10f83ee811302ec1168c508017000479582bb1dbe0b4c7af869f05a2394cade83351d32119c1999445118a259c15688c926f6232c47f93d31c624f8416f82e10c7a00ec227823f1c32115c231836f070e0dec77a8e731e1e100c2028119050a0e6418a860d0e4e21c402d8003035a05dc12c4003840224644af80031aae51b435f400390aa213c1f8400188ce0ccc19a8e991c62118423280011dbe56ec15f82bd1e823d7c729869d0c7a5114ade803b28f623343f087eb11263d9444880bf1ce606a421a838106ea15343968f0e8003119c19983351d3238c423084630002100477a959101463d1c01d80031eca3d4c70b8f0f1ce60a1412988cd114638547a64003866a00042008ef501463a6401d846308c256447a384670666261446688a31d0e39cc1b3812b1e1e149c7a6400188ce0cd474c846108c6000477a959101463d1c01d800306ce3d4c0448e731eca23344518e868007)) (q (ReplayFast.packedGroup 6 0x128c830498f9a22263c21a8d209527092c12487dd084d0886111822113ad2a2e2d787f6945738fc2354a258c8a1b8a507c4ad252d2826821849f2095280e25084b9254927d6431945493bb218cb1d495f89724932314c785078118963e9844b1b49187e41d88168c2f215c33f8e428b3b08a4b2445498ba615222b8c5d30a8115b68789115068a4462240c15f1c8911fe478831888fb0f841f68b68870f16bca0a4375aa623b020b2c3e91df1048e1f5899a80571a04b834021886a509a00cc95f08fa1204010801928ae158c41982050bfe282200cc021153215b457d80190ba2550c643401980422a642b681650c4a187c30b8629140600ac00c847f090228ac2a085431942055c580876b07120e041c3837507d62c1421d928725124954947918302464a2a2b6c0210ada32842b98571141d15b6010859d0ada1744643459d8042550c54940218b3a2afc2b580210b3a2a4c55f45a58876149a2ceca8b1411008601085c70b3a31ec56b459d8042171c2e58be90b3a28922b6c56d1625009e25d92da8043171c0158021004e00642b9839a8b3b2b7c504802b0042009c00c8acb13ea171c10f847d28ae210c23f84810ac6084c285820b1076169422e8205106631ec5738adb15a62bac2f08191109e1f14300946b15c627742ce80df1e412b7e2e4802b0042009c00c8adf0ba60e6a56fcc7b0ba62b7c2bd8ae6941331ec50485790afa2c4a504cc7b141215dc5074be995ae171caf64acf88765424a7995249597171c1cd456d8ada15d45044a998ad618a430b86250c3e15e45014a938ae62822545d457106611f42408f8b0ac527d623e848118f6343c4fa8a990af62a4c2e38a8a837b088c0c881bc958f1f1442a87f49587027c35282ac957f189430f86170c52280c2bc8afb0b8e2b5a1fcd5191d950846108884c8247010c32183f902452aee3218f9491df1e141de431788020c5c47793f0956f145c9c44ab38336107a54fc9671bcd2a1e24d84b125f9298e24d92fe93b3468424d91a892bf27644af4a5f86ae0d548a54a21987e30e24fdd5450edd276601080190121258e1bc854692bf11f45d0454d86360ef41dd883b0a9922e62a3880f0a85167637686eb14c63174569455190c658e227cc83b102905962ce8ac30aa20594567802b0042009c00c847f11722adc1ce8d1709f122e623e847f2bfd16762a8816529f62b3a2a8cc6b060605945678021003200ac013839d0dae11fc27cc5d309d505965598551158e13e45618165144211fc69b8ab70a2a276406685538baa13b22a8c4f91586154423e847f0a2634ca2a8c51f13b113e60b28a2129262aca0b2cc6118d6297c22f847f156613e45658c97109e2fa44fd8ac3153e10d4658895d133e059411089d9019e58c427686bb0b4e1fda0b2ca9f09f22b2c4278c6115662fa46358a5f08be325c4fd8ac3196225844818ecb060a258c0c78d4d08fe120445c815919222aec0b28a870aa22afc2da859d107650b41e1455198d6297c22f84f91596325c4278c6115662fa44fd8ac31962258c54f818f1a9a22e46488abb12be243c23e85ad0b0e15442a985c725f532c62f085e5157e262455b4a9f953e087455989fb1d8e2b0a54fcc61090211fc54f944b157e064427c8acb109e325c6358a5f08be2fa42f089631a9a22e46488d6d157532460ac8cb098c311fc24087c718c127ee5f484f91596213c64b8c6b14be117c23f84810bbe08942d789fb0bee254c4ac895f2ab231825f4cc6b14be11f423f86e50de6140c55b49fb8af627ea27ccd4d1a922b0c42984f9157e324463d8abb18d6297c22f8be91adb057c4fd4d4d98d6297c23e847f01ba03a469989d889f335245618ab308fa11fc240944b0b761674a52883d041a142c55b84f90eca150227cca9f086a16bc0d487e108fa11fc22a92bd09f24b0a6a4cab30352171c6504d3788fa11fc62a4d33abfe2ada68bc6d70a262b1a635c2fd18d533de10b820899eb0ed41404cb188fa12042b14ca3ad2a0a54b4e4c878c52185c2408543190e1502650c02b003212042a185410eca055a64cc8570d0257aa64bc47d09021ddc3ba8a871a1e2aea635c2ff18d5325618d838c992315e44fd4c8782a61dba63dc78328ad31ae62e8ab7158e145c4ec4c5d8e0a3172630ca9f0f8a512c55f4c5d88fa11fc07d850a98ab1be42814c5181f64c42005c31b0015310e1ab917c98831e141de943129d130fe21d8058987301646309582867f0cfc1ab8208867f0cfc880834121e50cfe19f83592301307640287fd1099304627288d2977f1d8c3dc4b9f889250da5cec31b07f92e66337878f2b392d262179554961319bc3c1959c94ab165c2a44a418a1a34f2129d24304a50f2e1ee83cb194528561fa95e1078527fe35386a9109926ae1f28c98932b1e3cad7498f98d634424c6d14b21f60d14890497786a20d24966490d8dbe1b4431648ff8f0a553247dc8630f7522ee39384e50a95220642985af265919463b1865090eb35b443a8c5d0876361a43ac42d192120ae9bd86c290471e0cafe47f1908620d43dd475bad1254a48d2863123451d3e3a7875b0c591f9e0b485648e471e141e1471f8bb616342a3465f86f2055a32ec4011a9a0ab2303c4e52b1d16163c185648b070abc17d4529888e5c0a265c7f1091325dc38644578f1e4e2a129c253234d) (q (ReplayFast.packedGroup 6 0x4b4c8cb834524c5038e010837514b6034c52e8a6d10be092c1228223024610b42278393071a04ec1e2846f123222d407194288247295c091813f13dd048e52e8a57086e088c536885f07a611bc4888901122a23e4010837514b6063c09e95df08160d7420487bf0d4600ec04e8123055629ac46f88930a3e3cea1bac24b0492112ca11413d94ba295c21b822314da217c1e9846f123222d4010824b048e50a418385a714b204f45358867024620ecb0f83c2827b092c123845714ce297421b822314da217c1e9846f122a22a424089ee8247297452b8437044629b442f83d308de246445a942901c6169c01080d310ce0b4c40940e38b4e00840698d37103500860698a6d14ba29c40918a170876038c52b8be91232244445a890104e229a45498a5b08aa3b2c1048021027a29aa104c13b068e0822138ca5d032216b456789ee81c729c452e8123142e10ec11180d314da092c1228375128e246445a80e307260e3409d8c5d14d604f452d8a9314d216b40de413d94ba50a42d68a6114d2262453285171872273a071ca710246285c1ba80d314da111452d80e306f227bc52e8223128e24544c8885f0496091c09e8a5908ae0fcc5338a6f005628da09eca5d0446251c488890129a63b2c3e3818f122625cc48c88b5122a23f421d885f137608ec186830f02ba1b5c09e86eb037e1fdc986809d1d4a355446f877b10fe09c41d546eb94ba217c2d385af0b5a29ac5308a69131229942f286eb0a2e55644e787771e0e29ba36bca5d0446251c48c88b5270e50a2071ca5d0446251c48889011d96063c48c88b5122a22a448d843b10be11644dd824b048a08ec123839118c204ec5359429037216b45308a69131229944f785e50dd655643b883bd14b20c340ae83a102fe08048ab803501c50dd652e824b048e0f144f783eb07a20dd4537412381a6092c1228123078a0f4cb078a5687a71b5c52e412394e229b40918a5707a60b445368743139e200c28f8a6a900708d47638a608e87200c4898973122a23e44548a6d14e2048c52b83d31566296c06982d314c208cc52b8a5d292629ac4d3874314de17544858a69142a27ba485c5a928ca242a50aca5d0496091c0ce81e30276120453384571d1e0fd4b6849a78f8e2974217824b048e4fd4aa985a714d206740f189ef027634ca401ca7114ba2acc52d842f2ada29b21e9ca5d1566296c217956d19622acc52d87c714ba10bc42f891312e61fcc3fb87430b4e29bcaa28a6b0b5229a4530819d2a9e146c4e7412381a6092c122844d190d034e52e880314e2034c21d842f142e2acc52d40d394da200c0698a710e82297442f8123142e2acc2268a5b19621f1c3f989a7123655b41258245078a054c1c5437591de2962091c80314e21d0452e812314d20f4c1d4412394ba29b440180d314e21d0442f8a9314b61f1c091837487a7269c48d8ec082472a4c52d87c714ba088c42f84590b5e29ac53089890eca299453785e50dd6048c52c877707a6257448889468247297422c824b048e115c533877512ba244409189ee81a729c43a08a5d0c56092c30c824714ae1dbc21c80d314d621acaa28a1717d22444489890112e60ea45348a930b66296c2ff8ecb060e08143918a58875316b456340d394ba29c452b84390c3218ac3b78741049600a412380d3142e2acc52d87c717d2245448988a911f223f44b993f50b4e16a45348a6101ae27bc1ee83a914b2115c477878514ce2854240813b17250ea652e89ef07ba05741838e2109aa0ea409d8a670ee22e4ca874be994ba54944f74ab3849609242248ab281a729741188a7114ae217c2d7851f139e29840698a5b152629a4aa986d787b628da069c1a914ba29c452b843907fe063c3e386d701a5200e6908d111a9a285c5f4844b089e203c4018a5b14ae17fc68b8a6a97d30914124830317d235226a6cd4d060535b637080d704d5353622982450492032c6a4c2db1a6f1b845304d1194ba092c12484292846344452d4d2194da2974125824904065c3c52d8d2114d634dc688c42b1a2134de6888d49142e08cc69b4d4984960924101970f14b6345e68b89ee9a6f147c4e74d178e822974125824707ba345c48e8915115223e4699c4811c42299c22b8a589a4308dc1814d17827e34463b58a569a1f022cb3d4cb1848a092435d82db1943035c5304c9784961864310926524ce1c5c3474c91844e02040bf4c8782a60e4a104c24b048a08248ce4c7ba4024674143905e98d7171c2a24c618b5e214c4d3824b048a10ec7608919116a008409d83910e822b1c3fa8a690f8e296c549c1a51525008621d85af044a008478f865314b629a40c48a9298bb16bc112813b04920de452e8947123222d40108f1f14b64dac5344c3f8e821d747108a6f14b217a422b8a668daf296c50b80fd0dae29c47608919122222d44809429007230fa36bc0b914b6285c0c7842d297e29aca348919116a146453686d704d6113c52b950913dd30fe111842d0f8e534c78194ce987308dca414be9819e0bf45304b1388a65062582c0192cde4fb2580c325084d2bee78b807705392bae147829522c1148eb83852320e512062b7848095cf076c571c0ad29652b7e42a953108d92b6e54c8ba095af10e463c4ad38bb6153a3edc0190fae1f6cb8b4acb947a02144ea4abf8db21c7254cc4af097a) (ReplayFast.packedGroup 6 0x398252eca5d1459132e12282470492454c9f8915c8433259c46288df112618643138247099600ec7308219153e482438b86e289970914123824922a6456c01e9580837700841258249083e066c2728a6114b6299c13284210f7e2a4c1ff8245048e10ec21e8abd0b5a06ec53582db14de29c4265915322ba427c9f88ab111be224c8ad803d153d132e21e824709962b0c4b388c51cc242ba265c43b087a008401d8ab10db62a7c56288930dda21444668219130a132a561c2470492429c9f890b0956f4d442ed4a9f80420b7412382490db60c0c07e8f3b017a027c8e44a71803218ac30c86270c423662537c249087609145498abd0b5a10f4010824b083e066c5308a5b14ce09941ff82472396458c85a809d007629b446288cd12ce224c56193fd26e61bbc4a488e7110a02f2536c245048e458c730920694d70b5445bca9307fe0914123824922ce473c910825724264fc44b388c51cc2482a0ddca9308762af42d6843d14b6092c124841f0336299c12286bb05b617840dd8221019e2ac22f0c245048e09248a98d4b238d06ee12282490d760b6c54983ff048e06ec8b1915b0c76095c8ae93f1156226844b3963112d22adc4eb4257803218ac30c86270c42095a0ddc0190d3e091412486bb05b602e454983ff0c56092c30c8627048e188431e81bb23ba475c73088c512ce4fc48ec825789ce5bfa0ddca93157a17841258249083e062421087bf07fe00845348587129a22dc0dd88c1007e0464070825b0c1a095a534c72b2b960b62533ca850876286a530ca3f0876284a272c02114c213941328a6694c3092c124841f033610843df8a5b152609145428a8f14c2286a272c24714b6299c272833307920fd48f24a678496092420f819b08421efc5498245147e29245098a61844616b42938a59299d13961ff8a9304960924210841f0336091c8e28203031220c401084e5143e28b442a83cf08da2464488890f11c6513452e89a1290929762d385a90bfe28ba272c247048a456412491c5049610843df83ff14ba47fc53091fb14ca2ac427291f523e64fc49ef8e6094cb088ca674a618496092420f8203084220c45498a6094bb092c124841f040610844188a9314ba29862d385af0b5a17fc5834a5d848a2a4c1258249083e1aec16d80b90312297455e88552de92976122824b0492108420f86bb05b602e4106883d0042149c52e88af11c62514a269373156a130c4694a5d817206240df821f13f1296e12582470492108420f883b228d1226244950680a7169c2d48a49148606740294a598d7602e416d4a57848a091c12491c5050e45b251bc01f002e022a50bc2450c32189c12486e32b460b6a50aca8508ae2ae24fdd6cb23d127be145916093cb174cb6649cf8eca38724ddc62b0496186431382470c42115c22883f31c691146125824708ae18ac30c86270c4223bc71a439f8ed61142030c405073e0e849c9402180420bfc03049a78ee20f0a4a3c8552aaa4d845548a93160d200e56089f90ade2ae2375ca2f085a2aa2135c9d713aa10b44e540618dd609ac010806110061d0e3a18aef0a2e278a401c26b004201844f28af10a2a2c3a3a1c51f0a26277a375c2fd00411b5eb1f945f2ad909ae36b8249048e008441a82fb040e3b1c13546d7a8e209aa351c245048e193665196971f7d11661228247081342ac85082871f890f4e10982fa879b55141fe42718c5618644fd426b80420bf44ed8021048e09241358ae10df60bec103860084d70084030851715a1018607d870500c105ce2ea81530a95038e0ce825881a70d0c0dc402181c6285c52e83cd14e210ec1388021003e09141238017060228dc069826b01bf1c5c68740d3879a29c452e80e3142e3b0448c889b116a008418089cf0876034c535822308b202e4ad1852714d22a4c4c48a5b14ca063c2f280df03720804083817313dd0f3601080d314d609c4071824504921b6416d830129de568a069c27101c6285c0108a5d048a092443080d314e20dd443286d914b60b6c05c96510b4e16ac40c87d114d1034e52e886104e2038c50b82230496092421d85af01a6296c549842114d21efc29394cf01721aec13540d384e229740718a170446034c05c965084e329740718a1704460084122842914c21b6c1388a7106ea21942278a5b14ae063c1e9846b122a246448888f911fa264445a8901081229ac2e9864d079a204c3df87d1081629a41a383430b5646e21e6ca5d10c228dc52b83d30496091412387410eba29bc2f48a6708ae29641fb83070eee0f348ba82890f3519361e9824b048e367453487d1187e204a204c27114e253bc53042ab827e02040c14271804210a40718a170e1229743f08271088a296c2048a6b0b5e1f1c0c7885504463b04b2894cf1222244c480897305561032204c0e30fc209c42228a5b0f8e285c0c78a5d10aa008421482230e1221b476089191222244c45a890112e61034a2e864d299e0aae9868a9f1d4909c65388a1714ae11541388a9314d104f606b86db04d5038e07185a70042298406b86db09e9038e5598a5b0042038c2148453089a29c452b813d0602273a09ec7c717d2244c4b9940114de551428d8a6a81c72acc52d802114ba0c044e7822d1942034e0108a5d04d61aec36c8a71085e1f1ca67402181a600840718a172dae2982091c24b048a)))) (q (q (ReplayFast.packedGroup 6 0x45da10ecec1122625cc76594d300421f1c1118855113622d41228249099616bc5258add043a1fcc35d82db0172033c4f180dd010a041a10ec4cb0b5e2b740d48029048a005c3a087e9043a29fc1a2820904e7055c87b421d8e82088c010824b048a09241c9838d027606e405c82db0db624d4587826505c258dc548868107e62c4202ec219037606a475780210c061bbc02e808911821aec13985ad043a2a9c54e8aab1312088c37696371546145c34089d51e0e2ab2139c02105ba091430c82470c4247ec8cb8289259e0c0c783868e843b063c35d80210496091c2d68273158a2af44288989156a03a427d897511c608747668a14843b008407488510dda117c233821d1d8d13ee01086ed0e1a145c34089d71e0e2b22233c5e512665564441855509f509ce2d6818f0f8e1aec010885504463b0448c89111226245c480897312f63b2ca6987f3126a099417082df08ce09cc4c48b0a926b09141239159068a352c8f94467926a2154010824b048e099417082df04e62a5457884570bca3b4c27d8afd0aaa5562139c02110aa117c16e824b048e1c3404686812ab2220c181877102b23c1c1e18a9680bb00844dc8a3f147a293c42a82231d821f1c0c786ed08ce132c48c891112260a942d6893511c624044b98a4314923b2c4c488c1148a1aec2f280e91da613eca2696370fe6556402e863304e51bbe30181a91d5e169c37787c71292132c51f49498b4e06a401082450c32091c12480890b6a230435d860714ca47d48c99239158a2af417082890913214424448c180420b7412282492b9a0b6a044c2450c32091c3108249142e022416d810d2cf64e9c34746ef8b4e06a47578a9d155651bc48c890f26e62a9c2da8aa08c0706a475786030ddd22de1228247049228dcad1967b0e2e0b6a377c86d28e22a82301c86d0b1651c455845e1848a092405c82db0b631b6c558458b90da51742654589848a091c12482db0e2e1b6cb3d8a4289973b04489897310aa063c1228249169229647244219837606a47578aaf0432063c56682450492132c58a88611c9202e416d84e50a322c62272c6db15d1132e0c78219099606a42728301031e2b3412286190c4e092458c885f28de392448c80b9121e0b6c37189892bf22c32272c02105ba0c0c4f48a53048a091c51b967b09ca141e0408a1089cb0914124905520b21c5c16d84e72b45132e5298af50a0e2c5426589e90a2e2c64a4b8ae8899700845668af50a0e2c543798223048a09241808b1910be392405c93a705b62c6c35d83e92d7d08662d382191536132c58a85ab161a2ba42728af50a0f145428989e906022c62272c4cd0be24b02265c24b048e17ec10283c3106617e210cc18f159a088c52980210496091c124839704ca0f3c8e291d523ea47942358405122a246448888fd121e238ca9c944d16062bd410c84cb161a16ac2c58b150a42532c1fd44cb840a14b42c283fa8433086458684cd15d108662d385ab0bf62c520ddc24b04922a4c210841f14b61efc41881890406066c0dd8acd14a62a6c5868a35079e088c10c84cb0b621622265c94d12364e8cb248b150c022c6210cc0210376294c52d8a9b04ca2b341258249083e066c51a8a93161a080c210883107fe091412384c304320b6c28384370b6222dc27284cb12ce25a476a915a89cb22dc1ff84e50bc1095e12b93f08b63169c2d585ff1629141e1228247049247148ac91ff09cb4fc431e825792ce16c210cc3ff0376294c52d8a9b0492130c0108265048a091c16a8219238a456485693f12652139210cc1bb14a6296c54d824b0492107c0cd8a3505aa130c0108265159a091412384370432454c85384e51126233473091c6843306ec566824b0492107c0cd8a35086e2a041ff8a5314b62a6c16a84c3004209941e7824727e21a9405288df1126086412b84e5215242ac85c88c107024252272c03b153e2ba212bc245048e427c8ab916903620e04877421987fe4fc44b388c511ba23c446f889303762b341258249083e066c51a843714a6296c54d82d5098600841328203084220c45498245048e08648aa909f268606dc54f8ab714d908661258247130a4d0c01d90a88377092c124841f0336080c0c484211062296c01084e514c2299c13281bb143e0f3c10c825705aa092c1248421107a107c0cd8a1f10aa130c283843914322a4c5168a5b14ce082c101818910621efc41d83ff14ba180c2f085870a421bbc2ed8a2f2c62268428a89ca8ddf1bbc239891511fa54e42b28a288ddf08b4a3589ca8a0f00844a4894d11ce246ca2693a308e6289c517822d0a0e272a301c24b048a091c12491dd2396458c8f588b70d3e02943f588c124460e048864257887200845498a2d04ca0b5437782570c051bbe1ff824b048a091c124921322ba47248ec87ef0fd618f434f9211242a29a429c920e8433092c124841f033613945308a5b14ce06ec50f83cf00422a4c51682650406062421088310f7e0ffc12282db0432130c53886038bfe28bc2d4897d03de521210cca1f087228641258245048e092410c909f2152429c8588ac321561a9405288dd12ce230447888c5212a0e0485c93431309086650f8439004228b4125824704920864265803b14d647248ec809d27fa180c37782d902ee162c44288eb129929ae01d824704924fc404f91c72b42) (q (ReplayFast.packedGroup 6 0x9141238a1f143a28c427d87c70dda28bc1188209299d029604481bb00420b741228249060604f436d8eaf05b602e406f80a5143e28d44e5885501ba08b423889191136119a052c021014a27a406e81bb159a088416e8303011204f406f824504921b6c16d80b91d5e02fc0838899122e3b4450840bf837602944f4802105ba0c0c044813d0a0e037a052c1bb00420b741818089027a037c75780a513ae062c01089d701ba2a740c78221048a0b7412483030db60b6c05c8107112e22c44b980bf043a169c68a418b810227e2052c2210376008416e8303011204f406f824504921b6c16d80b91d5e017476085271232226c0c589d501ba041c52b86a5014a566c99f82ac83173b0448889011232226c45a8527044211e4010823b0996063c2c58ecb29a616bc0dc80a52b36278c08c892b01ba041c03f807910ed037e7578a3f14a628f450984cb0b1616bc5254089948606ec06f830101122ac206fc0df04e62ac206fc02105ba0c0c4ed851b15ba4e6c45b408980420b7418182450492186431386e305b6032c75780891d5e2ba45508add144616bc265405d8376008416e805d01be062c2d88a1e8317062c757855500420b742c4418b8316008416e8a350b6315542c4d39b0605155612286190c4e092406583010aa9062e0c584fb848a18643138249060213ec065855585b6524c37144fb8602284ca4680888317215401082dd060628dc0c58a131396037411693991232162444d80b908cf041c04089ea8317006451b862b048a186431382470c4204f42dc96ff23ea464c82a82871485048e3b8958a81bf06ec06f812303162c542178aa88317048c757802105ba091430c86270492062c2d384670606032c0fe82db033a1b8c272842f085652ec54044e5955e16a455344679d5e04f4139c46715d1062e0918eaf048a09240c5813d04e60b6c2728467885e2a82139cae9085e05020c5c123042e008416e83031d5e091430c86270492032c16d86e30382062c5578439043352ec53a418b885e10ac586818b1501085e529842f1479062e4308231085e1f2ca53894d128a246c4a9897d0bee26ec54d41239d5e091430c862704922b3454e843314ee048c16d818b060252ec37141c1833a170c0fe418b80420b742d8830281bf01740dd80df159a287c54e8ac10382008416e85a70b522af4558819d027a062a0e0cacd10a61f1c51f802105ba0914123824902460b6c35d9555134a243ca538abd033a16fc8fd919703fa0a241818717259d048e06b8ab081bf01740dd8123155e28d458a8217038251a448b897b0462294c010824504920b6c06f84e516321bb435d82450c32091c58c86072c6e47d4144919281bf091412482db0d76294c010824723f6465c91d80df05c20a24180963f1631085ea3489110462294c0108245048e09242d3821901720b6c06f86bb0602085c58c421990c2177c010845f0496091c12481c1264a42b485d90c304ca0b842028a9b134e25720e0c0d715d1048e02e8855031a2464489889b12e6048c02981c10172086406b80cb04e62b721b0c245048e466a139c0210052007c01280170462276c06e810701020e6a10cc5a7145e16a45168a23019e272c28a851f144e3ea451841c180ba21540c6891312e6048c0298021048a091c12482db0d760704517823114461b6c51882178dda0826b1b86770be247e20e0c05d10aa063448989730246014c2d3891511aa092c123932503d2037c0fe81c107760f0c3c2815307f907060ce8021048e0704104826515f612c48f94209952216a454741c187ce0f3c4f940df848a092416d802105ba007c123801701be0c0a029c02105ba284c5258053148608cc09e8302831b11c4a34964a8247215402e81bb048a09240c687f70fea1aec16d8123145e035c56e4123848a092435d82db046251a448c889b121e0704a5381230412033c5114209942602e40108245048e272cad180dd020e082427391f5050e464a091c24504921aec16d874100420b7406b80cb06061c2410b91972476048c10482a51dc9085e2df8ad88413007c1228247002e47ec8cb8287011e41620e0c1411439063601082dd0f8a1f1c5538a1d033a2a8409e85c30317553c181414181ae2a8202ec1bb004208ec0d48eaf0432017410b81f7031e06340c58a9d147a27045548ec10b5e505448a89191222244c47c88b511c625cc0e088250f861f0417582e904ca09a413382ad1506237c46d8451137621fc30783c514ea093c3a2814106c1070642a824b048a092453287f50d761d0416d80b9038204ec1044217837606a4757821900ba00a41228249002e085c4848919134a3b0451f8a9d158208743e38ecb10a608942d788b115161fd44aa86bb0bee0b6c23384fb14ee0d1413944fb8042091c4dd8a8504ca47d48fd84e71561119e3a0824b048a04ec1a3839314ed085e0dd81a91d5e086402e88b5042e2404488899f1d8208761228249153a2b043e388531db629645454217921e22d40dd81a91d5e086402e802105ba091430c86270476091c1248217138628fc54e8ac11d96534c2d78edb0546194c9b980b90bc200e408c8abd05b60c0c3718ac501fa144c79d8ab5111a1334438826723e9085e45a824b048a0924760891312e6087455485af1db6194c05c813b05b61aec3fc874104130e4c53a82170412) (ReplayFast.packedGroup 6 0x4dbc4db8433138909b6123824522b2014c11d86e105aa42b401d89c52b3d0956a3493c305d501860698021054a015c0f885df00a61f8422f824b048a08ec170826d00c245dc12a886128d2244423382ad031e101c37089b712ba499c3bc84898c7a4dba233d46912222404010826d04ca014c20587c908ce1b845214467849609148bb80530fc208ec933863d13724dba12ac02104ca28fa030c02104ca0b7c17085df08be100c0308861147d07c61188225143d015e0c48a9101a60084125824900a6508c55482a303e2095415289c70fc2007c1228247002e0b54525826523aa45648ff830f061a0c1c02b95dd2019015e31e802104ca08ec14a803504b62314464887111864dec07280570de21dec35f8ecd11d6198212ac021048e42b41328a4a83e3014c122824901720b6c3708adc831306245608a2f15ba092c123845715f2178c111824900a6508c554818f0042091437082db0172033c4f180dd03e224649cc846b10b60f144778b1083e3014c010845f0496091c45a8201037e056412a4189849609240299423048a07c40c482ad0dc20b6c0678467143a272c0ca8515145a3afc51344678312092c12480532846063c0c889d5154e145475f8aa2855b092c124805328462a840c78a22843b2a740c78a1e83e3008415680dd03e2275c18081fe83e3008415680dd03e2272c180821c83e3008406982ad28d2246445a891110c20b7c07080e501ba07c42ef8433048e034c01082df0496475417184570492014ca11845f05ba00a4310801715422b54202895d0ee21dd4a748ae507e6055c4fe8a79027e441a219c247048a456412591d500a61f8411d82490dc20b6c8ff80b9019e1a7c31e81b9136a1b1408c803f05cb4dec43b42ad849609240299423048a0ab450e8a9d10c22a8437082db0172110472442ad8bbe092c12380530042117c16e824504920ab421983030db20b6c05c95a308820b942338225110605641e185d329c5119e125824708ae287c51494150ade27aa172c8af1222193c172444180a6008416e824b0c42169ca71881b29d21dacaec44338bbe092c123845700a6008422f84330dc22ac41189469122a24644c8820102b20eec1e183c5106620ec3c284410b4e205c3a08ad50bd22b92220d41513760ff2219c3010bbe014c010845f0496091430c82470c42092416d80b9021a59ec34788ef0f0a037c9da83c3103605642d38883115e24440df82e5a8d2287a156c053055a0c040c68a42855b28fc43096a31426177c029802108be0b741258245048e092418194690db2246416d820101720564b2882558786169ca7141238bbe008422f824b048e2184a34891912220804091895c81a7034c560825503ff07fc5584255860206ee28d89d681a706ec125824900a6508c069842d145e0954180851b04d509560dd80d3085a08760ff8a2281a706ec1228247049247148b6821d145e292c111828508d6246445a80d303fe2b7210ec249048a45b4125922b048e471401082dd0c3218841189469123222d4069830303fe290c52b82850512407c918923d021a1a3c9da90bb0f22490401d8219868a55c20ffc18d00a5034e124824522da092c91580530fc21c2418086d905b648fc05c863d0d8625c446781ff142609540c780d283ff092400f801714ae023c80f41bb8496092402994231552092c1248053284606ec54e802105ba0c0c125824900a6508c51e802113aa037450e8225048a1b6416d80b903fe0b941328a830412085e48c889b020e02044fb42098496091c9d18441078a23bc55641ff8042275406e88e911362b2c08341bb84960924029942306022a840c6c6e11181062e3df87c50f8e565a05fd4692732278a052c91111c6246422f80dd045a22141d28200811321549cc8ec1139501761e18a3a80a701740dd80210476022405280bf147e294c51e821710aa0c0446087c7149e1aec37680531d82088c0c58911122658dc04689012ab225cc32a87f30c660872029ca53147e13ec52580530462533a0c5c5ad099502fe052808900ba06ec05f81a91d5e062c1808479004208ec46086bb031a2a7456287c7031e1bb442882190afe16b4104950703fe19f433c8681134a267c3528ac9121e24049d385871d962b0439585130c1e24acada421981fa2af410c8ac10b5e08944408d891a8e566c01c867b1261086611b85b50bf5063646086bb031a086411b82ad1556520c26542ad9d82244c4b989111202088c42a802104761bb4b1b867d0cf21a0413984cb0b5a0872139d3a71559087623c87c71d96534c3f987250d4a22fcacd42199d82244c4b989111202088c42a8479004208ec5548b0f128e1f1c76594d30dda58dc2d687f30e4a1a94acd867d0cf222fa0c6cec1122625cc42a8249151616bc3e287c715562a9c28989a10b7648ea0c5c1bb017e06a475780a50112008456682230602230458c86bb0dda1a0cb1b40bf814a022402e84c3019e02fc2a98a34817f022405280cf037602fc757818b153a10cca5d8a76831710e42178218817f022405280cf00ba130c0dd830111821aec05f81c10aaa062c54e8aa715521f1411884e5299d062e0e0830111821aec0c5867709da169c10488552c4e0632104c021158a2af437684888317007c1228247002e0244b3d40dfac9a2b0411589f8817f0c0446086bb0042))) (q (ReplayFast.packedGroup 6 0x246480e902f08060802152c619048e092c4778621048a005c00f808b2d0a1a3c1dd820508ae0a9431586190c4e188430096c4854b091c00b801f01160914b3841f18d02215c91b925b219a462c29182a5013a07c2172c2d1000d0b8e08c872511e90ab601082dd0496091c310824905590b861238249048a0b7e8b8967f1fe509ce114961480f3001c2148aa513ee2a740af80791eea09cc4308aa8855b0eeca74820b1076109a029c05309dd0a8e22b83fa84db1cac18c426b9c623acc1468e928423083c10842678496091c39141238c2a048a12ac43b075109460788c10843b10a419f42178fa258aa03fc77f00fd0826435947083ff067c580400b87e6002a051c0f9014507f611887148013059c00441958efe5bf20c4c12b0f3903ce00c82dd004203ca0c0c45d1e41050649c854a82471874ae1411d8b5a4f1a069d6651f2102fe1f58f3881770f740c0407f8c3a51fa03cc3eb1efd018610f935680a713d42e184e2800f001c0a080d2800f02fc030814100a602ec43280070db24ecc180824504920b6c05c8ad90f9606542ef87090fc2008422f823b13b62ac44e28a4301ba08bca3489191222226c1008901020e4e84206807f00f20d8408e82a305ca1b0a05dc1411486014c003805703123eac06581fd01fa02fc03081a9004218ac1258029048a091c1248123238a47548ac90ad23ea0a94151803b017622349e993450412115c0ff8537013647dc18a848b06860d148fd91070a7e505a104c14103fa2a22091c14103fa2a24124824500c208248b680bf049645dc202840300420b7c17080070282014c2e88ab115ba08c409142098042099c00380570196091412482db0d76014c0c48fab03fa03f405f8061035218ac12580290476091c14282890412115c0ff85370136325c963923d21ae11ec09282a30076557a104c021150a2a5437686d683ff001c029824b048e1e141e185d7264907f605f802103fa0a8c02b80fd00c2001c0d48053049609141238621019607fc13291d522b242b418381770c6e19048fe93b7240107fe0a08a4283fb015c05f8061000e014c010845f0496091c12491c524563b7413283a1073228fc527956d03121bb442f89111f5625743e58a4883e30944127830b0612157a0a0c0071ada014a05fc2490496014ca1180070282092c12480532846091405f82da80c301840c48053048a092400380cb05b61b84180824b284617445588aa1085629e413f818d15c22b742898ad0831b03c446941898032014c1228249000e032c16d86e10c561864313862126425bfc09ec5c503f903862eb94e280c3038428d806081c3015c069813d000d034e56e80070ba2014a030c057000e04f44ed400780420b74003830300c2001e02994fb000d0186029800710ce091412486d905b6526cad1405780420b74181400780ae07fc003824b0492014ca11824500c20b6c3708a23085a2a82030c24b0492014ca1180070dd6015c030842d1556034c28f826a81a7092c12480532846033c5504061849609240299423000e1bac02b81891461015e02b800701a6092c12480532846008412286d906020b6c13580b900c21bac0708a1d1426100413283cf12fa245448888fd11c60e9c414888481c308b401080dd085a28f410b897c80c3091412480530db21c2402b800701a6092ca1187e10042091c50f8a9d147e1004218826523c245543618971119e39848eb4057800e092c12480532846008422f824700ae038403086d906022a1450f8a9d043a275c22b843101ba2ae453b8441137606341f989f91592057c7d2418d80a6092c122958d07160e3429f94e281c3015c560406183fe015e003824b0492014ca1182450dd6015c0308a3101c20b6c0c4c51f1446033c13540e18dc2288a030c24b0492014ca1180070dd6015c2168a8300c202fe3708aa080c3092c12480532846001c216843714ea26ec375824505b601842d396cc80c32aac1258245048e147c444826b078a04344778a3d01365a1202bc24900a61b64003824b2846091c02b8a1d1436284c2158441143226ec44483c507d223bc51940578492014c36c80070496508c2168437150628f453a8441041226ec3f64007849609240299423048a062402b80071506286c542886100c2219436c82db017259442d385ab10321f44547406180a60634544400780ae07c4069824b0492014ca118007143a018454e824b0492014ca118021017e099451e40bf849609240299423004251a412a8919154207dc06e80e501c222d42194061849609240299423143a015c0698021048a091c41086ed0de60b845558aa30db20c0454e82db017e02e4ad18919116a26843a391f5099a2a9a003c05703e2177c06980530fc2008422f824b048a08ec12382a500c247548ac8403061e0c1c13686ed0de20b8c1569469123208040ae8a0b0db247fc31e86c526de25c4003956a855b2b14123824522b2014c3f0823b0db2270c24491fe84db092c123806123aa0c1c0698021054a09b4156430d91d2239c10083a3105d0ab602982ad0dc22ac2156c247048a456402987e123fe18f43628971119e39848f9426d8496091c03091d5061a0c3c06984050806008415182a500ae177c22f886128d2095448c891101ba039445a895d0ef609b48ff8247048a456431e805703e2034c02987e10476) (q (ReplayFast.packedGroup 6 0xc044f3409b848a091c1259155000e0ccc1bc837b011743bc8b481190e4a18e44764061800e023c1e282d105a601e42148245048e018454283f710b611b4199837906f624540c580bf11aa09a414d829922d21e4c5754061800e023c16882d300f2008416e801f002e0184181870901360ccc1bc837b0116062c0b280bf84960914123909f2152425405f90b88317092c122824722ce47848889229017f046405f898a82cb09141238249020a454c8b48ff10d3e18e49f194e10d8104161258247049218f4a2288c511924f4c9bd938123825a0c88140bf8e4a394204dc3fd011d018618082470496115c003808f078a0b4403c842900420ff4227844d088a02fc030885b08da245448888d51322238ca26809b243e01dc14e868115fa282c0af857504e5026e5788aed00562802047c00705a601e41228247011e04148ab916702ca0c0404d91650e16058458b4165811e091403c8247020a455c0b283ed07d227e20b2c01f048a091c00b89e7011628340408ff0820b023c00382d105a601e412582470492059408281f123a6470c85591ef0376062a0f8c3d7079e2b220b2c08f000e0b4416980790496091c12480fd0602026c0b28293216e477c8e6922500760cdc31e825b189a3cea0b2c0fd048e42ac8f781f102c9041600382d105a601e401082dd003e09141238249002e0414187833301160c0c8c68709054a18f414890091f824d7ca2241058042274c0478a97000e0b44169807908520b74315824b0c32091c542830307d208b4235885b23a642ac8f78e6f122a09a441486e513220ccc1a291f10f361dbc33b8865157d023e125824711de023c0828a8507ce27ca134c63d0076001c5399445089e113422288cd11922a6c50d8a851506224c9bd8ec112222404a69892d00420b741708302820b023c123824b11de001c16882d300f2008416e82450492455c8e190ab23de18f408280fd04d25114464830326f60b86384938084d301e4123824b11de023c08280fd000e0b44169833304d107c61238895124e062e75d91e6820b001c1688247215609248e1809d048a455c01d82d323de092c8e989bf0852008411d89d30602059454a8a85111a224c44786ed2ada259c46689112afa5114471830905d6039443b408f800e0b441698079049609141238249011e04148ab91d3238642ac8f7803b1e7622344498967119a062a0b2c245048e455c01d82491e76470a082c3d5079e27e2047c16501fa001c1688079003e09141238017020a427c148808f1f81041604683c90042037407e800705a601e400f8245048e005c081810505c207c40478ff083e301e4010801f048e092400b81f1011e4022170c01f048e005c047901683e31a7c22f803b0c7a5114a3e88c5119a23244b3889326f655f4ac086c10f8e063c37688511d9a2394186962282cb03f400f8017011e05920ddc91f124e259c467818baafa0c1ca224165800e01e412382d12156040c80540bf80422b145668a9d13f22b2455c86ed10ae1a042f1836a80c3091c12584570042117c4dd80bf158a2b3450f89f915922ae456086ed10ae062c2f187752772018205fc0df048e092c22b8007085211ac046891102ca0f0c3b880bf037628bc5188a332e1628a205fc00708522c645088b1b0d0202fa0ddc02110aa3be45548b0f0dda55620b2c00708520564b1a807704e606ec50889eb02ca281a0ddc0070852283456483e704e501e603c80bd85a6001a03cc6190c4207c4348807906660b94003802105ba091412396c303765a14b4782e10d461c2c1bc837b0606027498780fd017a22544498927119a51148d191bd26da43f20f8c07906660b9430c86210e1207c40dd8693067e0c04185433f8496091c1f988ee8617008413289d30a362a241048a9083e3007c00b8301011d06ee122875b048e5a3c17086a3013a4e044b789711126233c9bf9445200612c47fd407980420b7403c81f103760c2c181886d07fa3e2c13341bb848e092c0f8845700f20f14172833f157206ec1fe89f901be200c133815f15820c04562885d000e2ac4b1a8077030a22a44ab94ab0bed06ee19f81bb15810cfe123824b03e2115c0038079078a0b94214830b067e278c4e889e128d2218448a8919115225641fe89c904ce057c2b7848105ae50ac09d83619396169c5c9433f8a36001c21483c5048e092c22b8af9140e02040af857304e50c660ac8007085258d403b8273140e50ac2d3946313f90c2e03c81f107fa099c172801f002e0244b1a42ad8052007c0128017073615bc56a41f187ea01e6010826500f229cc0f883db150907c603c802104ca07c400382d305ca09a64e98a73049600a400f8245048e092400b89f3011602048c68459203a40bc7fb8343049e3f840ab81a917be41020f8c01f048a091c00b81f101225a120f8c6190c42231a03cc2e5004209a4003842905ba092c12282470c42092422b88ef077653a415681590ee220cc1878301013647b4046830b06320cfc03c827314ee270c5648ab903e22b1219fd46b08a10c6604d80070852008422f824b049227e450689f71416217cab686ed0d0224444ae9237080a496a187c247049623bc152830b88fa27e41ed89f0854b092c1238017003e022c477808d0776056415680070852008422f8249054a283456489e7155a08b476880dd0102) (ReplayFast.packedGroup 6 0x3b4c4ae81590ee2029402e44cb80c228e2245c061148512260308a3e88ff0184529447b80c22912223c5c3033a111a236c0711cf5119e0d287dd088a530222cc17f03c51146418883d0fb61c72223c2332835110627484e10d662062002c263281e19a40024433a33a0d1c8bb441581f200b2206c5d310350256296950f0b7a0252203c191289207bc4cd43d79e964d1cb8d43cd8ac23a843c3832c87530bfcadd43a7a10612cc97643a3a02212cc90243a1882a11521c5c7d110290dae42188350f690d862d985ff040a543a18cc45303d10c5633596ea803300643a7430f80322432186c0192be50c2e00c852886130064223412d803204b2172c0190d950b8600c87d4859300647a442ad80325c320ccc01903310a9600c966e84e30064b84426d803252e2134c0192e2d061e00c8186849f0064704423b803239f20f8c0192a8d06ee00c951283170064a8f417f803233ca0b2c0192969049600c941e820b006440e40df80324f6a05fc019277d026e00c9332811f006499a402d803200b2045c0190c5901ee3c28f6a80f31ce42c7853680c3001c0478061072e01e41bd83f480f301841cb808f07f601841cb808f000e01e422683f480f3023c00382d100f2092c0148247002e01ec045809b0cbe441204dc791000e00a41228247002e026c32f90ee8137001c0148247002e086401d865f2129022e047800700f200a412380170cbe444a03dc061000e0b44169807904960914123824902fe01ec8b491e3217248a48e881bb1d76483203dc79100f2092c122824700f645546a591d680f7001c16882d300f20914123872500f6427c8b386390e96261c4928ebb22b501ee01f821880c30184047800705a601e41258245048e022c1fa845704ce0564102807b22ce478405f9111068629f44f8809b031502fe0038079048e0b4c125808f07ea115c014801702ae0f340ee80df243501ee123824b000e023c03c806101160fd422b82d10052005c03d80bf212a055c1e681dd00f2001c16882472166037ea31823a817f01e4123824b000e0b448548245213e0184047808b07ea099c102815908ae04ec1a180bf14fa026c4f8407b80c2001c047807901160fd413382470496115c168807b020a037c0b2803b024a06a42298b9304e217540f8834323b608ee1568adc83e3091c124910317be4422092c2470496115c003862b005209243ae845507fe2a4c29b81f1220a440c885957d024a1cac23f88dc83e3092c12382490686470443991d682cb001c1258245048e4554877811902ca558c12282470496455412491530c5600a41ff8a932afa14dc46e915f11e209b20b2c245048e43bc01c824922a606a45ef915a81bf023c08287af0e820fd41338159048e01e40148245002e04ec0ab853f0a7a0f340d480df049e00f48ad40df800e023c06f83c505a20b4c214816508d613d45584165800e023c1e280790852091c1248915123223e41af8165238e12c48e641658042117c11d8247013a2f7c16495811d8a480c1848403111a11ecb048200820b001c03c824b005209141238017020a05fc0b281570352114c0ee8a1103e21fa48ee834522c507c61228247049245a48e8803b17be48320bfc24b048a091c0bf91690686478a0bfc24b048a091c1ad8f14820b001c04783f504ce0b4403c810502fe059409f8a1f17261754558417f800e091c12583f508ae2ae41e28029002e04ec0ab83cd08a6200c5608acd287e1fa490e4105800e023c1fa8267040a0564123824b08ae0f14168807908520084114846b122a244445488e3289a041457681f1027605fc6488077279a27820f8c007085208a423589111202059409f8a291566114c5c985bf154a2c0c2d381f115ed04160108079011e0fd4133820505ba04140b2826910d651ac300830284d304fc0038429011e0f14114846b1222240448c895902b20b44134856f1156222418c836084d3001c2148a2f1566114c5c985bf15522c542d38b0703e31f1c9ae8ade82cb092c12282471f1243ba082c02100f2001c214808f078a08a4235891111c6513448a88a907ea099c0ac82d10052005c09d815702fe1204648954500ee2bbc7d789e280f70184003808f00f2022c1fa8267040a0564123824b08ae0f142148029002e29dc53e89f1045211ac48a88a9013601ec09d81570902551453f409b80f2001c214808f14ee0f1412282470f5e1eb404d827315d6486204dc56f26a229fa03dc079011e01840458021000e10a453b83c513e208a4235891111c6513453d891511aa091c12583f508ae26f43c8807b0076511446293d3268a132404d83152ae218ac0148247242e485429b84cd14f1026ea2288cd112600ec00384290042092c12382492382041479d86ed1cdd01ee04783c500f2092c122823b048e09248a9915521de45a414c809d0072046403d887b0bcd022e3c8800705a20b4c1258245048e0ccc19f837906f6062c05f826901164552030c007011e0b4403c809b00c20ff4163833306f202fa04dc079011e001c169800707fa0b1c19983790315018604783c500c2001c56481651222240448c824704962a5c22b8aff0bc6008422f809b00760ff45068333089e1134222815f0452511458d8a33155a23340c794d31126080406e8f3a8137023c030807901360ff20b2c007085255b42358b17045a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22fe7c98efb20da127c83a48b7a0e222dc4af9022916f127c2509028916309c43da4793a52a4a443c9928c9157224c41d89dc913319c467a489784c638c431583b90d46022a449c75f111b218c40a48839cee14345ba41e5841a081c0f241d5907620c43da41cb83aa072c10d4881864200b20b8c171043521fe94a835b225121f613880de90f7200432f487788d20fea11dd53f047521c628d8d1a90bb0d4c8ce48539f6a1ee43258270909b043c084821a80c7018c991482fa7fe3cea412c2e10edd208634688cc903b146440e468d8072228c44994388ccb18a41e086650d1920762868d60901f1ebc34983fd07f61994b5847f582321fd2401c50f17e91fe618485e68fef1fdc2b9856b176a308c21d8bf88fef1fdc3fc843b183215e46fe47f99b4614646d047f79906146464247f59e76090444647ed96be2d92208c411082e0b6a3eac35b25991f2e315832c8f9302742c747c39072211c3db47c18f8237c428c8dec8f83143c2868e0c8f7b143c63e47bb8f76143c52047bb9a6214646974177813e05da3cec59b0edd1e1e2b98dfc8ef31c4cab0476f8d66138a3b4c26510aa0f3c3b1d6b708e51d3e3a78ded0a222e923a7c51b172d1d2e17085a2883b107415b474788c21f6c2f54745813e163a2b4c0390ad239a23a1c98d06b60d0c93f4735871e0e4616583908e570f441f58d5c8e47059c09c443399ee10cc87b471589664f2a379c6f30a32143c5a98f9119a91bce6738b550a1a3e4466b46f189ae1f64aea850a8d5b504c35684ee8ddf190c7dd46eb81e60bea372c06f00d6086a371ce9705b51b6e1a38ee68d97011c2f646c18162086a236c7830f75039e073846c862b039c18a445981ce11621e6c0e707991afe0738b048d47039c4ff467d81ce307233dc0e71c9919e607396e8814f039c053466181ce1cd232fc0e72e21197607396ec8cab039cb8e465381ce398a327c0e71d3918de07393ec8c5b039c3de462b81ce536a313c0e72a4504c6073813082ff039c0bf462181ce1da230cc0e72761183e07389a2820b039c082460781ce4f5a06fc0e701bd180e07393588bef039c9cf45ed81ce4d3a093c0e7024d17ae073884c8437039c10d45e9844610b4b8294288bcf09c43db458ba9460f0a073c58b01ce17ac2f6849b095e4f747b945e380ce52822f0cdf90a1e37822c5c58b1ea1177e1808dba8b1f511401d95868b1717b42f580e727ba163a294c61d0c2a1a42254c2ed05b5039e2ef80e70b1614a47b984a901ce162c71984b71e7d12a625a84a88bbf12a425a84b91c79171600894748b870c0404945c18e2e1a522dcc04702ad16c633486908b1f128c79f458b8bd617b40f944a9895217ac2f68f511e7e13049ee8e2e8b1316a4617455f85f60c0a2aac7af058d154e01d956e8a53126c2538e2e8a4f19041a296808a4714842a245158e9a182c9c84507868e5bca27dc67f0d0630d2279d36d008238da274cabb0c8652f47dd40a584520292272c3d11ab1132e5c685a9170913262648dd91b9a16b463944c9891231e42d48c70891316ac2d78dd288ff174c3ae8cac88f7164c52a447181ae07a21f2c3e52c49117e42188350e021bf41ce87b684d7393c135440797da2eb42178bae879b1c6473a43a5a1fe0d6c892439d8ec61d4c04543759e963a82183c7250c721fac34f874d1302259c9e9865c84ab18fc3f4887d0905015e198832d06c64daa00fc3cd02d2158a00bc061003e28e400b8007089a113c5098a53147e3b0448c890f1486015c16982d109dd015e26184cd290e292200fc01f00c212241ee89ec803f018402b8017000e007c24482d305a2114c2248a53147a290ca7c8a4b0baa242c27884cd1491007e03080570e12007c00b84f7000e10a424482d3139a284c116846b12322444489890f120225cc1838a3d15260dd45248a530b4a0954a4385ad26c21d14264933d27110c1e116802101ba01845098333000e117c125824707fe063c22a8865060e28ec22b8a470bc608040ac83c3195a174c521439b86b6446a183c18f000e10a4183950308161efc40985d3042e2b62124c7d10b8108863c187b6814b057c27940898b8e152a02ec5ad080d007e02e8061003e292c1048a4280bb018419980070c5618643b7880f1486518c003402590d6554200fc51b1399005e110808900ba2b141cd9497004a00a400f80170739017602e83330112088431580290c32005c0528af10a2a2c3c57094810b8e51c410488670ede055c2a540a5814a02241d2939b04910e96a7c839b80c2292c28a8a44814b0224052851508f5029605283a500ba525c4368029003e009400b839b1ed217e457485a70b662b3c0c88ad884932b4428a8adc80bb132c003844f000e113402e808884431d0c23889df13b60884a7789e884430084376885104960924a4094711d8e272c41882030442109c4ea447180421bb4046851715a253bc57a8851156a001c2149399122253bc57a847104122bca238c24b048e0924a388ec7106620c410182050786109c546939515450e960308a128443063c01080e90bca001c214824b048e08844eb84711232244476988e32ab205641758771074a0f0c4e940a580c2292a044c061139901760038445000e10a4010845f0496091c030848908fe28f45098a45045a2154044818f0f8e179437989191222) (ReplayFast.packedGroup 6 0x25acb57499f90c6267a27dc4fb191e1a1461948218362208255dc24f0a112ae61f58cec956f1a0c33f8cc2956b31d43408c7695670c6c2118ab1907627824abc27312ae36ca557ccd1178615d46644aad98ea377421d8d928e53188c3944aab802a5042554c54b0a8e16cc29b4aa79af259743408cb2954b2a941aa833d22452a969328343226d2a8e3d386a306112a8610281e0823f17bc08f474790d21d1a4cdc341060d085610a899a84771c3c11d45dd8c7a17723ebc03d17bd048e311812286471f5c1914a538e76294a112c22526c91bc637e86f08b031ccc2c0482389ce2b9a369c73b0da505a60b48822800b098c00248bb8d5622ea54fc78f1ed506ee7c381ba953b33e465d82651a9d2a6e1f68b7c952f4ddc13c942e952b0d541ab912e95274aa4955928d24b20c1c91a4a918a8e0e3cac88a8fa6d6395a510ca870c46050235cc301002e1ae24c7d5910a8d0166510898f00b116562ca84ee950f13bc2718a778b7613d24b5c96b14ed284e78c8a12950b2a1454384390876311a544ca8917f2346c1f08cbe95132a241ee83db17912a265ed83e7193927364e68a88951b136c26e861b1517006c9dd49cd939a0f9c1f68dac951332fc67483eb17912a1e68d843d18c92a166468daf086e3502541c5db0b22151a136cf8704d922e6225934111712a06255929694ff19842b244e589ca301a53ec44f112529ee099821a94db003c536800094bb0f9c2038a5c86470c8c2104a79800212747884a7797e60f3c5f1446faa2a11ba0f8c00703e129d653b8a749417282c5ff4a5d87ce29745f8493992722f3a53bcd6b087610b465c4a75986e30a46154a738642107a538d48f024929be42a93a894db12dc7134a6b99d630c421d8cbe94d32fe42b98da094cf2ed42b98c8294cb15cc6e2473f85c21cfa531d5bb0886504a530c08f0ac91ae609286b8845708ac5f949bf854a26fa03cc0790a95297621689c094b715ac2bc8c0294b34a8c24d929894af178c7cb8f4e8e5b1cb42f54a55854a181a4cfc271133e1fec2f54a5388260caa525d1951a964ad2524c41306c619ea4c2c19d1309291e1118472948b20f440c4a438292053c0164a41ad5a2bac90c82872361261610782110336261251fc233019a044a51eca3d05220a2c8ac4a3d9ff20a148064a3b947628f48cc829120b528f614982971ff128ee9489183052a40fa51cc71d0dea1bdc1844a37a796410251ad187254e0a548234a339f1a096a518d1871a964a62517c4af09464a5a516c291050a4042513d5e5144d28a6131827d000b38c40024a27a62a049250ece851439287e7a5866727e6125a50ecf4b2a7a124250dc8690e261ea43a3437586ea115a50cc0b30059285e418883d0e3920969dd801b1049285611b81128333001c0f381e9008e066238cc78d13c11b4e20d813306610f3636986c90e321c5c13888b10ff60f32509c463013600b410d81330785284658487b4941b0e4ca938330941733141ea8d56940f412495682952311062e0668233278258d478b81130ca6062a500c0cd1e2e25524ffc15d04e527c65e48cbf07a232a2252c54b0a8e07342c885da82e318640b84027804e2a1c96c84a525d5009e25784a3004d11f6020909287c711f44f883db07c62ff24f8c9f116d127e625793748f171e2c33a49f7a3ce4614144929c93e70a34149915a93e30fb41f48bd493db118410d4723863a1c8a00cc007003220524f3c9e7097e27ae259929c93d320cc74a49e7a08212c482549e3824e04c42a349e187822e741e149df87660fea4eec09b07f51656271859509e9276eb3383fc93af275c25984bd2489275e81084af204926d64da808a93ab15eca0e49d393a64b7425192ec93a712bc531472f8e5e128c25790dc93a3276425184af233d27366108bf89397003460a49c9ae361244742953c938f115cb8d8ea0938b2eec5e083df1799270e8d882971ffd01e603c85469383101c5dc49bf90ca20524dec65f0c560e4a395d5b30e56591c5f9472b8e5656b23a1c4b7095639920e1c74304a612dc0e149bb979215ac5e346b98d72022a299c5330bb526e665a87c719d526de42b87a08c8718fc32194ed237d26d632f86610a8d269e301854a831703ac0c5411f823e16bc2d48c88934b210c41a87b691bb237482649a38cce5c62499c4610bd617dc499414d829a00b21d3c3a7097a12bc83649a1897a12bc820499f84e21eca4abcdab1b060614454895726ca319a4cdc12f0f9526363ee8f56930b1a8c3ef497d9d524c748d5497ba6ee3ee24afc0e7092d255611981e290131ffc40449538f1a17aa1cec3f3073a1ed24a4d18f22ea0d1c87a494787820f0c1b183fc928b218c32a40218df60b74010846510d209c42f5493987a232ba49ac0050501007e0f5801e8d531aa4499c7d701151cb6396878b01151d0e4c6874327f646d2498c22b165524b62c695e2901320242f5472b8e560f646a7492b862a12523c6c78d0f12022a486c2dd00421c0c37f890b86124d6a47ac6b30bd523c67dc8f3291db1e9c3d685ea91b7236c86648eb8c564caa474c73b0fbd2396472905309364142472c4a709664aca46ec4b3253d1e6600380bf11251e5681f9287096e4a323c9c7930f2a4b5c3cb92c88f2b1e543cc92cc91b712c486442a7a57e0a9a463d5a5028d230691984b1246d)) (q (ReplayFast.packedGroup 6 0x352c977926f0866437a02fc0572d8e03dc79796c70126043408882fd00ae0fcc0f093a70216017c2a38b7d0bb62a0c5ce405f81263cbcb63810d02220bf402b83f303c25574199879102160c0407e96c3078a151c53b9631038210a41b182bb088a069c0988619043614bc048855d005e009c565867715ba53b45438acd15760ccc12882a7233e4ce48b7933722b611dc02f87f4854f086487287c9249509468bc922d0f9243120e0c0932c62043453b85471e5e5b1c08882fd0666042cb6182db0726070449686b70246395c30c821b1bca02442ae808b005e18bc1288be914950946128872f13a6128c4e884af288a208489d425193b2352c12d90df104244f20f0c44d02a6078416d41c183820b6a0f0c1e10383105c1c94195812601a44d5849708f60c5207bc44f01ee0e4a02bc093021a0c04b638f2f2d86015c3d787a70f5a192c35181c100d206540488d71008e1d943a88aa307ea58f4153818d099a0944246854e854f4f740b78b008383015c3d387ad0d46192c16980930222042c08683011e5e5b0c3b28751160e2aec15386cb0a7e070412c42a780ae1d941fa809306021e9c3d6864b02165b0c3a88abb0eba4e9c3d782d305fa0434b63858b0da60a9a43cc84b027e1ef202bc09306023cbc02b806916120244023887911762c5c5768ae91dde4d6c0c64b1780d20244023854701263cbc45d89ab0a5e152c1808b0910f24e9c16996c30dbe175418795ab091a1b4c586ca0d2d8128966cd84370f79283625793168da71b4c6cd48798dba56ac422479d9aa633041328cfc8da71ef421d87c080af024c088810b2d8e3cbcb6180570f0a0fcc36980470d9605fca6681c903362c5c50946d38126015c3c283010da61e742a585bb15d2009a3cec8630dba21143e887790bd51b4e04993a700ae3a841f982d306023cbc45d85472bfe395c10e87ba8b170c047799419138a175c10585d510f22bb45ba858a80af0b4c15f80930222043418096c71e5e5b0c1fa8333004e14a4b3b8b0d0f524e9c30386d3098a1e8c0238393141a564402b83ff2dde2f8439787bd094612bc89d81b125651b4e0498301161a14a456e833305a6044408596c71e5e05c4369879d0726054c5f68b9f144a15043e8853697db024c16982bf021a0c04b638f2f0dc213b42dd81a707fe2f845f5c7f717d3128c25792b297c327646a592d9248a57149704bdf8726048c58c4bcf979e4b525edd2cb0e164b225e7d2c521ae1d148cc4bcd9aee364c2178ddc978f0d8c16d4bc5888a4c0a56ccd75085e376250cc44f13c9109e36c81870e3903de1f9836301ed07fe21381ff1431255e4ab8ad9183d278e4f18140826304c42cc8170978310ec6be4ad795ae3464622843b1a59267e1b38122832b0654335899e8aa7154c1ab833d24e9154e8d3834122f110ce3928552843b08742194ad795ae365c21e8c6295af10dc56b4bbd8b8e13d25ddcc5f18d12ee6564825a976b4fa418a4baf9ae221bc3514bad9cda4d1a550c20b1541075e1d482da839b075c0e6821a974b1a544ce9588973f0c0433e8ae890f314147c886fd10f12c662a58b190a8d2e76296817093cb1b844f24b9785c21682289c9f11eee144c56148ed91da0ada5bec7650a952dd6197953f0cf529ee0978a7a96bf1bdc33a443f90d610fa3d9c7850f652d265de83c717811ed642388390f6925560ce895495cf3db48b9411d993a2f246738ceb1862337c428821f02392b563d7807902822b543034ab7956e2b9a4aac5bf12a92c2e42187a287970f841e549ed961627b2567c8f509b527b65eb83e71a311c9e0c88ace8657151c2a587270b1a579a099c133025e27b41954b4796d21a14b724b1bacb6333c33f8cd09633164429b4b17a682150258ac8f509c10f261f083db07922f82588c6af0d66181c05b4b0f90c61ed2586c6452cee56ac7c84b0b87c20f6c5f94b078eba35c247ac6af11e9242e357870112152c162cb854296072d1c64f851f19392c069b3950f0a72096257fcccf0a32333257ec76f1d061952425c84b1826143460f4afb827e060a57cd5d71f2120be34f882e95ef598c6674af59a4634a21b5c30906d527161198b9e93574f74ace870103190f8e1f189c513560faca9b49ab9356330a579c94507e924d632a893495e304ac9d748ed8d6a1ac4476411d827e0472577cd2916ba147c6934aed8c2256fa551c7ad15452bae2e5962091631b744584ac980862b22574cadd14492ade3428ab71b612b9e55b8cc095cb218c40b495388c6254a570c3e7079e2faa0cac19506192ae6aed84df09ba1f64476493984fe586244cc6cf0f1a19f613f867c85f3226417c85ea8d5b24e45054417882e570419841bb8f0a06ea0b0c61b0c26188c356412182422f2c55c8cc0824305840904adf99a215f45e14add8c36184c348496b92d6329454e4a65a7d6050252dca5b14ca301a56ccbb722fe2fea56ac6152ac111f601e847c95a343143a2926c959b352c241892312ca2b34ab9917d093a45ea566d1b5093a46ba565cacb234a4be49398f9b04312b2e6a591b3093a46b2564c03b007e427207bc0f711252b1e41d88310f652b1656295ba8d1b06c43464ac59ece578a496c4ef125a13d2561cbc5194e0f4465e4ac1885e32d255fc0790c0d261611981e903c2083c33e89848f7b31fc3de8c8a957b) (q (ReplayFast.packedGroup 6 0x2b6a35cc93907fd0e463b287b70a8e1e0c72b83911521016627784eb05a20af406b85d30fea1ae43db876500b21e520a0c2ff1c3e255c4ce800d15b6199c24b8693003a191c0a0495792ae597c4afd2990966411a4abc2ff121619242078c15082224e62578a3692171b9434948ed8576298a45dc2d1059a0e5235cc301002e1184499883b0d7218ac210487f98b6101c2bd811c880f101c4e08bff085a2fc208ecc5f0239164600e8590905f352c80746ad94162b84356482d8d6a1f7a077c23701dd1866b8d86189043172440d43f19f72153218ac3f106291fd641d877f0d711fbe34f882c8f93199c4af475baa3a2e423acc9a50c8e5582382c7051f891cbe29d84f48e0b433414a90a08dcb199c56d46a38a1203e4a5046718c9e022a1ffc3ff2ce1189e3c683c08c333e5c2488e850cde0f02145d6610516186480840fb8e0a03ea146c28d210212c4833428d897e12cc975428b851a0a2c8404619852e0a2c90c43d5946a270c14983d481f703ec17d460996422d5c1f58b4a8ab7151c2a5855b192517f64dd85790ae6336a2c8c01b034e1b922c5c78d07791606a7494068adb224c41d85508ac7069c073454f9ef6159a27dc28723c905360aa814c87ab0a4484043cb87962d221e4c3c907aa2f541e78bd287ab0f9c1ea8d0887ff28b41ff44a5ad36463a251c24f031911ee37294a087df528400e83ee88ef4cc47bd96f6886b3ee49b393310ac2158c3388f7a886712dc24e9042882f15ac2bc8bd88823003413d8f4b04fa05b4b8c43ff93de3ffa1f8c977232a0d348da432b90fe460a18ad187251a0d5c95542f994f60cba032c0f700ca0fec04982fd00060ff41b2837506fa04447098049048a3cbcb638e230c12277430c846916310b662a3858d0a95019604981110602000c70996c71c4601a403286192dee0b64160852916310b6600182c79c460ad60348026854f58a46cb4195885610e46bd411d977635bc21a8db48007000c07bc00f095e0002071c56d15ce0d0c1ad922e80f71d7c5638a7c80cf36dc6df8c011dc6362a02fc6cb02fe1754071405789ea13bc2c9876e8007015c1fe805f0eda1d641b482c707f6024c180869505fa043479796c300ce01ec16d8bbd023a115c00195bb135603da001c45708ce0ad4270808b0f1a26aca9e86750416000a08ec09306021a543ad82c7021a0b6c1fe876d0eb20da419983fb05fa042c07e96c71e5e5b0c3048f4b294600bc7508abb0c362b1415b8b1b07fe119c5e7811d0a6e25f46a58ad105b24b9a03dc09300ae0ff402f80670ed60da41fd830100f6115ca468aed2b3a03da03dc76b06020bf4a51948d15d9019e02b83fd00be1dac1b482c706660fec04983010d2a0bf4088810b021a3cbc1e2886f032a0b6c0338457182a292c03d8b1b297613d42d38ab709f610ec4448c231c1e3b8c6fe406780ce277ca5182f90436186c20e419580ae0ff402f876b0eb20da416383fb01260c0434a810d2d860afc0ca8457182a0a9c5d78b99004d0a9e19994bb061e292ca9e820b083e21d428c8c5a832b015c04983010d2a05de17e81599e96009a02fc0572d8e3cbcb61805f008e00b40348093060203de34a802680bf015c1fe805f07260b4c1fd8bc5089e03dc22b80932d8e3cbc0ac810d177a0c0434a832b1356009a0acc09306021a54437802700d206540f040f78126015c1fe805f07260b4c227844d07f62f1417e811102160434b638f2f1e96277caeb94a304363e4430d861d034e2a1c2528d2b155101ee9758d4b2361017e02b83fb07fa0d8c1d883af0126042c088821b063e2f1419983010d2a0bf408680fd2d8e3cbc02f82db2b7657dcb18818d16362f3c9898aeb0bfa03dc2d9807b023a1fbc098cd7b1b2e10b463c411da5ea352c8dd407ba61246dc87581152609017e5e28093021a5b1c797805f15d6069c6958bde80bf017c33e854a80bf0ccc18080fd10de151c2a588bb0b22069c0d48985297624e431786951636017c96290d702ee466202fcbcd2ca6146456c405781260444085810d2d8e3cbcb61805700be1e9c03d811d008e0e04a668a1307e90476b638093021a042c088805700be01ec3d687a70f5e1d0417e8f2f078a1d943a8875d0ec20fd478c8375023a23b416d845512aa0784013411d9e320244017809305fa0dd49d3810b021a03f4b638f2f2d860ffc4e281c115a658c447a8afd01162aec339953d02b204c421482bb023a12ec25792f5248e20bc870411d81260c0403b89570a32047434191b125d63ae46a54131ad8e153c2d38093060204c43fb8a0c8263024c18096c1150a39c4098425197260f0a0f0cbb5092d01ee1b485812bc20ebc208821a80bf015c04982fd0222042c08696c71e5e5b0c02f83f50f0a01ec02386cb02fe533404d8627038e284c19795c105b501ee02f83f500ae024c17e811102160434b638f2f0a8e0784296807b06ea271407b41e181264e9c02b810d06025b1c79796c303c20cac4d595ff2625078618096310282288456a890b0c3a0fc20e0c98d05763d9a098c8890a32347207bc3af043610440d3405f80ae1e440498111021a5b1c79796c306660fcc9d3805f008e0de41b3817f005a082c03496f70262296c07b41319e5e5b0cb638047005a01a4049810d02220bf40f0833313ca024c08693a70f220c045f580f793b2) (ReplayFast.packedGroup 6 0x27fa373c6e70dd2230a470c01311c105460a8814b00592a5606a805090bb2eb407d484790ce58721a6c61d0f1253a2082c2631c6204121a5cd2d1a3210bc689432b86562b341a5885d21ed0d2e1a6834b22010cae1958a95231e0d6487a46a99066211a212c6a908492b361a7834906a244e252fc0f306051f563ea8a5f281243ea565d5e91bb12b06b168b3f16e210b45a24ab1984e2edc21d8bfa95470bcc1e147d5a26a1f548ca4a9b9f7e3ef41ad8fd6946b4d1c7a58a3480bb148402e4a6595e22992549c3b1082617aa548c4150a112a165428b670a3634f2542c51d0a322d922bbc4610651141660b85770af2302a1d0c45508c20e82096c415025a1412540c86728b529fe81b926f094249da538c31b156210822c8c5912775127e24f90348743086c1d085ea943b115c50e4a0d941a12c4259908e94d341bc1a290329103073c4404801a066086483746798ff6200433c4a6799e233a42d78c3484c3004c13045cf846a173ca824a638cfa20144234a4d818a03440164a399f724d9c1414a358a0a140c07c96869463175c18c4a2d896e12ac9354a21875e0ec417c82110435283e50783571427423c1439226941f0d5c144c29505124062506d06f097e4bda4ecc06513b2282e03281d294130a247ed49d993b22b6a501ca670af215ac5d9428d8a3614645aa41d383a60a3220ac0f5082927be68c8c63086235a24f2d1f3050e41424efca8f268119d641a86748c3f20cc30f478b891a1e2a4ecc6452b55074e25e84af097641aa0e4c1d30392086a052c4390149274e81991d7050e45e244cc4630dba22624e5c28720411d26320874904b52716327939c9387464492f83452575106e39d952085f3086c20d82f89383026c1e14941928241ca4ddd53319dd1fd63fa83028b3320cc2cc49ab99d62b0465f49a7a34e41bc143920c8e5b419c90282872341166641d88430e5904d609a8598851f401c8de828f22d10d0680383411fe9254e10e8aee9217242c4a983411885254e93f833d2369242e9669261068a4652423c83b1086211c396413382660cb23fcd51d266203ea3fac0fb266231423efcfbf052e4292388cd91149a31ca2b1c291052e46da0f0c1e1003600742b146d5808200dc7f146cd817e2052360cf130d8502be05786c08d7304ac33d40598fea016436a86cd0db21fe435c886d0602005c38882d3133a0f8c485878d077a0f044a9831f040a1f7c2d985fe87a70f4c31444938922124c4b5c61b1a0d1fe63fc89e692af0b5402c460992ae280c504446988d21822207c40f208e25ac94c48718936410a3dac87116b50f361e6875d0f6926861808017147113962728d90931b1064416495f90d20c0400b87470cf505b60b6895e930b126c83b497d8d3e19724bbc301002e29c24b5c4a12545257e07c960c92af4a74507904092731a7c7db46b98d72016438b828c884f0c0400b8865084d242e4ce854d07c522060a581c501ce00b229ac5351d191fe638b80588b1316bc2c446b98d721fd602c8301002e1c5c36688528d7330547cb899d00b21c5c16786b8851729a42bc856b17ed06860d088810841016602c828b05fe05623f3d29d20820a548c2476785fe3d2a3aacf2729a115763aa87670115156e2a3855d0ab51e5619895910fcd0a2e145805910d21fc438e428b85161e54a4b969089831724b66428b8f2a525c02c828b15be5a9a145c4c105151e5602c82ff0f2a1fd4b2f828c8feb0a2c4e5899c8f2b01644f346b9ad0a597cb5344c18d724a7426090408d7312d425b904a86e7029c06c405980b2040e17f837280b3040c02c886d26a2081431481030a7e01641048abc8d6f268c04582c914fd197631e95d304b5153e827835b1fc1040e08183e30a7f26844af410385fe040c1b9cf4b15b5040e199805910da17e42e39351040a040c1dd837306e25a4435c437380b221b42fc85c72d220dca234c46907ce2a6a234cb2b07d22ce208ec11d07da101a1b9c05910da17e42d99351040a040c2348f97001214dc1dd89a10cba0dcc2a341038666016443685f9133a1adc15c82cb020614fc1b889a11525040e35b82cb059a01644ce886d0bf2171ca2183010a9e411c89690cb251a06c40818b428d73268451846b7933a153c32ec3331461153e4ce89a089d7495c8c28345254110ce1c695850729103e2198a8120810f2e039826c872301349ea41419d42153a036cccd0a362d3202cc2ff00b201b4344871b0282257c1c88adb092e3d2c03883a30c5225aa0a0c2ff00b205044d043918f0600343db87650791050652d800d157901b6036969112bd01b660a8411001a26740368649121501b649c965e80b30c0400b81410d161a2438d87f900b21c4c1c8806d15b50e463c187b70a7e14f427584cf28cd0506180890b0c920e440a08ada8723597c20789cd0a3618220a0c2ff1e960ffc60a800d133a1ae2036c49703e601b426788d280b31c4c38d8301002e050434586890ff2016432e86b70d66134c32a839107930f241e595688cbb1a2434587130e360c0400b84ef09d6035415e80c70fea1edc29c8a6115b605e6b6d81f280b30c0400b81410d161a2438d87f90e260bfc02c86b70d66133c269865504fa0e443ca86b902f213d4a7882db0baa115423089330f0619742fe8a5882f302e42738179134d1e569ea80111d62)))) (q (q (ReplayFast.packedGroup 6 0x52e41984f8817f114c2eb80bf0eba5b3c30f86a52a9902fe34a80bf02950c661168106817f1b644328453000e035c2ec96d716da287498f94e31032191c31693cf017e0b6c33382ff2b76142c238414b86320bfc0a586d908a6175cb668a31072211c218cc14b0bae1be436c88652c5e114c003881b10320c6432380bf0882199c0f2850a82971b64432962f08a6001c2c586470bae2cfca7185ff10320e24316860f017e199c2ca84ed01a21104285814b082916562c583890bae0bfc238458b8db2117a276c2db1cda0bbc469438987124f92238c6d908a6206ca7185ff0c5a13b423880d71c2e0b6c56284f089db0c042e88dba89c70c04a10848f81260162231c8650e39117e22996ce888f020c5a6438388fa4e0a1a3d03b20621fac81e42d984d22b1a164d20122b20d148ea42b58f660fd2099ca210265096630a8611125d08ee43286470ff61b24387887b0ce108c600080492db1083e26184ee82ff1c9408c88c682e30f9c239411182be15ccb50405f856a0242001c05709de4ef42f5400180ca000c0008ef71e9e123c0488047005e0c0434a87912b56191c3178e230a525b1c088810b021a03f49aa83c90266017c9c18927124622544b28171231e45d487a83472ae505c66a5832b0576038c79d909b06b6433a02fd1852542086492b400380020bf452b4001800600042458111017a54ec085830128b201940b893128007017c0018a2f14b105c622f8508817b0c0434a405f80025a441e2805f134a3e44088953b000202ce180931280bf0004b4880010eca003e4f68cbb17860f7464d400186021a54086800109de02f4007805f0462044418080fd2a7602cc3d782d305fa1d9411d81711b36212c3798a2510f20f9c894417186021eea059c1112a76043400084ef059e017c118830113b20b4c1ca832b0f7500060008231060205fa000c5bb0002017c118810d060213b427a948b016605c4169800705fa08ec16c8b050c0621bc4e24171821a1b8427a40b3846204347978258801f017c1188111021a111c2ea84ed03c602cc12c400180be0444086820f1072003c032946b02e25654000417180ca118c1e48a788003003c000846108c60ccc271899d1a962864749887f05963c2a02fc10d00be05c441c800100ca51ac164800f08c2118c1998a191a96138c4ce887f1d260e0c78544e38eca1f0a164c44d297505c60868231060205c416984ef14ee05fe7978add09c505c6088810d05fa178c032810b024e017c11880070b2a0b3c324837109ea13bc365858b02fe02cc0b882c91e191656088806500be0ccc11883010b2a27445d2953b1a96207451792988b2b0bf42f1806506021a540238785136505fe2ca817e8d970c0456e405f8222042c02f8ae10d960774a31405f84620444085810d000e3cbc02f8ae188c6559c00083c909363c4202fc12700bd11f6564847c8eb333ac65a8c3107f30fe4760423180ca042c28483010eb21a52115c22b1b2208a4603422b846208aa40ec3011096366c1e8881d0602212c1e88ae11ac90e661cc8e58948b0f441ee8d0a8bff20d452243618b6614b41b085ff107649ea5c9c3471dd528762ec81e88d4b1b644ec4139841a04e2318c3b504f90b8e660888919cd079e31892f925ca4504939924908f21a9420082e283931a0c708414f9e9628720a4c23303ce05240a781c896fb50347b385da96eb31d428c8c7296e3349c28c8d2890f30c0443c4b658a1a378a5a4d00302f643f25a2c66b2cad2636315898d0bd51dbe16c8e6c89d306c4871424984921dbc40941f186a213a20e4c1dd03e20722534c835107a2052248c7d310ce2052058c49127ce19bc05847439e0a1d0c534459b85260a4483542118166166c108439d90160e7220ec7d3111902c605882110d6a107204ec09d06b6163a503c69f132d0e961d29285237e0d0c8a846438c864f22123c24700e600b2212c0070849158e2b18a068b37166c2704633800e02fc57241af835e18c631892f70c724bd2318c6310c664be2191d34906452cfe41c8d3a932f18e44cb4b19989612bc25e905086830d0419e835720792c5e0e9957b15b52b9e5739039096240ca573c4bf096649c2534d0371e0a29a45738345093a4c02576c30115d92c1e142920888ff11fcaa64b0188fe59e257ecfb905f603ec9f34aefa18243b44cd90c695db4f349894abf8f5e2afa573cae71ff92ba6303869495cf40d41a2907695c3143c6af4ad98a323272191c32301152b569d385da95a70594089422f83fa08ba4e1c1fd1386089c5bc4139842604e420a42a7a71a0ec47b34195832a0a9a568c71b11e9270e0fe822f17f124c64cd90208f97008c2988a60803f3a8400f45538aa6270a117c22f126115de2bb87ca959b16bc5c64acb889a0ff233ac8330ce912669b384988997132c5c3473f82960412299c5db0a661cfa54bc40701022b02527c6cf10f927feb0d96b88ac7158c84382932001214e38b885291630cdc943439d8d9e2014458433f867e0e72244c489159504f60ce813c83770fcc0dd478b906227fa2dfc7010f1514d62df853488db21ac23648b9802e0c045274193868e064a407c647101d225e22788b8904b091c412439d8f0a0e72125c24b112d1106056844085c70d1c17142e5800e0b92524ca971f2d27fe41e8a488033218c00c46e987a2) (ReplayFast.packedGroup 6 0x18e41b2860b0e4a4264362896f124a3aec88f46cda23e0c1c88b42578802095a24dc37d06ee1b340249131012201a424d91328d9b0df41bb913106ee0df42598fe2818303040e2809b10990bae37682ea8d970fcc31446c992ca26b2350c1190e4a56da18bc35902321c9418b41a1888a06820c4c18911d50d36358834c8cfb00543e542f990820be22dbc8670b6d04c642181308cf301ac350467181ea45aa0cfc19f14e508be4e185ef045d1976420878a87df002c559412d87de501a022c0450259068600381a085570f8415542f98e760be20bcc66702f10d2e00386cc832b06541a546318316042c0f6932f107a3af20d2c1a50fba585a315c5cd2da9187e266818c8c2f16ccb7345b78fa216da2f0c03b0cb907b62f0806503da186475041ed8602366c42581ed07ce0194000958905fa55741808d9b109607b41f3806509d300040348e23047b27e44fb41ed9e5e01941809313019e000407e8617103a187c034849511b6388c30d84e9047a07b446082bf150d187e00095888c2f01942f08f970c320c0407e82fd2bae1bca2f0c3011b360c0442585e107ce183e30786170a1e335230bc30119cd183e18085191639178618085e1109601dc6cd82290ae6527c4548915274601dc180884b0bc2366c1148573293e22a448a859d00ee0c0442585e11b3608a42b9949f11522454453893d02be37ac40f8f008bc3178428c8b648c1b169c27884c88bcb2c1c8d145e39582146c62d45d98bb2217c42a8ddc8bb3364c4288d968b330d6c97b4561a296450c25b84b50ac1165632485b08b172b4458845619fde0e248a744f9866e0382262c48d0989072e1318e3127b201ac03781ca89db2e2c5968b731dc62e0a274d1850962462a238c7ed0a22146c69744659f7203ecb708afc88bf528402c411f823e580a154c401055110c643487b680bf000402f442d836a02ae02080ab028d08ee325823b0cf1109ea19957287d327cc4fb434d85e21c1a18fd04f068a40ba135c9cb238d077e31f874c830f13a48a041338c5604ca0bec31f0699001641d8833000a18c2098c833076215da074c107026210b40748bf282632fbc074c0e902fa0fec23281310e22041c21681de8263117c09880e90d4a10a422f8131098211c20bec10702fa10b40c3871103bf1464b2e83010a362dba0c3c47108be04c421481870db213020c3c47101d20fcc6bc8cb30d0a021c2be80650d2a42020bec47101d2117c098842908622764260965282e315f484040e988be04c40c38d7903be1b64b2e817101d22dcc041867f2d221a54049904a82e332cc22f813103be1b64b2e81871af219fc1f5817d02e1077e238845f02621dac0c381df06022a9cb48965d196605c40be8107043e35e442b96910602021c34a89b11b1a3e5c17e8f4b2b1105f60c38d79020e10b42858ee304c63e5c6b94171830e35e442b8107043e05f41358171122a26447d941df830e35e4083847119665a440ef885b0afa021c0498335027606c445d8fc483bf10a422f813108e210c45b9965d0a3e13046c84187820e1194216845f026211c43af8429030e35d4b688846830f117c09884710852077c455855f030d077e22f81310db2061e28c965c820f041c5a183012cba117c098851929f631ca083cc63045a11c422f81310852001c27c86d9030e0bfc2138c3b0cee32cc06e855f1af2216c1f48473122a246446a89911136077c3e787d10a220214636829f020e093405c84ec83bf19dc2148da50e821e6c3b8877703be18da2afc0070ebe26fa27cd65d0a3213e4639450b810e08a442f86832d6e05c2238c9ef08e2315c2158c4488e310b421b8d1288630c045b9845f02621b646318d690862346421484c10a361c42135c17d18c635a42188d1908be04c4214826b098205f413584651af21c243bb872b18c635a42188d1908be04c421487112d9a169c55389d484d711946bc80e90c2e2dca074c50b18c62fcc10f84651af2117c09886d92cba215c36786dd1ad210c468c8429000e32cc553969108e203a403b8001059e26c4540826b14c63632074c4652d2211c422f81310db22a9c6318bf3043e35e4b2e88570d7635a40c782fd05aa33e490f86ed1b161c342f280e912f225d44bf899111c61834b83944d02fa36341318f968a1711946318d690862346422f81310852001c1fd8899150211c622f81310db2597428c871088cb318c6b484311a32117c0988429000e1d7c27c871108e2224c6d28ae52cba1b74367827108ca147c5b94465913219f42328a9d1c6113e622f8f69026111c622f813118c635a42188d190852001c2f79653054a109a22fc45f2c0a318a22fc43b104d110638b83010126074a1cfc5990ac103860709283097649fa1c8cb9907790386070903d0713000404943138f0a2c3a0f4c7131521066632495aa81c312f493f40d1827a02fc9b880bf01c2066406280d10196018c22980070bae538c2ff8b3f0f46298423188810a620794123838881c3018c22980e10332035c05f85d111f654aa0ccc19900c602fc22985d10bae538c99281e911f614f42b28c148333018c22f413d827a018c22996cf0eba0f8a09ec5d7073e018e1c886d90dc2114c2e88f2f01260b54119813d06264c4c03181988723174436c86e11cf208cc06584530bae4c7c08941998bae06621c4c2bd0abd)) (q (ReplayFast.packedGroup 6 0x39633485808163000411e40ab90be291a04fcf4b15f1026619d957280fb007c4ef404d810a021c59640418f5e0ff2010c02100ca0b3c1d34021859a0ccc118814700420132019c3011795008631c8021006601043f586a102f605fc4cd82b9217d01361bf804d00fa01040a3823106660ae4166924f093643a2026c231004205ec03e804d008200cc0a3837f06660b3408c90e50362050c44e89672afe05ca03ec04d059e0dfc97c404d89660082020c37706fe010411880210066051c08c8333259a05ec0a2889f111e0ae4166924127c6436a020c0210462051c167837706660104362809900fa013495984ab256901361998377046201940a3802100820b3c362809900fa00ccb2c92b50cce05ec02694ea80fb1c9401981191d761c3427980ab123e248c3f293d312ca1b6c5c9957308ea12e403e8fb3048237ea04cc021059e0ddc96584b725710106167837700820b3486c404d82321e44213814480830ddc1188021008205ec16690d280830ccc1bb8231028e046401080410c7200cc03288e50cce051445189872ae61e44a754041846200840a3837706660b34869819921ad0086118814700ca0b3c1bb837f06660f14026802120be38a471286c520a2027c150804105863f1a020c04108ea1c9408c870d1d7613cc05587e50fc6247c491821f03564f4c4b286db172655cc0ae94d30eee2414484890311fa08044b083ab01321a6c0c9409f80ca0ddc0109051009a0dfc82f823100820ccc0a3872504aa11d416786c51c4a38a408c8243078a407c34f936d09e602ac48f89231242087c4b393d3118625949bd86db17261d34ab9815d080a100c3f2809f037e09049c08ea501ca1b9c0c0409f8ef622cc45788fd12ba196c1d54021809a08c40a3806506fe00840c383330e4a1fac498888b03bd00860268231028e0464032837706fe0df41998021013e02c416181b2813f41bc845863b085900860268231028e0464032837f06660084837863b05863f5c0d880aa804301340a383330e4a18e43f5802113021d32010c04d0042051c0328231066624dc16181af1f92236404f9064835f1fac39281df0e1a260c9bd8ed51f9639b40da857f26c63f32026c14700ca0b3c118837706fe424482e906d009a40ac0d789511142248c9b6404d86fe0b3c032909104620084836863f028e0ddc82e8333080212745c98fd511e64f4c02688a313022544ab981a90f220c5c83e80ad01b20c0434a84b1211906be0d882c31fa9027e0da809f20c502c63f58639028e01941678231066602c20bfc039036205fa0c3c231028e0ccc1668fd7093606ba0a3c06506ca079c1bf82cf06ee0d1c818818701c208c41999033028e0b0c503901a83cf0d9425984bd24dd06d62c68e6c830f0b3c1b2927d059e0d949398065059e0d9425b903a828f1fac25a8fc2813f1a7404f939129c22242010c06506fe061c0a38021036a0b347eb41b586fe0b3c032909106ee417c118836501c200e4ae481af857240b2010c231006612fc010814706fe0b3c985837725ae0d94070818705720b3457795c924a5051e0a384bf0369051e0a381b5035e0084032823106ee0d9482890330fd61c2c361896927a62e4c20082b92c85051e0d7818700ca0b3c118837706ca0ccc95c906d24e600cc08c8147113a4f4c5c98401057249220dac18700420194167823106ee0d9419981b525024b5484681190066051c44e93d31726100415c9250836b0084032837706ca06d481c905b13360ae481441b5846200cc31c81af030e00841bb8365066649c40bf87eb256d06be1b28231035e061c9b68927114a25441678065036a40ec25b927c836b06d411881af26da24849bd892312ca0ccc28a41b5846206bc0c3936d124e22944a8806506ee0d9481884b724c106be010837f00ca28320c3c18706fa0ddc0328021059a12c42598fe8833304644d7418786fe06640c382cd21c9061e010806506ca2b9c1188199267606d4167837f00420d941be81af048a4bcc97a81872416139c1eb92dd0cae0ae40f3424583324cec19982cd05720c1a0d7c725048608c40da82cf06fe00840d78065048a41a4836906b1f92139c38587eb0cb2418c23c869d118625a435e4245846206d4167837f00420d941be824525e64bd40c384e70cb20b0c0f34245846206d4167837f004206bc3f584bf25e2438427392e304ae0b0c9234199804201941188377036259620b9c2b9249502c6283817f006641b44cd82b920410086395837703320b3c32487070cce1a4c2af87a910d20c041b2837f048a05cca4b85e308c211443668747064617dc0108ef112ee02c2395c2cd06ee1c1c32486670d26066416787a910d201941be82450e2613bc53688f5136906660cc87068e2332042178c588e1f415c84287eb21050c1e18390bc8e0f019456d46cd8fb6108a362c6390c7e4ae228ac7eb0c72145225ac70d0c16265a24ec1b10072046439284011e4a051a24dc119007206c4abf8d3f028d08c6118849b06fa0b3c8a4914d096a4502118c2cf06fa126c1189145229212748a0423186fa126c8a482311fda12dc8a0449b86fe0df42b0833309361fac36286cd0e0e1c3631c874d286a3aea383c37d059a0dfc2b0849b06ca42644cd82b9212d1b361bf837d0ac2126c1b2833305721b32362c2cd06fe0df42b0849b0fd6) (q (ReplayFast.packedGroup 6 0x1ff44058365062622643fe880506ca12fc4088007073a26721b2c30106ca59d225fc8050ffa12fc25d86450c6d12ee2b189f909764a723a4c85d05da1fe225fc811000e0e7440287fd06ca191440880071016269425f45cb8b96065a2b5c8331076210ca90838e83ab1d740ea4563a53227e42b18389208d158e259929889d7182c3a440098d9605ac004816582ca58d218fc6470b610746275831f096e5bea0e3c1c703a2086a161c5b30585111e02684471785085e431821689db30642b58c22891f216c42a8e1080cf13b42888066852f158c1659059259e0a5c947431387c60c4c1e4441b8652106c1964413860e104c1c74133866604cc1954331872a06cc24783af06611cae7a587208e4b0d541ab85608e1b2e0c28d8dc48e0f0b4440d46ef86da3bf2373caf307f913e61a884f88a07140c469817902d21052355d49704121a5234dc02127a9180649286ee8b3b44ac257912c8a9f0bd4aeb43ab84ca221441483aa893b0074197403d8c92062201bc03d006e010c7df440b881609542a7440b9fee3a2c7ec43ed8d3612cc4c243d993fe27c21e6c301002e0f6458783cd02950f6618080170e2e26fa0fad39b0101041e2d98d14810312740838c6f03ea30b41ec830116862ec42ba8081044e527c45489150142318a1ecc10718de12741ec857517610f6663a81f5093a041c63787750f2230b455a89b71332246c63181f50b3a2ec20facbb107da1272083c10718e6146c5ba83011685041e24e8c6310b60f64629878f02de1e445d8857d04520fac2398915122222a446a89010c020c044368b430106542c28881f518da1be418387bf185a1a1414e826308ae27841828c57020e102a300c49d18ea19fc6318bb107d60f64629878f02de1e446168695010e142c1318f97128e2784032810720b50f665d8849d0eee15f41ec860118ea19fc4db8999123616746314601893a180442d8c628c0312741808b431c861a14616449d8c0212742f78b748c030c045a1851b093b31dc63986e706022d0c24e851118d912765d8886b1446180437c8205040e318c9a68509090a12749bc86ab1416214a24eca230d1630b41f3859118de1e0c23d849c8dcf31dc63993a71686147463a43ed87da30b219ac85b0afa0cd2366c2bb01f50f2e00d83ca837709dc0dd469f8f0a28a2154c69f05511b167da8b0900b10a8e1b182a28d7f0c0400b88d3030219f420a46bd8602005ca338a6109a21ae6a33856504264d3235bc1a704351a8e18382e109211a8681b8a2d14fd00d601a96548d374b7c253906e8cf721b42d985c708f119862e985c91b75197e5a18acd170d09561a782548cb746246a5929a8c7f18fc9c145dda6fa177232cc3692bb10c960118325056d195e2258e17112d194e1fe80d0824b0c0400b8124811b0234aac464f811a221a31dc08d11790806046820083ab07545724133826608721bec64706fa022a11dc23b0ff60c5a1b0c24f15210b0e1b0883310620b0a31bc3650d2502663cb80988c0f21ac11046038a3a2dca2fbc0f7095e5b2a20bc3db082d17b6180964506020f9c1e78be68bd74c6c17a83228bcb20f413788d2886314a43bf84308bbf039c75845918452057c0888573114e22a449e8915103e15622c6c3070fa211e22c5c08707c22bea11dc80d000e08ea2c3c7af0d290e6e4a4839b0ac20d0e1a180e087370d141cd43e9827e064a07bc9f707d21792060c0f70181160607b858a8ad303dc4f1423b81ee08ea001c0f700050e7e07b839e829303dc0a4413381ee04ca2afc0f71319141e07b8a9289e703dc55f44e781ee2ba225fc0f7149d0dce07b8372896b03dc2c844b181ee257a255c0f70d71127607b86b683c303dc0f0449b81ee1f22248c0f71629123e07b8a7a839b03dc0e6447b81ee23d223cc0f7159d118607b8ab888bf03dc49a445981ee2952228c0f7137910b607b8808884f03dc495440581ee21f2201c0f71099039e07b80e6880303dc22c43c781ee1afa1c9c0f70bd90e3e07b867a814f03dc053437f81ee19821bec0f70cbd0dde07b865286cb03dc327434d81ee18da1a3c0f71de10c8e07b860681bf03dc06f431781ee180a093c0f7024d0c1e07b85ea843703dc10d42d781ee21943e8864e8587543c2969576854f4f54008845e851b220c28d8e7684ab0d442b040af81ee02bc15b4245851a2d4c28e8ce68313074cad58ada828f4e6c098c5df262500be07b812b06ce04c41618257057606241a684f7057e1ebc53487b1048a019415e82a70406081418183f501fa392ca3580db0b8a0e9c56d8b17005e051c27e8d2b04aa13bc2ed860d12524b0a153c2c305760b5c0c4c0f70f620d9c30386b90fa603dc1b3812b0262062435c82a713190b5e16183670f62091403282bd025604c412b834d279a0c0a161c36707f9095e07b871312bd095686980651f8e12dc868424581ee0abc17886b88487582c48e8dd4847b088c5f9423197ae0f1c5f141e7948a0c420efc51d0a1e2e020dec7832a1d06d60af88610ade0b5a0d9c39300420e3a0d7c6f92a3a1a8a0ccc0731d2d064e89884af2269061e3b2964083031be40bc8c54823716b43e281910446246448988b5121e25cc0de81bf290a161ca00811b0ad105fe02584f482f7187c2668ea682e7112c2484147968a13bc56b41458602123a0a1d5a708f5) (ReplayFast.packedGroup 6 0x19f20c1c61d0a6505ee271869482930524779415187c6267418d83ba827b15dc1dc8412823b0cec1a990f281cf158407083390735037e08e8a74814b029402285a701be133430f817b1a8620f4380852d0b4656740678f1681bf0c0402285a70bde07b43e085af0f7a054c50040a5943201162f780450602594c0528081008a0c0428c8c0901be04f40738d5b07a254bc02283010a3204f406f80a50102039c6ad8c090bde22a47448afe81cf14643e8830101ce34ac6e340e78602146460485ef036a3b8c5b88ddb04fe251206fc0a5008a0c0428c95fa814b011418096690bde04c4078813d0b4e06740a884d901be3e4441e85350196029206fc5ef0262169c09e804501e20544119819d01ce1364180966b01bd0546469883d2911037e0a880cb12a9029611984011f5d011609e85ef0262169c73c80450fa21be4a2880a509ae005c2ae82d70db21f8a052c8650db2204a022c51b027a17bc32f8e79002e04c42f985f10b4e2e345b981830e1a037c022813b02a62d74052800e808b005c0c1804503c607e2022c19d0df2005c2848045040e0794168819683c7005c0c186671f7212ec3629690808b1be4a8e8509040e03e40f1804500b2050c72e41f9ab3a3ee402c4183833a1be4051852d1d1e167c41d883109b207e40a8848d05c23cf42a240df8bde1c342fa85f30bde39e45b983c508e624544548b4d0222037a09ec5ef027a088c28d8301099504f618c83010a32373c2d58081027a17bc2f985f50be2169cb298473122a22a4180813d001e2bfc043818302762c4a18cc51b0bde04c473c8b850b56020443280bf0db24de2111c5ef0a324fda0ffd2ef1a9646d20cdc22303fe33a418c8f6903350c660ff948119d1088e668822303ff07fc180851919d9088ea4b8ce883ff146c5ab419b99e2330c61a8ced0336143c66c8cd11312338c7608919121e10ec11185ad26c2521c2d286bb098602e40f3c5c709e1066e6788cc3186a10ec6748a672cbe50520b9c087166d003e0078c0701be146460440ab83360c6c4d4400f97e6003ca408080801f037c604851d165a4e9c6058237001e3034760843b0236303c60240958f060252007cbf301be30245e1800f181602ac3a08f69045614143cf40ab81be30240558519180d02ae0ff81e72d16169c227800f2d22037c6048bf310be17442db8173010230145f780e9015617a4488813b120257440d941e78d4a079a0ffc0df1812003cb4883fd1786302c34085190d2a301ca7d87e483cf037c604800f2d22147425f8b2d0a322a04603400f93fa218c00786dd0d9e1a94138954a801f07fc5eb886317e6003c0688081086e1d7411083191806112c5f788ff03cd003e3ae81ff01be302418c8453089602045f7800f10b214642e48c06801f2fcc06f8c09001e10a4ab68919121e0fd43c2886310be195421687d1180a0d1c2d596f1180d0d1e2f493ef0276148a18cc1ff001e2f5c06f8c0910c62fcc446881b14d20e2c3e985a7180a2fbc215956d1232243c34b850f0986300428e818d165907fe431844f0ebe07fc44996c914d20e2c3e985a7180a2fbc18c83c507e60d1c2eb80e8868f2fcc06f8c092ada2464488890f12021a5ca4c850f09860a84600818d0fe90c66227856d03ff1d7c43189fd0dba1b3c35285e683cf2f8c5f980df18122f5c0f384d52aae55b206fc7fb063207fc27080df078a53dc00740df863207fcaa284e101020c0422380930d121a2c5f98b2d13fa1f0c06f83f317ae10dc5158919121e144460086f9004a0d1c3a396f10986164c5f785a70d2e301206fc31903fe551427080810d121a2c33b8bf317c61c4c180844710da2f0c596822d13fa037c1838c0d05c21da476087fd17a11386180844701261e143d48abd0f850c6660383010a362cb20ffcbf32d22041c6028301165a08b460580a11232243c44d891511aa2f0c33b886d13fa024c22397150ffa144414f829d17a23004126826301ba099437c831917c602e438b93511a2a510c10385a701024d342618e6d09c21a5c4c982db0026006c02c8bef0f7e141c0ff47fd922a23545e18301165a111c288829d1802098c42e47fb86022cb428d8c070a2230043f6c4412e451f96049844720951f8e51384628eaf04c47c88e78869f0d3c1a481928e87146c6d54603a84a0b6a188c6031b2508c629d9367162d079e18881e704611ad64bd88ee8d631ac435a8322861b1d5c18643f1a71e11141f846a18e861a841a2930088ff1b8423f47db855e0b6a23ec71306f900de3c0868916bd00c601b8cff1ff600c4851403988fa00e23e5cf9103d900e656490a3007243e23e4c6fb0dee1be454595da8f8b12f425992e88f870164820876710e11eeea5096870e391e8e3c2844506361534ae782fd01ca4fe23cdc78504d91e5e60a856283bf077c6de851117111e2e73c8c551b751dee7a596bd0a111ddea4680928e9b07b45c8469980e63bb227dc6491e850c7eb42965e833309341e28a3d09f6093451e8291078a28ec0cc831f0e990666148905d049a28f41e28a3b0e121a6482f835103311a6612683c514761c4c38d87090522417451e90510cd2001c1be869900863eda3a6d05f0c6f0d4431b4199a0a2010c4be88e50332407a31bcd4b20a113ee51d86690e2e59d451d4365849a28f427d903e8627204425f8007100a))))) (q (q (q (ReplayFast.packedGroup 6 0x964324864505b602fc20688210eaa254a06cc54901b101be30a80190c8a29a40a58669017e5284a03801d00de0cbc1df81cb096a1f4437341cb8c8a185400c94a1003a0cbc324861300360adc16d801114d219a433c8f4b0a12206c05f810f02ae072c10e862b08e1086e10d8649071a1b1c0d980bf0c8a206c00c86130476072c17682db00960dcc2e48238839711f400d81cb29bd08ee33482fd1cd602f210dc0191c8e19140a58615017e036419785510032391c05e80190c921914309821b06720b6c17f95ef1d2d086e05f93d92942029e17f80a681b31924322801500460074a508e9705fa036416d40198c26189422586450cd21f4c00c86948373185433488632942501c620801d065e1f4c22582e4826b0e2401a869510c602fc56d8fb926623d2c2808073287a0f5c3c1816f08be1f4c0dc842d2de20bf40b786950472086c09a858483732b7434a85951036161462786e2814f1a5401cc2fd047500d601a866905fe3d2ca518ada806b1c4c15285c300721c5c16681b915b63d8c1d3803505a2052a01ac71710ca1c1c02c8e1f2e2a0c043f0862d060e10b43e880bf07f60ff401a8207047217349ec93ad269a3ac201ac3330e2e0b3432180590e12029c10983c3087a00d412d882b1191029e33382cd0602029c025853b104610f435f8498814f06cc198831d014e1ada18bc79503650a962e181b92e2a0c0400b86e5070d06e601c81b90d161de20dcc301002e0a94344886503720c5c16882e487170f8c3cb43178602005c15283168073051418080930e2e0c0400b871303721164240848710ca0fdc1c5881b02961014b8a87090fc22b6c1d38667011653ac31780391ec61b0c4b888cf2b320ff2202c7130602005c22c971507120b0429d8adb0cce1014b6e964f162d101656d8667080a1ae21fbc4870e2612842de87130602005c22c8487094210b40dc84a709561e3c22783f689570c042a38537003a2aac58b44a78e261ffc1bc86e689430c0400b84590a96127e1bc83fc890f1c4c180801708b21dac1fe44818e2e53c2202c7130602005c22c862507fa0ea42278602837318743118615080a387a07fc0ff037111f618194a12d0e118a21ec367095510de27685790f0d0fa622089d8873b1c641fd421f8ece3972036c21f00d90e1e38d847c85c710f41f4423b83aa5b4444641d590c60754b3a96770f0208ec3db41d5802e0b4c1ce81d480c7018c2eb875d275509de15780fa844b112ca064223a842501c434817d024a1952035c27b00d61dea107ca87026106d67a593311f7229249b3418b8316127c81c418b894212e493c40d183d64d047cb8a8e8177216c1ef94f4814b02e410740958dfe269438183088067025467380330a362d5204ac0950b4e53f404a8ccf19de034466e80bb19ae262467085ad0149034667780950b4e0b0c67094910b5a30ca05dcbcb199e0824090819b0066121c5aa4095999e0254052d493186502562e3803316aa2f2c05280bb0106025205dc5c700ca51c4435946302424a3a04ac09520b1029666081a92ce610ec7648cee812b0b4416582d305763f4480090890fde409a019ccc10066522c04a8c3319ce08940528cef08760e1a052cce7044a025461980bb282a16ac67080d102420292068c7d10066252c16981b4814b08940528222817730cc21b8c9f014b28646674033812a30cc01985a7014a339c430822505c6505405d83c502423ddc21496730876327c2a6878506360bf467780e511f502962e38cce812b333c0528cef046603342ea8095085210bca018cb6814b22e4667818b00ca034204ac095006615f4a4680a4844b00cc2bd8095812a066a052cce7117250542d48aff0c62338204ad3a70066339c11280950ac615bc66e87832a9a0292112c033078a0f747bb8c9f0f0a1544052ccef0af2158c1ee8f77193e1e8c65b842f282a16a40528ce0812b4e9c0198ce70af209dc66e8065078a339c43093a312322bfc286895919ae20fc6198225140a33bc04a8ce084ef129c1e284d5122a22a40328033274e09dc673856f0902222409d85250b4e280466744a7878a135448a88a9006608a42b984a7293d1356019822908e64e8c42a8ce713ea33ba13bc3c5006609dc0cd93a707e6339c65593a30ade531213bc22912820282136c011003609dc13644cb9e9606ba25fc301002e1ea43a3448f891e146c28e8c1e891f2cdc28c8b3488034be4257930687971ee40cd43bb8c7a5a321dcc7bd103a1bcc6cd87c1087629421cdc3012d0a0d4e57f921f15ed0d1e17a82828677199ca1243398cd20c0c176860286331f7c14982911fa50b5e2da96f084af205425f881682730eb452985ea823b014409c40e78736039c1a8811c847b284c14742358aea088e1fe8562843f0c0457f41ef9d8207bca4341d98b763dc20e7c5a70602146461980331982174c677843b0af250520e2c7850eca0fccaa440c5933a0fec2b140c183b2001c0ed81c5039e012c0a994e50182032c1fe83f5018a297c10f821a818b21a416a89a11d3d03060a983fd0f520fd402581d9039e076ca728007038a0304062873f0136270410d8257055a0c0a10fc0c50135085e37d86ea81571114055421187ce142a0fcc47b0421079642f848e83c708d42e541b58eba085a0cec011079500d60218034832f087c11e40298052) (ReplayFast.packedGroup 6 0x50bc5cb80912cea3c1cb42811f0a32027a048c00105fa58d416d80af2b7608dc278860d157a196a034c04900023c5c22186150c46187417e9635029203f4199800707d20b6c05795bb056e08dc3a584f1012e006c9dd88770f32183407490d5232e163c968404980023c5c22186230c3a0bf4b1a804907d20b6c15b801b277621dc30e800105fa188c78b844300920fa416d9635015e08dcadd86150292001c3cc87530efe0fa430a9631030501260008f170886187417e963502920c040be827d00920b6c18996752d0a29d4b2c404980020bf478b84430c4658d415b801b29ce2c5a015c00113cd006600d8a86801b003418086950056003433b83010186032c064879b0b62191c00c82630602003c04085d9032e4e9c0369653010e0f9c3b1402b801a00041809635025a18a413186690b6219e450a811304663b8400c806d2ca62a64007802b04222ab2006c00d004e011e3c2819d1f0e000477080d90c510036000969113cd00061808001001a0194024802700d2024402380c501a202c2062c86b142102c6000806509490126032800d00021ee4024409f8eb232fa024c04900bf0c041df404985fa07b404f96c31e5e019400680010f72158c3cb965f00be02c43e5804916150036086800c80bf3b84274400d80ca000400681ed274e12ec000899d0c32009a006c06505fa027c006805f009203149d396910ac602c456f40c580020c0457f85f701610036b6196c705fa027c0788001001a1cc40b086df061e093c2df932f0a6d003617e809f00ca000402f804901ee00343bb80c50fe206342678390818b267406280b12cbd03de02482fd013e0f2c3bb806501ee158c05885fc81ef019407b800108de5b2c3b2841688df56743378065000223ec18080330a320f6454483f111de26ac1b78b0c81ef00041808c150f2e27ec07b812087970004013439981d201da1c8c0010f725b0c2628308870f030457142c78f260f2a12fc5dd0905042e22089e881cf11049bc40d18d2a03440bb809281a3024c34a80e7058e52343a683bf0216018405882cb05723d542a3812301a2097c55d42c78066024ca4680f7acbe0e1c2b140e78e6a0e4416380e701ee2d1c97b929d234644fc9049271007e04641cc4391895e009c1c880c484470bfc11144098fd61b021f6d36b2a42176a1ddc44105b502fe9c280bf1196182c364425790ce095a1bbc7671f2d0a167dc81ae8487143c28e8b4e82d300740b48496845730f468181ef1a0907ee32083ba80d75474035417b8046004c0bd4163831e080205fc7eb017d050e142901881670ddc2e2402b828601b40598faf0102050c11582fd2c6a003c18080872ca601141f386e91baa340412182731ab21a0c108885f0dda24540fd86d704c6058c23789910d762dc415086cb00563e5c22b8021178d02ce05981438602487c57b80ef001e0c0404393a716364202015cdd51b8a33346eb885f005503be11b83012a761a52022c045282901de007830101fa01dc1c480ef078a1a541d38189274e192411580311ec62bfcb298131010e090c27b8faf122a02044548143095e41e47e7858b0229050e7e4892920c503be03b812d06020e2478b8409046e03bc90f85df11ca0fb41658f05094e0d4457a83891e2e122c55e969102860022253c30107123c5c2ef8af702861c544388a3688130c041c480fd026213dc07888d32bfe198cb598031094e23747708aff0e2a10244949044894f0c04b29800f07ce01b21b5c4e50a32356a03bc4a71416009c180966b2ca604c407888d30dfa19ac1b5800f06021414a8b83eb13ce1e5c03b854f0dd23e5c6ad85191ab1129e50582372a761296b4884ba8943019490f4499878a1ee41f1441795120a2c20b85fc84c3136c26e861304c11076225841c8307267c0c1433f8666412c8468fd320f600843a29002852f20d435396bd0cda0cfa08fc033023e21d414b44878afe57c42c485ab186d120633f8683033511f60cd857d2af1117e4f5904a887f10fc3c2812d2a9110f61fa963507850f1e3d48a1b078e1152216c63d04b5101637080e887ef0fa443484bf26f10efe09083878a32273218cc3190e090df63d4842d09e10d666a5880086730ffc8c684370fd6269c1728d4b06635a64252432f818253420b9c17300650b967cf8d4b200d0a9601782da837306e4152856106ae3f62152c35506b2401a0dcc19318f60d6c7fc417b85621baa096c12d0082191c0bd412d8f4a06e418080170c8e1eac38986891266010417f837d028a1d94096423b889a0b6a10dc47b09dd072e7ff90832d563f3a0dcc3890c8e06220b0c53909e903960b080e881b30814109816715a502fe31e8a32815b00841fe40418f5e191ca1080410b0e21b47c5880e80831ebc34a80bf00820da401087af0c8e1a4c33394210aaa001c1f4880f05fe02b416d8ac509de04c2056c30101b2277405680c70f15036606a8130817f1ebc32386930cce1874a108555000e2aec109880e814f41042578562803300d434a88630c8a006465687b68033006422786950372218c3ff80bf05fa029a05fd331287a1952053c0a70032113c34a875b0371029e34a86450b9232b4aa4406f8c8a04d200cc0190436191420640198032072c03740198c2a006405f80a7065e4d0426380d8814f19140a580a701c9072e17682fd05fe)) (q (ReplayFast.packedGroup 6 0x26482b40558e122c34021803d1ff1013e0218ff900aa0dc402793d51619015602a8b0c80b7010c1678ff880ab010c7fc82cf025a010c7fc82cd20a21b540c983051f8e4174828905f26da249c44a891f12ce11d40218ff91c4a0ae480f87d7127221cc5038ea51e7606b40d58ecb02022424483820111ce045c175805b0481010eb2c90510086039482e80d9207e010482f805520b218fc3f4892304be259480f8527206200bc2a54055acb2414406c903f0082417c07680f700aa40c207bd65920a2039406c903f0082417c1268f81054a064a076d65920a2036481f804120be3e040c9804b03b6352c199834501b640c206cd6590c6e0362072d0512cb20fa481f8199025a07c482f40df85da0c0a06cc12d20bd03464348fb527f20bfc34f40b7888204b44f440b1806a02dc058830101a2174c9ec40d190ca11040738a17084e009a062c3db07be066a05bc5d7016302c422087068163110416885ff025a118a057c18b24e249ac2569032812f04b4236409181962bb2024c00300921104181404985e60bd404882f305ea11040248af68123547402483e9000e19cc99883f1061a02443258395058e054c53a40918882563c51a404987d21b7c3688049036a1422024d71b004d002600183e92d0a0afc2208033060603ec121400380023c5c18082fd00120fa416d80031dc2012430886130cf209f49dd8a15075a006c15b8423107a142402b875680930c0477085b1004d000e00483e90092000404b80af01620244001967b05b60004b1a8f170292001c328808b1a3e0392001c3e905b6000417e96351e2e052400195bb2c620e62001c00707d20b6c05780b10d62022c3d887a9008202441f982a1078a000417e96351e2e052419982b3083a000c000803107d20ccc1d38f63085a232c464896526f600047b183e9074e0104199800f010e352c172851520a1000e18084ef09ea000c26185a7099a02dc1808001018a222428c84bd095e15e45589050818b031418085190f39031600083010a323d741d140b79b06000418080b7018a35445fc8cfb04ca3d8c043882e818b08ac0628e0d03de322a062d6490dda2464488890f11c60ba417381f704ca52146b340b78602358c6d38e011836340c1328210812302bc05883e905b6000417e96351e2e052418080b700821ea43d8809109ea13bc0e784c32b7602d465f8c31083a000c67584cd03de337a05bc0b1161a0fa400096351e2e052400380b71a3e194404540b787d201ec53a40b187d20b6c00082fd2c6a3c5c0a483fb07de56ec05e80b1161a59b407481cf09e102c60008f172c6a0fec1f783e9029259ec27780e8815f0fa416d800105fa58d478b8149015e02c4b3d93a707f60fbcadd81e701d102be11b8301274e0fec05b83ef015d02c600096351e2e05249d394fb07f60fbc53a8b0c812f00241f482db0092000417e9635000e184430d8097016208dc05793a7073902c630d861107d20004b1a8f1702920c0400380b12d1e1934b3d8a41018a03a4040800f073a06dc0d8807b0e422ab45be870b06ce2d248098fe8818b0004520967b0602286436980f11bca280c145843b086d02c61f482db00020bf4b1a8f1702920c04019969f060200cc30d861107d2001c07884a31bca56ec2fe839d17b601ec05840978c3600241f482db00020bf4b1a83010cce198c04b95bb015e08dc3ab83e909dd025e3318667000258d407680410c361844003839d05660c8c20c814d0365002602480012c6a3c5c0a480070012184430d8097025a19a433386630c4e10cc06282bf280a585c418946b1f22000418080fd077103160248097025a0024308861b000e0004b1a86690c4e10cc33380ed072a0b6c159814c81631464535409782ee002430d8611000258d400386272d0a279c034c3010066000428785191586487c1ec4009809200041808007012e00241879675073500260348001000e025c004804905fa58d478b814905b602c4b428bbf060200cc4558007011623b42518d1f14ea4a4c9d3851281630b6c0348001000e025c00480491e2e04b4219841d1a3e0acc04593a7072a0004b1a8f1702920ccc003814d041e05b400080b10122296c1ff40b189ea00047b18d4b013e0f640e7833906c9027e0008563097a410204bc0690092000417e96350602001c770867904fa4eec50a800b0036025c16d82b70c2616c441b409786020c3cb3a82970ead01a6024800105fa001c034830f284a0244b42800d04f90246000830106a501a6024800105fa3c5c00380691a3e022c048827d0eda3252048c0012c6a054405e802a80d30b6c00082fd2c6a3c5c0a495bb00d2184c05782ef056e08dc00d93bb017a0244b4283c11086234c04b406980020bf416d95bb009258d478b81490602001c34784a3012201a47708679142a57d41ea8097860200cc2778cc680d30c0434780012c6a3c5c0a49685078220cc034809701be2c3204bc76b069501a61808033252629d407494bf00d2538a048c001060209f44ce968500664a4c53a80e9297e13c4034c1cf2cd9012600082fd2c6a3c5c0a483010c3a1854221804900d205f413e8091133a1a3cb428033012e0b6c94995bb09e203a204bc0012d0a2c342028a748123187400082fd00d205f413e80491e2e110c30a86232c6a05241808333000e1d4c1c68633060a) (q (ReplayFast.packedGroup 6 0xc3c641b580061d1a0d8c001104506b60008a2a8357000c18741a180060c2a0cec0030611066600081fc832f000c170418d80060ab20c1c00304e105fe001826882fb0004b09417780024f620b6c0011e8905a60008b8e82cb0004793416380022e420b0c0011729023e001808e82b300041814151800208e20a4c001166d050e0008b6a826f00045ad412780022d8208fc001164900b6001802c822f00045a8411380022d32087c001169504260008b288117000c045410180022d3a07ec001165d03de0008b3a81e300045d140ef80022e6a075c00116f5034e0008b8a819f00045b340cd80022d4a065c001164103260008b828187000459140bd80022d72059c0011679027e0008b34813b0004598409b80022c9a048c001167101ee0008b5880ef00045d4406f80022d02030c001163d017e0008ba680a70004595404780022de201ec00116e5009e0008b7e802f00045b1400d80022cca003c00116ed000e00b800181de000c1198001012200040018a3f01d620fc066800d07d20c04029805709de044c35784e68007000c01380bc8007000c0308007001a009c05683fb07fa00f400080cf0192030c15e89dd008e59ec53880e8808f0bf400180cf001a009c1fd80f11e9604c407b8d2b01a5009e00182d101e2000c067813100ee20f40788003019e030c037802700be00341f9804726620084064803d00020c0415e807b01d206940d083ed099205b43e287f720fd01ee0008b1880ef001c013800d0006011c3d487b101860324067832300ee06340fc84910b2e2984087849a80ef000c06780f10261017e006804107d209fcb458a7d04de06340984027801a01bc1f4807b007a0034037802107e6000c01382d100be0af417e80cf01e200040748081034a12242ed872a80df044c0378ee1008d01be006804100060424064810f07260fd40618061000e026c2018785019e03c41f483c305f22234541854a80c30b44001405f800259ec9988026808f000456d403d8602000c07880cf15fd000e000800d0006044c0378f172c6a03c401e82bb02020ff43d48047179230c46758c9d05c602cc0178e970879011e00183010a3200ca01ec03d00c211141658001001a0de4987842901e2000c6c18301006601bc1e280fd15fe011c30785190a1e027c65f8ceb137232d466f805f10be5944537892903dd01861808003006601bc0788aff008e183c56c8519013e32fc5e48ceb19be017c393403d8002003408983e9060200f416d40038002044c180803d15b6000c25e84b31dc21cb2001c11300022b6c333800d07d20c0401e8add0d2a01840378f172c6a027400183f511c202cc0b48b17005a08c40de817f288e2b5c03b4003801a0de4001409d8002003456d811306021a543d487b101e2027408b811f0196003a04ec127001a00040898301007a010456d8ee10139049e0008fe5095e3f9a04ec00113ae00341f483a71ec603f409384af20de02747e44127a10a3e04396411f801a00040898301078a2b6c24286950f521ec40788117023e032c2c89652823f0c04078800d0226000434a87b10f522b6c08b80cb2ca6010403783e90ede02042ad80770876372a065c00d00023cb403783e909de076427e855f0576032c21e411780022b6c180800d0d2a58d41f481f3026224b42c241138002074a07bc001182a23c2037c00101ee0034089844f07ea1e1417e963500de009c7a583c30cb22112037c00100de0bf407b8a9f0f0a58d4180852901ca2c5c24e83c2822703dc431806f05fa00341f480cb07ea044c32c8a69111a0e3c3e78015064a0b6c34d8ac68227000407b800d01960fd43c2963507d20c041e1875d111a039456340cb81960032037c0011e2e00341f4822500de03de00683fd015a03da078d4fb01e2522a077c00101de074a078c11301e210a400683e90002487c50a80eb0b8e16cc26e807682270b44078c5c7001a0c0407893a70226008400180b90b6602046c98ddd0b4a373a078c00d024e143c0778d8b022e1284078868715ae047c0744127801a143c04080ef022e10ec56b80e91b82008400180c301e2047e15e85e508424dac18d8ad507f5045e000965882270ff400640cb8042000a04fc00d07d21334b18406f8cb21072034c3751829017e2438ce50b12337a023c519186100ae8c7829525610036000800d019e58d40158301013e017c03482670c52011c01385290cd20c3c0374069822601a2037c00d2c62130c000802b013e017c0679635060204b43488117006601a4b4f85190c52032c2668cbf1862337c03781ef19d5045e000802b013e017c089804715b5044e1ec85190bd90036180802b2ca6003c006809f07a20daa04fc563095e027a086d18506b64a82080c2b90576000a065c00101963eba07bc44f000503b637094f081cb16c4096806e81b316cc474402b85fa00ac9d383010d2a056202ec05d0ac900ae01593a7133a51ac4198f8701b100ae077802a81b300041de83c102d604bc0b2409988b6058a04bd685025a025c8278143200d025eb4d83308127025c303405b824e0cba02ac0010125013e00b81370e7a0d82021c04300b64172021cb0d00aa010c7fc812d20be18e415c901f270225bc492804f27ca064c9b69050809f010c7fc8021207e2c34096804f00aa417c31c82b9203e4e044b689652062) (ReplayFast.packedGroup 6 0x255c1fe83fb03a601040168605063606cc02582bd039e023a016c1d312ae01041fe83fb00ce02c403c81b30362012c06082bd0406082c10680a90252069c10b802d046251040a7807480f35c5402083b1063a0d9c1a688e91a5601e20d8c04107fa0fec22b81b301820544122849b11c9019e4ab81d3008202c44368d1526a2080c102820703ee5c541fd83fd07de036422b81b303624d34a4b806681b30ec406c834c83ef255c0e9886d288606f4a4b81e981d2052a0dac7130f5201041fa83c315e212c20c1c9c713910576108934c81a321a417f80d101bb501c3c2812d0f6d02be4e6851b03e10276161809c808b011479a8dd6807b3a9430088de806b0cdc0574025801e00f4012851d1b25009601e80351b2a04d40fb886b004a36342888d8b0fda1be4345868903020a14aa2808101ba1dc43be830704de11ec0da8d4f032e23a4009802310ba287c0f440dd807a00d46ca81351b2e00946c685111b1615cc0af8cbb044e07dc06e88ad0556044409781c5157903760fb80250fda060426186890d161be44358d8d128625342ac8557290e12142908d8f0de219c40c1826e806b00f40128d8d0a22362c65d81f70d0a3264af58d93109e1fb401a8d96804b0a9401e80dd03ee057401285111b1500960b7858510da1be43f6865506fe05fc359802482bb110402a800f007a32ec04281f71b2a5a442be85111b161fb401a820f1b2e1c3c0fb803d01ba1e3c0b785111b161fb44a38767035d03760078cbb157a00f46a7815d03ee0b0c1138d8f01ba33e401e87491b16145c17f8d9281bb117406e94810102064431d864f11ce23f41d541f7807a146c6c8412f825e07dc43694711a3107564708242826b04d40ea822b29fa075409a85c9045504d601c844f03aa007c01c875d10c611fc09a8b010ba60394168885902b20df40bd8248826b04d400f8b00826b007c01c875d026a1b340ac41d58072113c01a875d10c60ad43dc4173810a05ca031c44f00731d7403183cd007205620a5c1f30085018e03183e909821d74206888d0f9e1f34120822a80c71d740ea888d0f9a1f3c1208ac72da20fd4125806302a2206c3e98a690296218c12b8af1071d095e07281590786115c105849b2a3a09c2125c75d104207561f4844103a9055612e815484731be41fb421588823a7a107c041014d07e62208e5483cf03040fc41ab88821c7209bc333003d046e21d811a811f002c538407f87d60cd2004c4311c3d000600f813705b20afc16782d50da21b7c02a820f02aa00040d5852f29ce023ca33400185a6015416782d5003e000400482d902aa04dc15f84410ce65c64047816280030b6400f82cf00aa055436f86d105a60b5415f8137088204b40f3807f0cce08e4000816280ff06ac30194e7011e01fa09bc441026e05620aac155152904de22081632a3a3ee409b404985a60b54167804883cf0fa416782d3071a007a047c20b28f2023a09bc2bf01f5011e28e8519008d04be09b851d1a39007e00f82cf025e11040f383e905a6497411941eb82f22b6a097c12f03ce11041f481eb2a921e04b3a41eb8b8204be097805503d5074627c81d083d70b3c0f383e90f72007c22082bf05a649745a387b91cba11949bb8d0d08bd079e02a812d03a504be2208158803f0b3c22081e703d604bc19683292c02187412b801f042a1ca42e782810b8a31aa10ac2eb003f079c097960107d20cb430a844104ae16c43dc824b04ae079c097832d0e6e185430e832903d6110400f856505060d1c105821505da1094403886e84af079c097832d0c3a580422083e904ae59d43dc425784ae079c097832d0c3a0fa402a9425063e34342b1425783ce04bc19687370e76185430e9601065207ac1f49549284a343412b82bf05a6173c212820b0aca09e42dc8c6a85d7079c097832d2c021cec1f487372a92343412b81eb0ae1095e22083e90e520b4c12b424b9a1a1e5a097c05503a604bc02a801d03ce07ac1f4824b081e0cec2c2957a84970f240f3c1e704960ba602a81d284f35a1424c847d0ac5092e1f4843f0b81079e17482d908820fa436f81e70b6219947cb820b040a084c24d85c1134a14240b141e785b21b8436f86d105d2015422083e90f72079c4378279049650bc17a8a391cb9079e1f482d300aa11047cb96850bfa0c540f342e985b211041f4864b025a1ccc37082bf0a564fe43f88655035609e47cb867508ca056213cc27902b10b8e2ea854485c31fe40b140498092002216cc441045501ae998806a854f516415342c792b60c8a15bc74301d5013e17a81588003000402740df8002037a159c001070d0ab6000874e82e700040b9400380060f1a04ac00301290a96000831083ab00040ea42978002123a08ec00302390a36000878a8517000c2f340678002019a13fc0030a0509c6000866084df000c351426980062932133c00108e1097e0018a42849f000414641df8002077a026c0010099091600085e28487000c4e041e9800607a2120c00305b108e6001839e845f0004117423780022a5a119c001150908c600083728457000473c422580062a42108c0030829083e00186a88403000412241fd80021fd20a6c003029907e6000875483ef00043da41f38002111a0f8c00108d107b60008ac083cf000458141db800611620e7c00313b906f60018a1a836f)))) (q (q (ReplayFast.packedGroup 6 0x1940088005005257d45d04029800a004c00881830052115c60a806500420ccc001802d08821c2401884f509de175426884ff02a2014424f8381149607fc02c91a1081246ca02cc4410e12352c05f92ec80a3115c001802d00a2090c3c480b70ad100a600980650042000c01683b507ae3ee403984d10052053402882468027016417f801300220014208838a80b300441fe4013802201541fe80588023004400981f8808b1fac00dc28f051208f2009c6f50dee00440ce821480231c4c00880450036016c00d83230082258c009401b8712006c02c405b825a00440228003097e0c8c0ed801329521152009c003005a110402b84ef002602d434d8066808b21a41bf817f005a0e24001844100b6011402c405b90d20dfc0bf8003005a110400d80458f52086a00dc86905fe0372008c8690006039c344868b0df2006c191819703b606f43d4802d0712110427784cf09a205fc474837f002214240d7821301f20f0c1fa8021029a0472008c6f910d2000c0738441005a13bc267817f06fe006c0ed81bd0d121a2c191819711d20ea427a87a9071210d449d80fb008a004435e815507e90046002957b002201c434d8067039a05440f04045a6ce287a00dc8690006039c096868b04420a2c2678180800b525c001c00500361414022801b000a000c4e78a5a8037003c00187ed0036011400280030ae61d9470e8db70a22032200dc00515be011402a81f300d2000c3f6801b00420ccc288805a808b006c1fe886900060fd43d987610ea204940fc4037832a052a002c005006e07d2002c1f30006006c002807507f90016002801b00ca0ccc0108044806f07cc00d803700420ccc0328005008901d643480e7026100de0f9801b078a00940d4803700ea06b448a88a910d2003c001827302be06ac57d86f70dea06846924075885200e456b40698006006c1e28005005a1104089833f0d0a034a02dc003000a00b42208dbf0d0a42347e9907b022a400a01bc01b00ca02b41fe8333006d011601684410e12420c7e790791ffe1a742f04037800a00b422081f321063f3c83c81151ffd000e001971500aa00dc38d8713003600142fc935107fa0fec103934d03d6271c7b4831b01b1000e02a80370e26006c0168791097e551407481f300860b2c001836306660de4987801b00820d647b14037806e006c0028045051a04c41eb934d0146084c07a814d036a0ff201bc4410e36006c01b802127aa004417f87bb000a0a3409884fb269a084c0da4045800a0604098403780aa1c4c00d8005005a0144146813102f24d340ae820d04fe14c41fd872307f9006e002814507ae015456d4005806e001417f84cb0036051201bc01b011d008e087808700a5006e174800500460bfc265886d0082015437c81f3006e08e41919545075203a435982410036010c39c8962806f003c0128229000a07cc17f84cb008219dc1e280550df200b405683fb2e2a0ff41cb8333008a10a4151849f06c611ac9878069122a1dc40db88d5006e18bc14f825b118a0b946a593d31fca1b6c4e94023800a1c6c17f84cb004601141fe801b04720ea2022c005005a110401082db075239b411c846707f5008e00282ff0996009438d8041005a110415d82cb003608ec1bc844f0e3e011200dc0050df20ff41fa805b0d121ea4345936904de004c00d80232af60892022c00505fe132c38d822f00821be41b1804508f60c1c034817f0e721502034c3fb13b6251c50f9700808b10a417f8677078a1dc43d483fb00d2011201bc19b004a2abc79a4005826221b40548005005a4d2c03a844105b600dc1f98079021606ac3e48f8b128d01e60548005006e0fcc0989715020e136a01bc13101520014016934b00ea110416d837b07f600dc4a7868901a100de220934b00ea00b417f807905b602a41fd800506f6124c01b821501a302a4389868b058d02a6098886d0152042c33d85f88153051417f80d129425c546834005800a015405480d700b102a6002805501521f2402c40d788824d2c03a802d025a1c4c17f82db026221b40a38a8d294216dc00e8455027a0702054c1ab10da04c2002c3fd07ea21a43c2847b09be004c011800502ae5514098400587fa21a41fa878508f6137c0118479005a4d2c03a844105b6001405486550b1a4e34209823f04a21152054c3fd10d20fd43c2847b0dee067438980a881630d04021400585fe0014058847b10d20ff2058c2ff09be006ca5087c903f20ff203ac07500420984058801309be1f64aed83fd07ea21a419184610f6502c603a8021070a4f54054c3fd07ea21a43d9407580ea023e02a821f00b101e613e896b04f501d61c482ff054e192417f80590cd220941114067877600b602a81030059016e1fe83f50d1612fc1938124805b0b444ab81d3005a06f44ab81d3005a1ea4344868b10d2019c0588713069a065c03a83f500b61ac42c0936900f2012c03ec0c101b6075203cc95703a6010416680b101725b7c0bc816902620ab412782670b4a1f5410e8a0300fa0b8a02dc19700820b3447489950786082c10282130936016c284813304cd01d60e9802d12ae019c3898869059a02c4199807902fe1144060807503d101e60e98957008200b41f980670f52188c2c08079026207a40c080c1062d01e60338333059a02c403ac0d7048a010c25e8a4a805b) (q (ReplayFast.packedGroup 6 0xc0168013010203749a384c32de207bc2d98cca80170c6c005820b083d009601283b700a2097a006cf6900da2864006813507f90036030844b0852003400b802307ba3da40b680332c92246403a805d00ee03346188cb5027e02640ba856280ef003400b802307ba158c2bd847f0335018601c8f6900c101d622980390ca50036006851d006501ce41b801680e343f488782871fd501ae5e0871080bf00b404d820d2a21016e08284a880a305ec0164049801a2f9428f8072808b035c15c810305f500fe21d8baa80330064b3d40359546071a010c2bd04d2106c2b5826c800f00d430440038192015403d800700de066c024802d0006008400681f10179008603a80068007008c037819b0006032401083fb0a3a01bc0068ee3022e04040b793472a3a07cc7d884cf091a539c0454007800e066c03d833300aa01847b4802d0046047401f822907ce029c239802107f62454488891311aa24044b980450902044c02f8511015e01440218acb05a2127c22286cd00b64c3c05a82630f8e0fe4a69829912fa08643f94051887610bc02d80ab0169011602a80070336008c030803f07ce029c1fd807b04523da408e80c90ec6098c0358051008901ae1f3822908e62454454811101de1474035405187d2423422b82a306d2010c3f5908e807f003428e80ac800f01ec199805500c203240388007211e00fc05383e900424234801802d00460fec16e807700a21fac58682d105765aa2028c00d1ed2014203bc39710b6029c2be807f0452262c05088c5122a23449e988a913221b6c0c287a12072056c3b983ad04ea4052028c51d00a100fe06c851d03e1001e030803f000e003428e80d8800f0fac003403f80e201ec19980550192029c1f4802107020da484690031fd640e431e803f0232096c46688a302e223da022c0450a3a01da03dc07b00aa0f8c1fe80a680f7005c0308f69000601bc240819b004602142be808307ca01ea042c51d001901d628e800280df0214043800c8007000c019406180aa018403880c9025215f48408087010600cc28c80cc80cf10047f6835b2009011e2cd87e6804f000453b402582ce05ac1348aa08047001c0238120800f001c04680850045001e04880c900aa03e484080671ed20094a49802d00ea421c04e94770a3a009c00385ad00dd0276067857d1005026e2c1802c80eb171c01240678122019c0548055011a021403a80c901f205c2048c2090049023e2268016811b00cc28e810e80f312a401640718f2204f2034c38d24ba005a031c153002d018607880690a36017a02cc1b3002d014e1958395002d00c60318016801b003c00680710412027a006c0bf00a6217c03c803100c2016400681910122023400b817d0176550405c811b01da03da046c08d143203da046c09100a600c402c800d00c2046c760407980b2003401880610b5616b404f8f6901ed01c62f7812880b301640388031011e026c2d984550fba51cc00781a309a6262400f807880e300c4030808f01ee0234061805300e23b040848911001e4dac47189890542536407e409b81360166000805901d5026e04780f70062018404680531d82244447180710212069423382a1013501c604780f70062018404680531d8202fc06186ed00e2024416b800e8137026c05f80c30dda032c13282e6811f3da404f8519017d023605f850f001e51dc07e407985a22a1a038c911017e21440468775013901660ec800e806352040944017825e005c038803100b101c607a8f6900e202cc05b843b10aa4e64051403181ea02cc05b8f6900e2023c051822d122a24fc05280310b6a5bc45b494711d8e0b0c418820300f2535c2d040a5922625cc48c890f116a10ec42a85ad0322541ca4381bf0d760292047c017011d028e00b80a2817b15f42b140b3a90203d202ec055014d005e28e801716d203d410480bc802f147400b81270f22047c0be8234802f147405e851d01ea3da40a187910586171c097817d2926005c2fc85fb016620cc102805c828f03ec016413d8d0a04f201ac0351ccd03fe07f8ea4828b166489f4101806614742878100824b17542a1411382261a1409240ff85ba00b204cc8b5031e03fc04c40f18a3a1464078413d890200ca001c00302e5013e001804e8267000c17040e58006039206fc00301bd00ce00180328253000c14b412580060722090c003056d047600181e4822b000c0c44113800626ea085c00303bd041e00196b28207000c2ca40f980062ada07ac003046503ae001884a81cf000c2d840e1800607f206ec00315ed036e001852881b3000c09040d780065ad2069c00310e903460018162819f000c0b040c980061a5205fc003029102de0018c48816b000c6c240af800637ba056c003184902a600180ea8147000c067408f80062f7203cc0031a6901d60018db080e7000c5f3405f8006017a038c0031a8901ae0018dfe80d3000c705406780062fea02dc003191d01660018d2880a3000c613404580063842018c0031a7100b600181588053000c115401380060802008c1510725001619e80e08007001400982ff00060512002c02900260044002879702de1e3c2b3801306ed00a60088005015d0066022968e8027004c00883fa8007000c016844104fa09ec035861b0031004e009802100520d8c18d8003005a11040eb84ee8053) (ReplayFast.packedGroup 6 0x20f42138ada804b005c02a824d0ca2045200fc3f300020154998801f018206cc0208e5c803f01540bb97131cb9006600e8005002e0034000824d05b6037c001802d055e007c00c804102a606ca00cc019002d007e00380e900aa0934021807b096e312a00ec005002e0de402a824d05a24c3c1bd864304b623144b3802d05ba0aec006801d1a96015403682870079007600f8003000a005c1f98379003a00b200fc02d05ba001400b837900aa0934168930f05760dec00681fb04b623144b3803b00060fcc9988e5c800b0034003800100aa0934199801f004a079c01a8041000a02c41438079059100d60038025161a0014126833303ce0b6c011802d07fa10ac21c82af0eba35ea00fc333000200b400f82e9093e0fd43d487b1009e077401a94530766011a027c2e9003e003424f87a906660fd433b802308520f140038001009e014c131804d00a1014e1e182052a75013e3d887a9066600b40a880470d8e0bcc02780e50741011e0038046803f0ba4020801e808f1b34098401f8002093410e82d1005a0b7415d801e80130aec0044025800233dc0128041052a2a9201dc055049a00ea01ec05504d6482c75290ae80770b7cb478ea50c99007e0008061049a094c07183a50ac20d1401e9098800f000402a824d000e0b4415e80c701aa007c0348741025a00ec0068a3b008e025c001802d0666398446289670002015416e81bb2662062c45f82a9116d00ee0298016803f001c15e82d1003e0ccc02a808100860ba40208d4b00020154819906d2042266c837401f800e0b4400b800100aa093404140078002093401d8007003e017e0338068803f001c199803b00aa093415d802d05ba0034004812d19fe190c12d88c512ce352c035400980aa093418c801f0012029a029c05f00ea12dc0294007802e00ec0008055049a000c00681d10e8204b404b80070d6a4cc202bc05505260a54053403b849a01fc16d80030072021406f802d055e0bc4158801901b60c8c416801ba8ee015a00cc0550102010c00683330f220934326968f0076511446688c926f600641c0868d00e1006602a824d2d1e006c00c84eb27210216126807f0002015400b808385d201042a980b1096e242a040c06f001901fe15d82e9049a0104321805519fe00b416e807f06660de412d800d00de23144668967124a0e0c036407f80820934016800100aa005c0e1807f08ca1cbca05407f8002015412686a080ef0824a8e80d080eb01d419e88b080eb000492f834924ad017e02a80430692029a02dd2331d4a4a7a029c0010ac60d2419b9260804b000402a804306aa0cf47ef400580020d5c0024021846e017a00fc05505260a4481493e12119002602a824d06320a5495793e1246d000600680010042009403a8021001200b4000801f049a12a4096805302561cfca68402580120004010801f002e04b4126802500b604ac017832f05b5016e02a824d0e4a064c1ad8c7a804b0154126836506ae025a000c02101920004012802106ce00b402d801d85ea19a4b898477003a13ca02dc02101b600040048025025a09341f48367005a263c19082af04ee0b6c099802baa8a2aa4a9d8089040a05dcb7b89a30929009601580018002003401080770191000618d800d005a01540118009004204b41268395019200e44d28785087e09b4000802500de017a012c12b00b600943654077801200e40118055049a01bc02180a70d5a10ec0c38baa80bf010c52e80a68043017c010800d002e0fa4016800900aa09341fa83ad2cf60d5450780710256385c19787da80e30154126807080bf01dc0108369001200b41fd8ac726b60d9c1b48af10a8e048cac886352d76017c29b820b278a5bda03bc02100570fcc0014021805a0024126807f00ee04ac00f802b1c2e0abc16d802129a100ae00b802300aa09343dc80c5014e003451d8357005501fe03387b9000501c60388295141101ee02a89e480ef005c1a7859d06aa2c32033c76500050026033836d00120fd400483af005a019c03b800900ce127c004802d00ce04ac32e807b0f62195417b83ad06da1b341d780db10920544355810a80f7019c1b6801700120f1409d8429060a008c0d6891511f20d7c3a0802d075a1b3424f87b310d6034203bc18d038d0026033836d00f64c9c377800900ed01ee03d802d00ce0db415d80db0192131c6bf843f012a11241e982f302a2188203dc06700f614f49b38055005a0aec2328e5c80f7019c1b68077802e0154506835113cd019e03b806706de0ff403b806706de0fd403b806705760b441d681470f4e1eb401680410cae0dbc486850708264d0422a81e3024a04c203bc067025a0dbc00b8023001a011c02a83db0966029a033c2d100cd01d612c80e680cf01d403b8363002e0fa401682bb001a0b740378055049a019c54d8ebb123e259c7528fdd06b640b203bc075001a0d8c00b8077052a0a1c0168145027248341ad910880ef01547f2835b20dd01d602a824d00ea102c12a859d0966043203ac24d05a6190c00682bb177200b446282dd12ce352c02a806f00db3f248368ea5204101ae035829121924a7c15d80ff246501ae02a8fc920da03fc15d9020808f0154126804680c30d6c1a14051853a5a4c0d6403383da034c28b806a802701bc02e400d8026000caa28013000608240068cd30046))) (q (ReplayFast.packedGroup 5 0x14037805d07ce04a404980570001001650580c9000a0b0434d80d7020e011400a866704265bdc2794005941603243d480052b62005c00c800f0182012c03682c50021003e00c83e9141603240078039000a019406d82db007a002401b8323004e20b200cc017000a282c06480190412018200cc01707d2282c064800f00720014ad887a901b601e416d802f007a00241e18323040a185c41640179416003c00295b1001a0194096821d075a02040dc400f94160014ad8800d0192008c33b83c50852005c09d801b033211ac48a88d511f2007400c800f03e6098c182805f08ae2724038401b8f623c2409d84290f5219dc1e281ad122a235447c8019001e098c1828052802f10a4505800d01921ec4011812d0cee0f1400b819908d6245446a80810039005e214801711ae245ca2181ac802f003400e808903e500161f48a0b01b603240188017000a00b401580c105b600f40128009064620b400d8028805700b450580c9006a00ac016801707d2282c0648031001a019406d82db007a0024191882d004e0024074804d008500b60028063000a00b415e8a0b019200d406d932b002e00c4032803b006654ec101804080771aac1594033804603840198081008500b600b83e91416032401887b101b60b6c01e800906463b64416402b857a01aa002c02b141604b400b80c9006a0014004806a8057282c06487b128860fa4505812d002e0164064803501b600b4002800900a201a401582da805b0fa4505812d01921ea403c86691dda1a640a08a6502ed005e505800d004604b433b83c50852023c01d81ad122a235400e801904c6017c0f9808901a100461998010800b001400b401b803600b2038c07700590116022802c8017002c00b406d866601f201bc333006d01ae099802c80d309dc0164067838a005a030c33303cd017e366802c80b7061c00b405788ca00b2028c19f002d013e5758016808f03cc016400180023c12020c9a9005900f6178802c80770de400b403587e6005a012c2b10059007e12e8016803b000414f401980020a6a007c00106b90026157802c800f008c1ed800c800b263c0d94001800204dc0024001802e00141f48001049a0b4c02f4005801200140008055049a001c09681d0800f00340028055000e002402b800f07c2117a004c00d001209340028001025a01a4168802d05ba0aec02a8cff0c86096c46289670032020425781ca8033001402a806d0522016c8644009802e019c1268005000201a4168802d05ba00240064005803a001400b80070002006415e8003005a007c01280410f6206cc0608017000206cc02580fb000e01540bb81650dd6) (q (ReplayFast.packedGroup 2 0x8c000801f05960154037804300720ae4002802100a201cc02380448013003401183e702510006000800d000a001c0094001800600040118031001a0154002806f00ba010c00480672a8a00fc3564009801a008c002806f00ba0f9c1e7800100aa010c02d8031080e0124004800a80030aec011800d00aa) (ReplayFast.packedGroup 0 0x2a80050a7e001c00082cb059a0024027800d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36371 : (runProg 6 (evenMask 217) (s36371,get4 s36371 0) p36371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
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
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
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
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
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
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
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
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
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
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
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
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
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
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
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
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h76 h84 h86 h88 h96 h98 h104 h106 h108
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u100 := (R u36 Z1818 36)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36371 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3214,Z6760,(R u1 Z4 1)⟩,⟨(R u15 Z741 15),(R Z4090 u76 76),Z7352,(R u15 Z741 15)⟩,⟨Z1452,(R (R Z5021 u38 38) u76 76),Z1452,Z1452⟩,⟨(R (R Z2505 u104 104) u108 108),Z5863,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩⟩,⟨⟨Z158,Z3326,(R Z6875 u108 108),Z158⟩,⟨(R Z967 u84 84),Z4418,Z7630,(R Z967 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5171,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2665,(R Z6151 u108 108),Z2665,Z2665⟩⟩,⟨⟨(R u40 Z357 40),Z3589,Z7052,(R u40 Z357 40)⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4688,(R Z7790 u108 108),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2019,(R Z5477 u38 38),Z2019,Z2019⟩,⟨(R u127 Z2849 127),(R Z6432 u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z588,Z3842,Z7226,Z588⟩,⟨Z1330,(R Z4868 u38 38),Z1330,Z1330⟩,⟨Z2300,Z5698,Z2300,Z2300⟩,⟨(R u127 Z3049 127),Z6608,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u63 Z3234 63),(R Z6783 u98 98),(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R Z4148 u96 96),Z7393,(R u15 Z760 15)⟩,⟨Z1495,(R Z5052 u76 76),Z1495,Z1495⟩,⟨(R u113 Z2533 113),Z5960,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3417,Z6905,(R u1 Z206 1)⟩,⟨Z1023,(R Z4478 u38 38),(R Z7651 u98 98),Z1023⟩,⟨(R u36 Z1822 36),(R Z5235 u84 84),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u49 Z2713 49),Z6200,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3635,(R Z7102 u108 108),(R u1 Z423 1)⟩,⟨Z1267,(R (R Z4734 u76 76) u84 84),Z1267,Z1267⟩,⟨Z2083,(R Z5541 u96 96),Z2083,Z2083⟩,⟨(R u49 Z2917 49),Z6482,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u79 Z658 79),Z3874,(R (R Z7252 u98 98) u108 108),(R u79 Z658 79)⟩,⟨Z1356,Z4898,Z1356,Z1356⟩,⟨Z2344,(R Z5739 u96 96),Z2344,Z2344⟩,⟨Z3096,(R Z6678 u108 108),Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u127 Z3256 127),(R Z6819 u98 98),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4211 u84 84) u96 96),Z7443,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1522 u22 22),Z5103,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u49 Z2550 49),Z6018,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨Z275,Z3465,Z6943,Z275⟩,⟨(R u86 Z1107 86),(R Z4538 u96 96),(R Z7707 u108 108),(R u86 Z1107 86)⟩,⟨(R u36 Z1838 36),(R (R Z5265 u84 84) u96 96),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6252,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z476,Z3722,(R Z7135 u98 98),Z476⟩,⟨Z1295,(R Z4757 u96 96),Z1295,Z1295⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),Z5583,(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨Z2965,(R Z6538 u98 98),Z2965,Z2965⟩⟩,⟨⟨Z696,Z3927,Z7294,Z696⟩,⟨Z1392,(R (R (R Z4926 u76 76) u84 84) u96 96),Z1392,Z1392⟩,⟨Z2382,(R Z5795 u38 38),Z2382,Z2382⟩,⟨(R u63 Z3125 63),Z6715,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩⟩,⟨⟨⟨Z113,(R u63 Z3274 63),(R Z6839 u98 98),Z113⟩,⟨(R Z914 u84 84),(R Z4334 u38 38),(R Z7583 u108 108),(R Z914 u84 84)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5137,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2619,Z6102,Z2619,Z2619⟩⟩,⟨⟨(R u15 Z314 15),Z3525,(R Z6998 u98 98),(R u15 Z314 15)⟩,⟨Z1142,(R Z4610 u38 38),(R (R Z7743 u98 98) u108 108),Z1142⟩,⟨Z1922,(R Z5304 u84 84),Z1922,Z1922⟩,⟨(R u86 Z2799 86),(R Z6311 u98 98),(R u86 Z2799 86),(R u86 Z2799 86)⟩⟩,⟨⟨(R u15 Z524 15),Z3773,(R Z7183 u108 108),(R u15 Z524 15)⟩,⟨Z1314,Z4820,Z1314,Z1314⟩,⟨(R Z2236 u108 108),Z5629,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u106 Z3005 106),(R Z6563 u98 98),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z718,Z4026,Z7330,Z718⟩,⟨Z1408,(R (R Z4980 u76 76) u96 96),Z1408,Z1408⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5824,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3177,Z6736,Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3219,Z6764,(R u1 Z9 1)⟩,⟨(R u79 Z745 79),(R Z4108 u76 76),(R Z7359 u98 98),(R u79 Z745 79)⟩,⟨Z1468,(R (R Z5026 u38 38) u76 76),Z1468,Z1468⟩,⟨(R u49 Z2515 49),Z5867,(R u49 Z2515 49),(R u49 Z2515 49)⟩⟩,⟨⟨Z162,Z3352,Z6879,Z162⟩,⟨Z974,(R Z4434 u38 38),Z7635,Z974⟩,⟨Z1783,Z5184,Z1783,Z1783⟩,⟨Z2678,Z6168,Z2678,Z2678⟩⟩,⟨⟨(R u88 Z382 88),Z3595,(R Z7058 u98 98),(R u88 Z382 88)⟩,⟨Z1241,Z4696,Z7849,Z1241⟩,⟨(R Z2028 u104 104),(R Z5510 u96 96),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2859,Z6448,Z2859,Z2859⟩⟩,⟨⟨Z618,Z3849,Z7234,Z618⟩,⟨Z1334,(R Z4873 u38 38),Z1334,Z1334⟩,⟨Z2319,Z5707,Z2319,Z2319⟩,⟨(R u127 Z3057 127),Z6616,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u63 Z3241 63),Z6790,(R u65 Z31 65)⟩,⟨(R u15 Z764 15),Z4166,Z7397,(R u15 Z764 15)⟩,⟨Z1500,(R Z5061 u84 84),Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z5987,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3434,Z6919,(R u65 Z225 65)⟩,⟨(R Z1045 u22 22),Z4498,(R Z7680 u108 108),(R Z1045 u22 22)⟩,⟨(R u36 Z1826 36),(R Z5243 u84 84),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R u113 Z2731 113),Z6212,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3661,Z7107,(R u65 Z437 65)⟩,⟨Z1282,(R Z4739 u76 76),Z1282,Z1282⟩,⟨(R Z2107 u42 42),(R Z5556 u38 38),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u49 Z2930 49),Z6492,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z671,Z3880,(R Z7260 u108 108),Z671⟩,⟨Z1364,Z4903,Z1364,Z1364⟩,⟨Z2351,(R Z5745 u96 96),Z2351,Z2351⟩,⟨Z3106,(R Z6683 u108 108),Z3106,Z3106⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u127 Z3260 127),Z6825,(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4234 u84 84),(R Z7451 u98 98),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u86 Z1534 86),Z5112,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2571 113),Z6034,(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3491,(R Z6972 u98 98),(R u86 Z285 86)⟩,⟨(R u86 Z1112 86),(R Z4546 u96 96),(R Z7724 u108 108),(R u86 Z1112 86)⟩,⟨(R Z1894 u38 38),(R (R Z5279 u38 38) u84 84),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,Z6260,Z2781,Z2781⟩⟩,⟨⟨Z491,Z3738,(R Z7165 u108 108),Z491⟩,⟨Z1299,(R Z4772 u84 84),Z1299,Z1299⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5587 u96 96),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨Z2987,(R Z6547 u98 98),Z2987,Z2987⟩⟩,⟨⟨Z704,(R Z3974 u76 76),Z7299,Z704⟩,⟨Z1396,(R (R Z4933 u76 76) u84 84),Z1396,Z1396⟩,⟨(R u106 Z2386 106),(R Z5805 u38 38),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3137 63),(R Z6721 u98 98),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u127 Z3295 127),(R Z6844 u98 98),(R u65 Z118 65)⟩,⟨Z924,Z4350,Z7587,Z924⟩,⟨Z1619,(R Z5146 u96 96),Z1619,Z1619⟩,⟨(R u113 Z2624 113),Z6118,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3542,(R Z7030 u108 108),(R u15 Z320 15)⟩,⟨(R Z1153 u24 24),(R Z4618 u38 38),(R (R Z7759 u98 98) u108 108),(R Z1153 u24 24)⟩,⟨Z1960,(R Z5308 u84 84),Z1960,Z1960⟩,⟨(R u63 Z2811 63),(R Z6330 u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3810,Z7187,(R u79 Z551 79)⟩,⟨Z1318,Z4824,Z1318,Z1318⟩,⟨Z2241,(R (R Z5654 u38 38) u96 96),Z2241,Z2241⟩,⟨Z3009,(R Z6568 u98 98),Z3009,Z3009⟩⟩,⟨⟨Z722,Z4046,(R Z7338 u108 108),Z722⟩,⟨Z1412,(R Z4989 u76 76),Z1412,Z1412⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5828,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3194,Z6744,Z3194,Z3194⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3223,(R Z6774 u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z750 79),(R Z4118 u76 76),Z7373,(R u79 Z750 79)⟩,⟨Z1479,(R Z5032 u76 76),Z1479,Z1479⟩,⟨(R u113 Z2525 113),Z5872,(R u113 Z2525 113),(R u113 Z2525 113)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3376,Z6883,(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z984,Z4454,Z7640,Z984⟩,⟨(R Z1812 u100 100),Z5191,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6184,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R u88 Z396 88),Z3614,Z7066,(R u88 Z396 88)⟩,⟨Z1256,Z4714,Z1256,Z1256⟩,⟨(R u40 (R u36 Z2037 36) 40),(R Z5521 u96 96),(R u40 (R u36 Z2037 36) 40),(R u40 (R u36 Z2037 36) 40)⟩,⟨(R u88 Z2889 88),Z6458,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z622 15),Z3860,(R Z7238 u98 98),(R u15 Z622 15)⟩,⟨Z1338,Z4879,Z1338,Z1338⟩,⟨Z2328,(R (R Z5721 u38 38) u96 96),Z2328,Z2328⟩,⟨Z3071,(R Z6655 u108 108),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u127 Z3248 127),Z6807,(R u1 Z36 1)⟩,⟨(R u15 Z768 15),Z4178,Z7423,(R u15 Z768 15)⟩,⟨Z1506,(R Z5069 u84 84),Z1506,Z1506⟩,⟨(R u49 Z2542 49),Z5994,(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3452,Z6924,(R u65 Z237 65)⟩,⟨(R u86 Z1052 86),(R (R Z4518 u38 38) u96 96),Z7686,(R u86 Z1052 86)⟩,⟨(R u40 (R u36 Z1830 36) 40),(R (R Z5247 u84 84) u96 96),(R u40 (R u36 Z1830 36) 40),(R u40 (R u36 Z1830 36) 40)⟩,⟨(R u113 Z2739 113),Z6218,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3670,(R Z7118 u98 98),(R u65 Z447 65)⟩,⟨Z1287,(R Z4745 u76 76),Z1287,Z1287⟩,⟨(R u106 Z2113 106),Z5563,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2946 113),Z6500,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z688,Z3885,(R Z7284 u108 108),Z688⟩,⟨Z1371,(R (R Z4912 u38 38) u76 76),Z1371,Z1371⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z5750 u96 96),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3115,(R Z6688 u108 108),Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R u63 Z3266 63),(R Z6829 u98 98),(R Z87 u98 98)⟩,⟨Z879,(R Z4244 u84 84),Z7486,Z879⟩,⟨Z1545,(R Z5116 u96 96),Z1545,Z1545⟩,⟨(R Z2593 u98 98),Z6058,(R Z2593 u98 98),(R Z2593 u98 98)⟩⟩,⟨⟨(R u86 Z290 86),Z3498,(R Z6982 u98 98),(R u86 Z290 86)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4590 u38 38),Z7728,(R u88 (R u86 Z1116 86) 88)⟩,⟨Z1901,(R (R Z5283 u38 38) u84 84),Z1901,Z1901⟩,⟨(R u86 Z2789 86),(R Z6276 u108 108),(R u86 Z2789 86),(R u86 Z2789 86)⟩⟩,⟨⟨(R u106 Z503 106),Z3756,Z7172,(R u106 Z503 106)⟩,⟨Z1303,(R Z4778 u84 84),Z1303,Z1303⟩,⟨Z2193,(R Z5604 u96 96),Z2193,Z2193⟩,⟨(R u106 Z2994 106),(R (R Z6552 u98 98) u108 108),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨Z709,Z3994,Z7306,Z709⟩,⟨Z1400,(R (R Z4957 u38 38) u76 76),Z1400,Z1400⟩,⟨Z2390,(R Z5809 u38 38),Z2390,Z2390⟩,⟨(R u127 Z3153 127),Z6727,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3317,(R Z6851 u108 108),(R u65 Z129 65)⟩,⟨Z937,Z4366,(R Z7594 u98 98),Z937⟩,⟨(R Z1630 u24 24),(R Z5160 u38 38),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),Z6128,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z335 79),Z3559,Z7038,(R u79 Z335 79)⟩,⟨(R u88 Z1159 88),Z4638,(R Z7763 u98 98),(R u88 Z1159 88)⟩,⟨(R Z1974 u104 104),(R Z5312 u84 84),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u63 Z2824 63),Z6406,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z562 u76 76),Z3817,Z7199,(R Z562 u76 76)⟩,⟨Z1322,Z4848,Z1322,Z1322⟩,⟨(R u36 Z2250 36),(R Z5662 u96 96),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3018,(R Z6583 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z728 15),(R Z4066 u76 76),Z7342,(R u15 Z728 15)⟩,⟨Z1416,(R Z5001 u76 76),Z1416,Z1416⟩,⟨(R u40 Z2465 40),Z5836,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3198,Z6748,Z3198,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3227,Z6778,(R u65 Z23 65)⟩,⟨(R u79 Z755 79),Z4134,(R Z7389 u108 108),(R u79 Z755 79)⟩,⟨Z1491,(R Z5046 u76 76),Z1491,Z1491⟩,⟨(R u113 Z2529 113),(R Z5915 u98 98),(R u113 Z2529 113),(R u113 Z2529 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3395,Z6888,(R u1 Z195 1)⟩,⟨(R Z991 u24 24),Z4464,(R (R Z7647 u98 98) u108 108),(R Z991 u24 24)⟩,⟨Z1817,(R (R Z5224 u84 84) u96 96),Z1817,Z1817⟩,⟨Z2700,(R Z6194 u98 98),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z414 1),Z3618,Z7081,(R u1 Z414 1)⟩,⟨Z1261,Z4726,Z1261,Z1261⟩,⟨(R u40 (R u36 Z2047 36) 40),(R (R Z5533 u38 38) u96 96),(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u88 Z2900 88),Z6472,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z646 79),Z3864,Z7245,(R u79 Z646 79)⟩,⟨Z1343,Z4890,Z1343,Z1343⟩,⟨Z2339,(R Z5726 u96 96),Z2339,Z2339⟩,⟨Z3091,Z6670,Z3091,Z3091⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u127 Z3252 127),Z6815,(R u1 Z40 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4198 u84 84),Z7436,(R (R Z810 u76 76) u96 96)⟩,⟨Z1513,Z5090,Z1513,Z1513⟩,⟨(R u49 Z2546 49),(R Z6010 u108 108),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z247,Z3460,Z6931,Z247⟩,⟨(R u88 (R u86 Z1103 86) 88),(R Z4530 u96 96),(R Z7695 u98 98),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u36 Z1834 36),(R Z5257 u84 84),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2750,Z6230,Z2750,Z2750⟩⟩,⟨⟨Z455,Z3703,Z7127,Z455⟩,⟨Z1291,(R Z4749 u76 76),Z1291,Z1291⟩,⟨(R u106 Z2168 106),Z5578,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2955 113),Z6520,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z692,(R Z3907 u84 84),Z7289,Z692⟩,⟨Z1382,(R Z4920 u76 76),Z1382,Z1382⟩,⟨Z2378,(R Z5791 u38 38),Z2378,Z2378⟩,⟨(R Z3121 u108 108),Z6710,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u63 Z3270 63),Z6835,(R u1 Z100 1)⟩,⟨Z888,Z4318,(R Z7573 u108 108),Z888⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5130,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6078,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨Z295,Z3517,Z6990,Z295⟩,⟨(R u86 Z1122 86),(R Z4602 u38 38),(R (R Z7736 u98 98) u108 108),(R u86 Z1122 86)⟩,⟨Z1912,(R Z5290 u84 84),Z1912,Z1912⟩,⟨(R u86 Z2794 86),Z6300,(R u86 Z2794 86),(R u86 Z2794 86)⟩⟩,⟨⟨Z512,Z3762,Z7177,Z512⟩,⟨Z1307,(R Z4783 u84 84),Z1307,Z1307⟩,⟨Z2214,(R Z5621 u38 38),Z2214,Z2214⟩,⟨(R u106 Z3001 106),(R Z6558 u98 98),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨Z714,(R Z4008 u96 96),Z7324,Z714⟩,⟨Z1404,(R Z4973 u76 76),Z1404,Z1404⟩,⟨Z2394,(R Z5813 u38 38),Z2394,Z2394⟩,⟨(R u127 Z3164 127),Z6731,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨Z147,Z3322,(R Z6858 u108 108),Z147⟩,⟨Z961,(R Z4386 u38 38),Z7602,Z961⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5164 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2654,Z6136,Z2654,Z2654⟩⟩,⟨⟨(R u79 Z344 79),Z3566,(R Z7043 u98 98),(R u79 Z344 79)⟩,⟨Z1168,Z4678,(R Z7768 u98 98),Z1168⟩,⟨(R u40 Z1978 40),(R (R Z5455 u38 38) u96 96),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z2840 127),Z6416,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z579,Z3828,(R Z7217 u98 98),Z579⟩,⟨Z1326,(R Z4855 u96 96),Z1326,Z1326⟩,⟨(R u36 Z2260 36),(R Z5678 u38 38),(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨(R u63 Z3031 63),Z6591,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4078 u76 76) u96 96),(R Z7348 u108 108),(R u15 Z734 15)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5008 u76 76) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R (R Z2501 u104 104) u108 108),Z5857,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3203,Z6753,Z3203,Z3203⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3216,Z6761,(R u1 Z5 1)⟩,⟨(R u79 Z742 79),(R Z4098 u76 76),(R Z7356 u98 98),(R u79 Z742 79)⟩,⟨Z1464,(R (R Z5023 u38 38) u76 76),Z1464,Z1464⟩,⟨(R u49 Z2510 49),Z5864,(R u49 Z2510 49),(R u49 Z2510 49)⟩⟩,⟨⟨(R u36 Z159 36),Z3327,(R Z6876 u108 108),(R u36 Z159 36)⟩,⟨Z969,Z4422,Z7631,Z969⟩,⟨(R (R Z1737 u38 38) u42 42),Z5179,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u36 Z2666 36),Z6156,(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R u40 Z366 40),Z3591,Z7053,(R u40 Z366 40)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),Z4690,Z7794,(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R Z2024 u104 104),Z5499,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2850 127),Z6436,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z589,Z3845,Z7227,Z589⟩,⟨Z1331,(R Z4870 u38 38),Z1331,Z1331⟩,⟨Z2312,Z5704,Z2312,Z2312⟩,⟨(R u127 Z3050 127),(R Z6610 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u63 Z3235 63),Z6784,(R u65 Z28 65)⟩,⟨(R u15 Z761 15),(R Z4154 u38 38),Z7394,(R u15 Z761 15)⟩,⟨Z1496,(R Z5053 u76 76),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z5968,(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u1 Z207 1),Z3418,(R Z6907 u98 98),(R u1 Z207 1)⟩,⟨Z1037,Z4482,(R Z7655 u108 108),Z1037⟩,⟨(R u40 (R u36 Z1823 36) 40),(R (R Z5236 u84 84) u96 96),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u49 Z2718 49),Z6202,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3637,Z7104,(R u1 Z424 1)⟩,⟨Z1268,(R Z4736 u76 76),Z1268,Z1268⟩,⟨Z2096,(R Z5551 u38 38),Z2096,Z2096⟩,⟨(R u49 Z2920 49),Z6483,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z659 79),Z3875,(R Z7254 u98 98),(R u79 Z659 79)⟩,⟨Z1357,Z4899,Z1357,Z1357⟩,⟨Z2345,(R Z5740 u96 96),Z2345,Z2345⟩,⟨Z3097,(R Z6679 u108 108),Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u127 Z3257 127),Z6820,(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4218 u38 38) u84 84),(R Z7444 u98 98),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1525 u22 22),(R Z5104 u96 96),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u49 Z2551 49),Z6020,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3467,Z6960,(R u86 Z276 86)⟩,⟨(R u86 Z1108 86),(R Z4540 u96 96),Z7708,(R u86 Z1108 86)⟩,⟨Z1871,(R (R Z5266 u84 84) u96 96),Z1871,Z1871⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6254 u98 98),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨Z480,Z3724,(R Z7136 u98 98),Z480⟩,⟨Z1296,(R Z4759 u38 38),Z1296,Z1296⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),Z5584,(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨Z2978,(R Z6539 u98 98),Z2978,Z2978⟩⟩,⟨⟨Z697,(R Z3931 u96 96),Z7295,Z697⟩,⟨Z1393,(R (R (R Z4928 u38 38) u76 76) u84 84),Z1393,Z1393⟩,⟨Z2383,(R Z5802 u38 38),Z2383,Z2383⟩,⟨(R u63 Z3126 63),Z6718,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u127 Z3291 127),(R Z6840 u98 98),(R u65 Z115 65)⟩,⟨Z917,(R Z4336 u38 38),Z7584,Z917⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5139 u38 38) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2621 113),Z6104,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3536,(R Z6999 u98 98),(R u15 Z315 15)⟩,⟨Z1145,(R Z4612 u38 38),(R Z7745 u98 98),Z1145⟩,⟨Z1923,(R Z5305 u84 84),Z1923,Z1923⟩,⟨Z2800,(R Z6312 u98 98),Z2800,Z2800⟩⟩,⟨⟨(R u15 Z530 15),Z3774,Z7184,(R u15 Z530 15)⟩,⟨Z1315,Z4821,Z1315,Z1315⟩,⟨(R Z2237 u108 108),Z5643,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3006,(R Z6564 u98 98),Z3006,Z3006⟩⟩,⟨⟨Z719,Z4034,Z7331,Z719⟩,⟨Z1409,(R (R Z4982 u38 38) u76 76),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5825,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3182,Z6737,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3220,Z6767,(R u1 Z12 1)⟩,⟨(R u79 Z747 79),(R Z4110 u76 76),(R Z7360 u98 98),(R u79 Z747 79)⟩,⟨Z1470,(R (R Z5027 u38 38) u76 76),Z1470,Z1470⟩,⟨(R u49 Z2518 49),Z5869,(R u49 Z2518 49),(R u49 Z2518 49)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3357,Z6880,(R (R Z188 u76 76) u84 84)⟩,⟨Z978,(R Z4436 u38 38),Z7637,Z978⟩,⟨Z1785,Z5187,Z1785,Z1785⟩,⟨Z2684,Z6172,Z2684,Z2684⟩⟩,⟨⟨(R u88 Z385 88),Z3596,Z7062,(R u88 Z385 88)⟩,⟨Z1242,Z4698,Z7852,Z1242⟩,⟨Z2029,(R Z5512 u38 38),Z2029,Z2029⟩,⟨(R u40 Z2871 40),Z6450,(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z619 15),Z3854,Z7235,(R u15 Z619 15)⟩,⟨Z1335,(R Z4874 u38 38),Z1335,Z1335⟩,⟨Z2321,(R (R Z5717 u38 38) u96 96),Z2321,Z2321⟩,⟨(R u127 Z3061 127),Z6624,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u63 Z3242 63),Z6791,(R u65 Z32 65)⟩,⟨(R u15 Z765 15),Z4168,Z7412,(R u15 Z765 15)⟩,⟨Z1501,(R (R Z5062 u84 84) u96 96),Z1501,Z1501⟩,⟨(R u113 Z2538 113),(R Z5990 u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3437,Z6920,(R u65 Z226 65)⟩,⟨(R Z1046 u22 22),Z4502,(R Z7681 u108 108),(R Z1046 u22 22)⟩,⟨(R u36 Z1827 36),(R Z5244 u84 84),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u113 Z2732 113),(R Z6214 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3665,(R Z7108 u98 98),(R u65 Z440 65)⟩,⟨Z1283,(R (R Z4740 u76 76) u96 96),Z1283,Z1283⟩,⟨(R Z2108 u42 42),(R Z5557 u38 38),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u49 Z2932 49),(R Z6494 u98 98),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z676,Z3881,Z7262,Z676⟩,⟨Z1366,(R Z4908 u76 76),Z1366,Z1366⟩,⟨Z2352,(R Z5747 u96 96),Z2352,Z2352⟩,⟨Z3108,(R Z6684 u108 108),Z3108,Z3108⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u127 Z3261 127),Z6826,(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4238 u84 84),(R Z7452 u98 98),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u86 Z1535 86),Z5113,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2572 113),Z6040,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3493,(R Z6977 u108 108),(R u86 Z287 86)⟩,⟨(R u88 (R u86 Z1113 86) 88),(R Z4548 u96 96),(R Z7725 u108 108),(R u88 (R u86 Z1113 86) 88)⟩,⟨(R Z1896 u38 38),(R (R Z5280 u38 38) u84 84),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2782,Z6264,Z2782,Z2782⟩⟩,⟨⟨(R u106 Z492 106),Z3739,(R Z7166 u108 108),(R u106 Z492 106)⟩,⟨Z1300,(R (R Z4773 u84 84) u96 96),Z1300,Z1300⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z5589 u38 38),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨(R Z2989 u42 42),(R Z6548 u98 98),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z706,Z3978,Z7303,Z706⟩,⟨Z1397,(R (R Z4934 u76 76) u84 84),Z1397,Z1397⟩,⟨(R u106 Z2387 106),(R Z5806 u38 38),(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3140 63),Z6723,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u127 Z3296 127),(R Z6845 u98 98),(R u65 Z126 65)⟩,⟨Z934,Z4354,(R Z7588 u98 98),Z934⟩,⟨(R Z1627 u24 24),(R Z5147 u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),Z6120,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3543,Z7031,(R u79 Z328 79)⟩,⟨(R Z1154 u24 24),(R Z4620 u38 38),(R (R Z7760 u98 98) u108 108),(R Z1154 u24 24)⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5309 u84 84),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨(R u63 Z2814 63),(R Z6332 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3813,Z7189,(R u79 Z555 79)⟩,⟨Z1319,Z4825,Z1319,Z1319⟩,⟨(R u36 Z2247 36),(R Z5659 u96 96),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R u106 Z3010 106),Z6572,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨Z723,(R Z4050 u76 76),Z7339,Z723⟩,⟨Z1413,(R Z4990 u76 76),Z1413,Z1413⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5832,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3195,Z6745,Z3195,Z3195⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3224,Z6775,(R u65 Z20 65)⟩,⟨(R u79 Z751 79),(R Z4122 u84 84),Z7375,(R u79 Z751 79)⟩,⟨Z1480,(R Z5033 u76 76),Z1480,Z1480⟩,⟨(R u113 Z2526 113),Z5879,(R u113 Z2526 113),(R u113 Z2526 113)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3378,Z6884,(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z985,Z4456,Z7641,Z985⟩,⟨(R Z1813 u100 100),Z5192,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6186,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R Z401 u104 104),Z3615,Z7067,(R Z401 u104 104)⟩,⟨Z1257,Z4716,Z1257,Z1257⟩,⟨(R u40 Z2038 40),(R Z5523 u38 38),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u88 Z2892 88),Z6460,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u15 Z631 15),Z3861,Z7240,(R u15 Z631 15)⟩,⟨Z1339,Z4880,Z1339,Z1339⟩,⟨Z2329,(R (R Z5722 u38 38) u96 96),Z2329,Z2329⟩,⟨Z3085,(R Z6656 u108 108),Z3085,Z3085⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u127 Z3249 127),(R Z6808 u98 98),(R u1 Z37 1)⟩,⟨(R u79 Z786 79),Z4182,(R Z7424 u98 98),(R u79 Z786 79)⟩,⟨Z1507,(R Z5070 u84 84),Z1507,Z1507⟩,⟨(R u49 Z2543 49),Z5996,(R u49 Z2543 49),(R u49 Z2543 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3454,(R Z6927 u108 108),(R u65 Z238 65)⟩,⟨(R u86 Z1057 86),(R (R Z4520 u38 38) u96 96),(R Z7688 u98 98),(R u86 Z1057 86)⟩,⟨(R u40 (R u36 Z1831 36) 40),(R (R Z5249 u38 38) u84 84),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u113 Z2743 113),Z6222,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3680,Z7119,(R u65 Z449 65)⟩,⟨Z1288,(R Z4746 u76 76),Z1288,Z1288⟩,⟨(R u106 Z2115 106),Z5564,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2947 113),Z6504,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z689,Z3886,(R Z7285 u108 108),Z689⟩,⟨Z1375,(R Z4915 u76 76),Z1375,Z1375⟩,⟨(R u106 Z2375 106),(R Z5751 u96 96),(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3118 u108 108),Z6696,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩⟩,⟨⟨⟨Z88,(R u63 Z3267 63),Z6830,Z88⟩,⟨(R Z885 u22 22),(R Z4250 u84 84),Z7487,(R Z885 u22 22)⟩,⟨(R u86 Z1546 86),(R Z5118 u38 38),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2594,(R Z6062 u98 98),Z2594,Z2594⟩⟩,⟨⟨Z291,Z3506,(R Z6987 u108 108),Z291⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z4592 u38 38),Z7729,(R u88 (R u86 Z1117 86) 88)⟩,⟨Z1905,(R (R Z5284 u38 38) u84 84),Z1905,Z1905⟩,⟨Z2790,Z6280,Z2790,Z2790⟩⟩,⟨⟨(R u106 Z504 106),Z3758,Z7173,(R u106 Z504 106)⟩,⟨Z1304,(R Z4780 u84 84),Z1304,Z1304⟩,⟨Z2204,(R Z5605 u96 96),Z2204,Z2204⟩,⟨Z2995,(R Z6554 u98 98),Z2995,Z2995⟩⟩,⟨⟨Z710,Z3998,Z7320,Z710⟩,⟨Z1401,(R Z4966 u76 76),Z1401,Z1401⟩,⟨(R u106 Z2391 106),(R Z5810 u38 38),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3154 127),Z6728,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3318,Z6853,(R u65 Z130 65)⟩,⟨Z941,Z4370,(R Z7595 u98 98),Z941⟩,⟨(R Z1631 u24 24),(R Z5161 u38 38),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),(R Z6130 u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3560,Z7040,(R u79 Z340 79)⟩,⟨(R u88 Z1161 88),Z4642,(R Z7764 u98 98),(R u88 Z1161 88)⟩,⟨(R Z1975 u98 98),Z5429,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u63 Z2826 63),Z6408,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z567,Z3823,Z7201,Z567⟩,⟨Z1323,(R (R Z4850 u38 38) u96 96),Z1323,Z1323⟩,⟨(R u36 Z2251 36),(R Z5674 u38 38),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨(R u63 Z3023 63),(R Z6584 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4070 u76 76),(R Z7343 u98 98),(R u15 Z730 15)⟩,⟨Z1424,(R (R (R Z5003 u38 38) u76 76) u96 96),Z1424,Z1424⟩,⟨(R u40 Z2468 40),Z5853,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3199,Z6749,Z3199,Z3199⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3228,Z6780,(R u65 Z24 65)⟩,⟨(R u79 Z757 79),Z4138,(R Z7390 u108 108),(R u79 Z757 79)⟩,⟨Z1492,(R Z5047 u76 76),Z1492,Z1492⟩,⟨(R u113 Z2530 113),(R Z5935 u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3397,Z6889,(R u1 Z199 1)⟩,⟨(R Z992 u24 24),Z4466,(R Z7648 u98 98),(R Z992 u24 24)⟩,⟨(R u40 (R u36 Z1819 36) 40),(R (R Z5226 u38 38) u84 84),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R u49 Z2701 49),(R Z6195 u98 98),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3619,Z7095,(R u1 Z415 1)⟩,⟨Z1262,Z4730,Z1262,Z1262⟩,⟨(R u40 (R u36 Z2048 36) 40),(R Z5538 u96 96),(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u88 Z2903 88),(R Z6474 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z647 79),Z3866,Z7246,(R u79 Z647 79)⟩,⟨Z1349,Z4892,Z1349,Z1349⟩,⟨Z2341,(R Z5728 u96 96),Z2341,Z2341⟩,⟨Z3093,Z6672,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u127 Z3253 127),Z6816,(R u1 Z41 1)⟩,⟨Z811,(R Z4202 u84 84),Z7440,Z811⟩,⟨Z1516,(R Z5093 u38 38),Z1516,Z1516⟩,⟨(R u49 Z2547 49),(R Z6011 u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3462,Z6935,(R Z268 u22 22)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4532 u96 96),(R Z7696 u98 98),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 (R u36 Z1835 36) 40),(R (R (R Z5259 u38 38) u84 84) u96 96),(R u40 (R u36 Z1835 36) 40),(R u40 (R u36 Z1835 36) 40)⟩,⟨Z2753,Z6232,Z2753,Z2753⟩⟩,⟨⟨Z459,Z3706,(R Z7128 u98 98),Z459⟩,⟨Z1292,(R Z4750 u76 76),Z1292,Z1292⟩,⟨(R u106 Z2169 106),Z5579,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u113 Z2956 113),(R Z6534 u98 98),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z693,Z3915,Z7290,Z693⟩,⟨Z1388,(R (R Z4923 u76 76) u84 84),Z1388,Z1388⟩,⟨(R u106 Z2379 106),(R Z5792 u38 38),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R Z3122 u108 108),Z6712,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u63 Z3271 63),Z6836,(R u1 Z102 1)⟩,⟨(R Z889 u22 22),Z4322,Z7575,(R Z889 u22 22)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5134,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2607 49),(R Z6082 u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u15 Z305 15),Z3521,Z6991,(R u15 Z305 15)⟩,⟨(R u86 Z1127 86),(R Z4604 u38 38),(R Z7738 u98 98),(R u86 Z1127 86)⟩,⟨Z1918,(R Z5299 u84 84),Z1918,Z1918⟩,⟨(R u86 Z2795 86),Z6302,(R u86 Z2795 86),(R u86 Z2795 86)⟩⟩,⟨⟨(R u15 Z517 15),Z3763,(R Z7178 u98 98),(R u15 Z517 15)⟩,⟨Z1308,(R Z4815 u96 96),Z1308,Z1308⟩,⟨Z2229,(R Z5622 u38 38),Z2229,Z2229⟩,⟨Z3002,(R Z6559 u98 98),Z3002,Z3002⟩⟩,⟨⟨Z715,(R Z4014 u38 38),(R Z7327 u108 108),Z715⟩,⟨Z1405,(R Z4975 u76 76),Z1405,Z1405⟩,⟨Z2398,(R Z5814 u38 38),Z2398,Z2398⟩,⟨(R u127 Z3165 127),Z6732,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨Z149,Z3323,Z6860,Z149⟩,⟨(R Z964 u84 84),Z4390,(R Z7624 u108 108),(R Z964 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5166,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2656,Z6140,Z2656,Z2656⟩⟩,⟨⟨(R u79 Z346 79),Z3572,(R Z7048 u108 108),(R u79 Z346 79)⟩,⟨Z1181,Z4680,(R Z7787 u108 108),Z1181⟩,⟨Z2003,(R Z5460 u96 96),Z2003,Z2003⟩,⟨(R u127 Z2841 127),Z6420,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z580,Z3829,Z7218,Z580⟩,⟨Z1327,(R Z4856 u96 96),Z1327,Z1327⟩,⟨Z2261,(R Z5679 u38 38),Z2261,Z2261⟩,⟨(R u63 Z3036 63),Z6592,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4080 u76 76) u96 96),Z7349,(R u15 Z735 15)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R Z5009 u76 76) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5858,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3208,(R Z6754 u98 98),Z3208,Z3208⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3217,Z6762,(R u1 Z6 1)⟩,⟨(R u79 Z743 79),(R Z4100 u76 76),(R (R Z7357 u98 98) u108 108),(R u79 Z743 79)⟩,⟨Z1465,(R (R Z5024 u38 38) u76 76),Z1465,Z1465⟩,⟨(R u49 Z2511 49),Z5865,(R u49 Z2511 49),(R u49 Z2511 49)⟩⟩,⟨⟨(R u36 Z160 36),Z3328,(R Z6877 u108 108),(R u36 Z160 36)⟩,⟨Z972,(R Z4426 u96 96),Z7632,Z972⟩,⟨Z1765,Z5180,Z1765,Z1765⟩,⟨(R u36 Z2667 36),Z6164,(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R u40 Z368 40),Z3593,Z7055,(R u40 Z368 40)⟩,⟨Z1235,Z4692,Z7812,Z1235⟩,⟨(R Z2025 u104 104),Z5505,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2852 127),Z6444,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z590,Z3847,(R Z7228 u98 98),Z590⟩,⟨Z1332,(R Z4871 u38 38),Z1332,Z1332⟩,⟨Z2313,Z5705,Z2313,Z2313⟩,⟨(R u127 Z3051 127),(R Z6611 u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u63 Z3238 63),(R Z6788 u108 108),(R u65 Z29 65)⟩,⟨(R u15 Z762 15),(R Z4156 u38 38),Z7395,(R u15 Z762 15)⟩,⟨Z1497,(R Z5054 u76 76),Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z5985,(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3420,Z6914,(R u1 Z213 1)⟩,⟨Z1038,Z4490,Z7657,Z1038⟩,⟨(R u40 (R u36 Z1824 36) 40),(R (R Z5238 u38 38) u84 84),(R u40 (R u36 Z1824 36) 40),(R u40 (R u36 Z1824 36) 40)⟩,⟨(R u49 Z2719 49),Z6204,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3639,Z7105,(R u1 Z426 1)⟩,⟨Z1273,(R Z4737 u76 76),Z1273,Z1273⟩,⟨(R Z2104 u42 42),(R Z5553 u38 38),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u49 Z2921 49),Z6486,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z660 79),Z3878,(R Z7255 u98 98),(R u79 Z660 79)⟩,⟨Z1361,Z4900,Z1361,Z1361⟩,⟨Z2347,(R Z5741 u96 96),Z2347,Z2347⟩,⟨Z3099,(R Z6680 u108 108),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u127 Z3258 127),Z6821,(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4222 u84 84),(R (R Z7448 u98 98) u108 108),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u86 Z1531 86),(R Z5106 u38 38),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u113 Z2568 113),Z6028,(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3488,(R Z6961 u98 98),(R u86 Z281 86)⟩,⟨(R u86 Z1110 86),(R Z4542 u96 96),Z7709,(R u86 Z1110 86)⟩,⟨(R Z1892 u38 38),(R (R Z5267 u84 84) u96 96),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z6255 u98 98),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R Z483 u42 42),Z3733,Z7143,(R Z483 u42 42)⟩,⟨Z1297,Z4767,Z1297,Z1297⟩,⟨(R (R u106 Z2185 106) u108 108),Z5585,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z2983,(R Z6540 u98 98),Z2983,Z2983⟩⟩,⟨⟨Z702,(R Z3939 u38 38),Z7296,Z702⟩,⟨Z1394,(R (R Z4929 u76 76) u84 84),Z1394,Z1394⟩,⟨Z2384,(R Z5803 u38 38),Z2384,Z2384⟩,⟨(R u63 Z3127 63),Z6719,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u127 Z3292 127),(R Z6842 u98 98),(R u65 Z116 65)⟩,⟨Z922,Z4338,Z7585,Z922⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5144 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2622 113),Z6108,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u15 Z317 15),Z3538,(R Z7000 u98 98),(R u15 Z317 15)⟩,⟨(R Z1150 u24 24),(R Z4614 u38 38),(R Z7746 u98 98),(R Z1150 u24 24)⟩,⟨Z1958,(R Z5306 u84 84),Z1958,Z1958⟩,⟨Z2806,Z6316,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z531 15),Z3792,Z7185,(R u15 Z531 15)⟩,⟨Z1316,Z4822,Z1316,Z1316⟩,⟨(R Z2238 u108 108),Z5647,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u106 Z3007 106),(R Z6566 u98 98),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨Z720,Z4038,Z7332,Z720⟩,⟨Z1410,(R Z4987 u76 76),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5826,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3188,(R Z6738 u98 98),Z3188,Z3188⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3221,Z6768,(R u1 Z16 1)⟩,⟨(R u79 Z748 79),(R Z4114 u76 76),(R Z7361 u98 98),(R u79 Z748 79)⟩,⟨Z1471,(R (R Z5028 u38 38) u76 76),Z1471,Z1471⟩,⟨(R u49 Z2521 49),Z5870,(R u49 Z2521 49),(R u49 Z2521 49)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3372,Z6881,(R (R Z189 u76 76) u100 100)⟩,⟨Z979,Z4438,(R Z7638 u108 108),Z979⟩,⟨Z1808,Z5189,Z1808,Z1808⟩,⟨(R Z2694 u100 100),Z6174,(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u88 Z391 88),Z3602,Z7064,(R u88 Z391 88)⟩,⟨Z1247,Z4706,Z1247,Z1247⟩,⟨(R u40 (R u36 Z2035 36) 40),Z5519,(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R Z2881 u24 24),Z6452,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z620 15),Z3858,Z7236,(R u15 Z620 15)⟩,⟨Z1336,(R Z4875 u38 38),Z1336,Z1336⟩,⟨Z2326,(R (R Z5719 u38 38) u96 96),Z2326,Z2326⟩,⟨(R u127 Z3062 127),Z6628,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u63 Z3244 63),Z6792,(R u65 Z34 65)⟩,⟨(R u15 Z766 15),Z4170,(R Z7413 u98 98),(R u15 Z766 15)⟩,⟨Z1503,(R (R Z5064 u38 38) u84 84),Z1503,Z1503⟩,⟨(R u113 Z2540 113),(R Z5991 u98 98),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3439,Z6921,(R u65 Z227 65)⟩,⟨(R Z1048 u22 22),Z4506,Z7682,(R Z1048 u22 22)⟩,⟨(R u36 Z1828 36),(R Z5245 u84 84),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u113 Z2733 113),(R Z6215 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3666,(R Z7113 u108 108),(R u65 Z441 65)⟩,⟨Z1285,(R (R Z4742 u38 38) u76 76),Z1285,Z1285⟩,⟨(R u106 Z2110 106),(R Z5558 u38 38),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2940 113),(R Z6495 u98 98),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z682,Z3882,Z7263,Z682⟩,⟨Z1369,(R Z4909 u76 76),Z1369,Z1369⟩,⟨Z2358,(R Z5748 u96 96),Z2358,Z2358⟩,⟨Z3110,(R Z6686 u108 108),Z3110,Z3110⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u127 Z3263 127),Z6827,(R u65 Z67 65)⟩,⟨Z864,(R Z4240 u84 84),Z7458,Z864⟩,⟨(R u86 Z1543 86),Z5114,(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u113 Z2574 113),Z6050,(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨Z288,Z3495,Z6979,Z288⟩,⟨(R u88 (R u86 Z1114 86) 88),(R Z4550 u96 96),(R Z7726 u108 108),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z1899,(R (R Z5281 u38 38) u84 84),Z1899,Z1899⟩,⟨(R u86 Z2783 86),Z6272,(R u86 Z2783 86),(R u86 Z2783 86)⟩⟩,⟨⟨(R u106 Z495 106),Z3741,Z7170,(R u106 Z495 106)⟩,⟨Z1301,(R (R Z4775 u38 38) u84 84),Z1301,Z1301⟩,⟨Z2189,Z5597,Z2189,Z2189⟩,⟨(R Z2990 u42 42),(R (R Z6550 u98 98) u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z707,(R Z3982 u84 84),Z7304,Z707⟩,⟨Z1398,(R (R Z4935 u76 76) u84 84),Z1398,Z1398⟩,⟨Z2388,(R Z5807 u38 38),Z2388,Z2388⟩,⟨(R u127 Z3151 127),Z6725,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u127 Z3298 127),(R Z6846 u98 98),(R u65 Z127 65)⟩,⟨Z935,Z4358,(R Z7589 u98 98),Z935⟩,⟨(R Z1628 u24 24),(R Z5157 u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),Z6122,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3553,Z7035,(R u79 Z331 79)⟩,⟨(R u88 Z1156 88),Z4626,(R (R Z7761 u98 98) u108 108),(R u88 Z1156 88)⟩,⟨(R (R Z1972 u98 98) u104 104),(R Z5310 u84 84),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u63 Z2815 63),Z6346,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3814,Z7191,(R u79 Z556 79)⟩,⟨Z1320,(R Z4838 u96 96),Z1320,Z1320⟩,⟨Z2248,(R Z5660 u96 96),Z2248,Z2248⟩,⟨(R u106 Z3011 106),Z6580,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4054 u76 76) u84 84),Z7340,(R u15 Z726 15)⟩,⟨Z1414,(R (R Z4991 u76 76) u96 96),Z1414,Z1414⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5834,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3196,Z6746,Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3225,Z6776,(R u65 Z21 65)⟩,⟨(R u79 Z752 79),(R Z4123 u84 84),Z7376,(R u79 Z752 79)⟩,⟨Z1483,(R Z5043 u76 76),Z1483,Z1483⟩,⟨(R u113 Z2527 113),Z5886,(R u113 Z2527 113),(R u113 Z2527 113)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3380,Z6885,(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z986,Z4458,Z7642,Z986⟩,⟨(R Z1814 u100 100),(R Z5210 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6190,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨Z406,Z3616,Z7069,Z406⟩,⟨Z1259,Z4718,Z1259,Z1259⟩,⟨(R u40 Z2039 40),Z5530,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2896,Z6464,Z2896,Z2896⟩⟩,⟨⟨(R u15 Z634 15),Z3862,(R Z7243 u108 108),(R u15 Z634 15)⟩,⟨Z1340,Z4881,Z1340,Z1340⟩,⟨Z2330,(R (R Z5723 u38 38) u96 96),Z2330,Z2330⟩,⟨Z3086,Z6660,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u127 Z3250 127),Z6809,(R u1 Z38 1)⟩,⟨(R u79 Z788 79),Z4186,(R Z7429 u108 108),(R u79 Z788 79)⟩,⟨Z1510,(R Z5071 u84 84),Z1510,Z1510⟩,⟨(R u49 Z2544 49),Z6000,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3456,Z6928,(R u65 Z239 65)⟩,⟨(R u86 Z1058 86),(R Z4522 u96 96),(R (R Z7692 u98 98) u108 108),(R u86 Z1058 86)⟩,⟨(R u36 Z1832 36),(R Z5254 u84 84),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R u113 Z2744 113),Z6226,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3686,(R Z7123 u108 108),(R u65 Z450 65)⟩,⟨Z1289,(R Z4747 u76 76),Z1289,Z1289⟩,⟨(R u106 Z2116 106),Z5574,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2952 113),Z6512,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z690,Z3895,(R Z7286 u108 108),Z690⟩,⟨Z1376,(R Z4917 u76 76),Z1376,Z1376⟩,⟨Z2376,(R Z5752 u96 96),Z2376,Z2376⟩,⟨Z3119,Z6702,Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u63 Z3268 63),Z6831,(R u1 Z91 1)⟩,⟨(R Z886 u22 22),(R Z4251 u84 84),Z7567,(R Z886 u22 22)⟩,⟨(R Z1549 u96 96),(R Z5127 u96 96),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2596 49),(R Z6063 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u86 Z292 86),Z3510,Z6988,(R u86 Z292 86)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4598 u38 38),Z7730,(R u88 (R u86 Z1118 86) 88)⟩,⟨Z1906,(R Z5288 u84 84),Z1906,Z1906⟩,⟨(R u86 Z2792 86),Z6288,(R u86 Z2792 86),(R u86 Z2792 86)⟩⟩,⟨⟨(R u106 Z505 106),Z3759,Z7175,(R u106 Z505 106)⟩,⟨Z1305,(R Z4781 u84 84),Z1305,Z1305⟩,⟨Z2209,(R Z5606 u96 96),Z2209,Z2209⟩,⟨(R u106 Z2997 106),(R Z6555 u98 98),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z712,Z4002,Z7321,Z712⟩,⟨Z1402,(R (R Z4968 u76 76) u96 96),Z1402,Z1402⟩,⟨(R u106 Z2392 106),(R Z5811 u38 38),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨(R u127 Z3162 127),Z6729,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z139,Z3320,Z6854,Z139⟩,⟨Z943,Z4374,(R Z7596 u98 98),Z943⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5162 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2645,(R Z6131 u98 98),Z2645,Z2645⟩⟩,⟨⟨(R u79 Z341 79),Z3561,Z7041,(R u79 Z341 79)⟩,⟨(R u88 Z1162 88),Z4646,(R Z7766 u98 98),(R u88 Z1162 88)⟩,⟨(R (R Z1976 u98 98) u104 104),Z5431,(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨(R u127 Z2834 127),(R Z6410 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z574,Z3826,Z7215,Z574⟩,⟨Z1324,(R Z4851 u96 96),Z1324,Z1324⟩,⟨Z2252,(R Z5676 u38 38),Z2252,Z2252⟩,⟨(R u63 Z3024 63),Z6588,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4072 u76 76),Z7345,(R u15 Z731 15)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5004 u76 76) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u40 Z2469 40),Z5854,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3200,Z6751,Z3200,Z3200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3229,Z6781,(R u65 Z25 65)⟩,⟨Z758,Z4142,(R Z7391 u108 108),Z758⟩,⟨Z1493,(R Z5049 u76 76),Z1493,Z1493⟩,⟨(R u113 Z2531 113),Z5954,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3412,(R Z6891 u98 98),(R u1 Z200 1)⟩,⟨(R Z995 u24 24),(R Z4470 u96 96),(R Z7649 u98 98),(R Z995 u24 24)⟩,⟨(R u36 Z1820 36),(R Z5231 u84 84),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u49 Z2706 49),(R Z6196 u98 98),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3620,Z7096,(R u1 Z420 1)⟩,⟨Z1264,Z4731,Z1264,Z1264⟩,⟨(R u40 (R u36 Z2049 36) 40),(R Z5539 u96 96),(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R Z2906 u104 104),(R Z6475 u108 108),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z648 79),Z3868,Z7247,(R u79 Z648 79)⟩,⟨Z1350,Z4894,Z1350,Z1350⟩,⟨Z2342,(R Z5729 u96 96),Z2342,Z2342⟩,⟨Z3094,(R Z6674 u108 108),Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u127 Z3254 127),Z6817,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4206 u84 84),Z7441,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1519,Z5098,Z1519,Z1519⟩,⟨(R u49 Z2548 49),(R Z6012 u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3463,(R Z6936 u98 98),(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4534 u96 96),Z7701,(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R (R Z5260 u84 84) u96 96),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨(R Z2774 u38 38),Z6244,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z470,Z3716,(R (R Z7132 u98 98) u108 108),Z470⟩,⟨Z1293,Z4754,Z1293,Z1293⟩,⟨(R u106 Z2172 106),Z5581,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u113 Z2958 113),(R Z6535 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z694,Z3919,Z7291,Z694⟩,⟨Z1389,(R (R Z4924 u76 76) u84 84),Z1389,Z1389⟩,⟨(R u106 Z2380 106),(R Z5793 u38 38),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R Z3123 u108 108),Z6713,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u63 Z3272 63),Z6837,(R u1 Z103 1)⟩,⟨(R u86 Z907 86),(R Z4326 u96 96),Z7577,(R u86 Z907 86)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5135,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2609 49),Z6094,(R u49 Z2609 49),(R u49 Z2609 49)⟩⟩,⟨⟨(R u15 Z308 15),Z3522,(R Z6992 u98 98),(R u15 Z308 15)⟩,⟨Z1129,(R Z4606 u38 38),(R Z7739 u98 98),Z1129⟩,⟨Z1919,(R Z5300 u84 84),Z1919,Z1919⟩,⟨(R u86 Z2797 86),Z6307,(R u86 Z2797 86),(R u86 Z2797 86)⟩⟩,⟨⟨(R u15 Z518 15),Z3765,Z7180,(R u15 Z518 15)⟩,⟨Z1309,(R Z4817 u38 38),Z1309,Z1309⟩,⟨Z2230,(R Z5623 u38 38),Z2230,Z2230⟩,⟨(R u106 Z3003 106),(R Z6560 u98 98),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z716,(R Z4016 u38 38),Z7328,Z716⟩,⟨Z1406,(R Z4976 u76 76),Z1406,Z1406⟩,⟨Z2401,(R Z5815 u38 38),Z2401,Z2401⟩,⟨(R u127 Z3166 127),Z6733,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3324,Z6861,(R u36 Z150 36)⟩,⟨(R Z965 u84 84),Z4398,(R Z7625 u108 108),(R Z965 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5168,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2660,Z6148,Z2660,Z2660⟩⟩,⟨⟨Z353,Z3575,Z7050,Z353⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4682,(R Z7788 u108 108),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2015,(R Z5461 u96 96),Z2015,Z2015⟩,⟨(R u127 Z2846 127),Z6428,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z581,Z3830,(R Z7222 u108 108),Z581⟩,⟨Z1328,(R Z4857 u96 96),Z1328,Z1328⟩,⟨(R u36 Z2262 36),Z5686,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨(R u63 Z3037 63),Z6596,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4086 u38 38) u76 76),Z7350,(R u15 Z737 15)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5010 u76 76) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩,⟨(R Z2503 u108 108),Z5859,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3211,Z6755,Z3211,Z3211⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3218,Z6763,(R u1 Z7 1)⟩,⟨(R u79 Z744 79),(R Z4106 u76 76),(R Z7358 u98 98),(R u79 Z744 79)⟩,⟨Z1467,(R (R Z5025 u38 38) u76 76),Z1467,Z1467⟩,⟨(R u49 Z2512 49),Z5866,(R u49 Z2512 49),(R u49 Z2512 49)⟩⟩,⟨⟨(R u36 Z161 36),Z3342,Z6878,(R u36 Z161 36)⟩,⟨Z973,(R Z4428 u96 96),(R Z7633 u98 98),Z973⟩,⟨(R u36 Z1770 36),Z5183,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2669,Z6166,Z2669,Z2669⟩⟩,⟨⟨(R Z374 u24 24),Z3594,Z7057,(R Z374 u24 24)⟩,⟨Z1236,Z4694,(R Z7848 u108 108),Z1236⟩,⟨(R Z2027 u104 104),Z5509,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2855,Z6446,Z2855,Z2855⟩⟩,⟨⟨Z591,Z3848,(R Z7233 u108 108),Z591⟩,⟨Z1333,(R Z4872 u38 38),Z1333,Z1333⟩,⟨Z2318,Z5706,Z2318,Z2318⟩,⟨(R u127 Z3056 127),(R Z6612 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u63 Z3239 63),Z6789,(R u65 Z30 65)⟩,⟨(R u15 Z763 15),Z4158,Z7396,(R u15 Z763 15)⟩,⟨Z1499,(R Z5055 u76 76),Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z5986,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3432,Z6917,(R u65 Z221 65)⟩,⟨(R Z1044 u22 22),Z4494,(R Z7679 u108 108),(R Z1044 u22 22)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R Z5239 u84 84),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u113 Z2727 113),Z6210,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3641,Z7106,(R u65 Z434 65)⟩,⟨Z1274,(R Z4738 u76 76),Z1274,Z1274⟩,⟨(R Z2105 u42 42),(R Z5555 u38 38),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u49 Z2927 49),Z6490,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z669,Z3879,(R Z7256 u98 98),Z669⟩,⟨Z1363,Z4901,Z1363,Z1363⟩,⟨Z2348,(R Z5743 u96 96),Z2348,Z2348⟩,⟨Z3101,(R Z6682 u108 108),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u127 Z3259 127),(R Z6824 u108 108),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4230 u84 84),(R Z7450 u98 98),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1532,Z5111,Z1532,Z1532⟩,⟨(R u113 Z2569 113),Z6030,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u86 Z283 86),Z3489,Z6968,(R u86 Z283 86)⟩,⟨(R u86 Z1111 86),(R Z4544 u96 96),Z7720,(R u86 Z1111 86)⟩,⟨(R Z1893 u38 38),(R (R Z5277 u38 38) u84 84),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6256 u98 98),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R Z484 u42 42),Z3735,(R Z7164 u108 108),(R Z484 u42 42)⟩,⟨Z1298,(R Z4770 u84 84),Z1298,Z1298⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),Z5586,(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R Z2986 u42 42),(R Z6546 u98 98),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z703,Z3959,(R Z7297 u98 98),Z703⟩,⟨Z1395,(R (R Z4931 u76 76) u84 84),Z1395,Z1395⟩,⟨(R u106 Z2385 106),(R Z5804 u38 38),(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u63 Z3128 63),Z6720,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u127 Z3293 127),(R (R Z6843 u98 98) u108 108),(R u65 Z117 65)⟩,⟨Z923,Z4346,Z7586,Z923⟩,⟨Z1618,(R Z5145 u96 96),Z1618,Z1618⟩,⟨(R u113 Z2623 113),Z6112,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3540,(R Z7004 u108 108),(R u15 Z318 15)⟩,⟨(R Z1151 u24 24),(R Z4616 u38 38),(R Z7756 u98 98),(R Z1151 u24 24)⟩,⟨Z1959,(R Z5307 u84 84),Z1959,Z1959⟩,⟨(R u63 Z2808 63),Z6320,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3794,Z7186,(R u79 Z550 79)⟩,⟨Z1317,Z4823,Z1317,Z1317⟩,⟨(R Z2240 u108 108),Z5649,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u106 Z3008 106),(R Z6567 u98 98),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z721,Z4042,(R Z7333 u98 98),Z721⟩,⟨Z1411,(R Z4988 u76 76),Z1411,Z1411⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5827,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3190,(R Z6743 u108 108),Z3190,Z3190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3222,(R Z6769 u98 98),(R u1 Z18 1)⟩,⟨(R u79 Z749 79),(R Z4116 u76 76),Z7371,(R u79 Z749 79)⟩,⟨Z1478,(R Z5030 u76 76),Z1478,Z1478⟩,⟨(R u49 Z2524 49),Z5871,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3375,Z6882,(R (R Z190 u84 84) u100 100)⟩,⟨Z980,Z4450,Z7639,Z980⟩,⟨Z1809,Z5190,Z1809,Z1809⟩,⟨(R Z2695 u84 84),Z6176,(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R u88 Z393 88),Z3613,Z7065,(R u88 Z393 88)⟩,⟨Z1248,Z4710,Z1248,Z1248⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5520,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨Z2886,(R Z6454 u98 98),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z621 15),Z3859,Z7237,(R u15 Z621 15)⟩,⟨Z1337,Z4878,Z1337,Z1337⟩,⟨Z2327,(R (R Z5720 u38 38) u96 96),Z2327,Z2327⟩,⟨(R u127 Z3063 127),(R Z6654 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩⟩,⟨⟨⟨Z35,(R u63 Z3247 63),Z6806,Z35⟩,⟨(R u15 Z767 15),Z4174,Z7422,(R u15 Z767 15)⟩,⟨Z1504,(R Z5068 u84 84),Z1504,Z1504⟩,⟨Z2541,(R Z5992 u98 98),Z2541,Z2541⟩⟩,⟨⟨(R u65 Z232 65),Z3451,(R Z6922 u98 98),(R u65 Z232 65)⟩,⟨(R u86 Z1051 86),Z4510,Z7685,(R u86 Z1051 86)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R Z5246 u84 84),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u113 Z2738 113),(R Z6216 u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3668,Z7117,(R u65 Z446 65)⟩,⟨Z1286,(R Z4743 u76 76),Z1286,Z1286⟩,⟨(R u106 Z2112 106),Z5562,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2943 113),(R Z6496 u98 98),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z685,Z3884,Z7264,Z685⟩,⟨Z1370,(R (R Z4910 u76 76) u96 96),Z1370,Z1370⟩,⟨Z2364,(R Z5749 u96 96),Z2364,Z2364⟩,⟨Z3112,(R Z6687 u108 108),Z3112,Z3112⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u63 Z3265 63),Z6828,(R u65 Z69 65)⟩,⟨Z878,(R Z4242 u84 84),(R Z7482 u108 108),Z878⟩,⟨(R u86 Z1544 86),Z5115,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u113 Z2576 113),Z6054,(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨(R u86 Z289 86),Z3496,Z6981,(R u86 Z289 86)⟩,⟨(R u88 (R u86 Z1115 86) 88),(R Z4552 u96 96),Z7727,(R u88 (R u86 Z1115 86) 88)⟩,⟨Z1900,(R (R Z5282 u38 38) u84 84),Z1900,Z1900⟩,⟨(R u86 Z2788 86),(R Z6274 u108 108),(R u86 Z2788 86),(R u86 Z2788 86)⟩⟩,⟨⟨Z502,Z3747,Z7171,Z502⟩,⟨Z1302,(R Z4776 u84 84),Z1302,Z1302⟩,⟨Z2191,(R (R Z5599 u38 38) u96 96),Z2191,Z2191⟩,⟨Z2992,(R (R Z6551 u98 98) u108 108),Z2992,Z2992⟩⟩,⟨⟨Z708,Z3990,Z7305,Z708⟩,⟨Z1399,(R (R Z4936 u76 76) u84 84),Z1399,Z1399⟩,⟨Z2389,(R Z5808 u38 38),Z2389,Z2389⟩,⟨(R u127 Z3152 127),(R Z6726 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3316 u96 96),(R Z6847 u98 98),(R u65 Z128 65)⟩,⟨Z936,Z4362,(R (R Z7592 u98 98) u108 108),Z936⟩,⟨Z1629,(R Z5159 u38 38),Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z6126,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3557,Z7037,(R u79 Z334 79)⟩,⟨(R u88 Z1158 88),Z4634,(R (R Z7762 u98 98) u108 108),(R u88 Z1158 88)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5311 u84 84),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨(R u63 Z2821 63),Z6348,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z557 79),Z3816,(R Z7192 u98 98),(R u79 Z557 79)⟩,⟨Z1321,(R Z4840 u38 38),Z1321,Z1321⟩,⟨Z2249,(R Z5661 u96 96),Z2249,Z2249⟩,⟨Z3013,(R Z6582 u108 108),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z727 15),(R Z4062 u76 76),Z7341,(R u15 Z727 15)⟩,⟨Z1415,(R (R Z4993 u38 38) u76 76),Z1415,Z1415⟩,⟨Z2454,Z5835,Z2454,Z2454⟩,⟨Z3197,Z6747,Z3197,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3226,Z6777,(R u65 Z22 65)⟩,⟨(R u79 Z754 79),Z4130,Z7387,(R u79 Z754 79)⟩,⟨Z1490,(R Z5045 u76 76),Z1490,Z1490⟩,⟨(R u113 Z2528 113),Z5910,(R u113 Z2528 113),(R u113 Z2528 113)⟩⟩,⟨⟨Z194,Z3393,Z6886,Z194⟩,⟨Z990,Z4462,(R Z7643 u98 98),Z990⟩,⟨(R Z1815 u100 100),(R Z5222 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6192,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R u1 Z408 1),Z3617,(R Z7072 u98 98),(R u1 Z408 1)⟩,⟨Z1260,Z4722,Z1260,Z1260⟩,⟨(R u40 Z2040 40),Z5531,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u88 Z2898 88),Z6470,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z645 79),Z3863,Z7244,(R u79 Z645 79)⟩,⟨Z1341,Z4882,Z1341,Z1341⟩,⟨Z2338,(R (R Z5724 u38 38) u96 96),Z2338,Z2338⟩,⟨Z3087,Z6668,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u127 Z3251 127),(R Z6813 u108 108),(R u1 Z39 1)⟩,⟨(R u79 Z793 79),(R Z4194 u84 84),Z7431,(R u79 Z793 79)⟩,⟨Z1512,(R Z5072 u84 84),Z1512,Z1512⟩,⟨(R u49 Z2545 49),Z6006,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z244,Z3458,Z6929,Z244⟩,⟨Z1075,(R Z4524 u96 96),(R Z7694 u98 98),Z1075⟩,⟨(R u36 Z1833 36),(R Z5255 u84 84),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u113 Z2745 113),Z6228,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3697,Z7125,(R u65 Z452 65)⟩,⟨Z1290,(R Z4748 u76 76),Z1290,Z1290⟩,⟨Z2135,Z5577,Z2135,Z2135⟩,⟨(R u113 Z2953 113),(R Z6514 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z691,Z3903,Z7287,Z691⟩,⟨Z1381,(R Z4918 u76 76),Z1381,Z1381⟩,⟨Z2377,(R Z5790 u38 38),Z2377,Z2377⟩,⟨(R Z3120 u108 108),Z6706,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R u63 Z3269 63),(R Z6834 u108 108),(R u1 Z92 1)⟩,⟨(R Z887 u22 22),Z4314,(R Z7568 u98 98),(R Z887 u22 22)⟩,⟨Z1553,(R Z5129 u38 38),Z1553,Z1553⟩,⟨(R u49 Z2597 49),Z6068,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u86 Z293 86),Z3512,Z6989,(R u86 Z293 86)⟩,⟨(R u86 Z1120 86),(R Z4600 u38 38),Z7731,(R u86 Z1120 86)⟩,⟨Z1911,(R Z5289 u84 84),Z1911,Z1911⟩,⟨Z2793,Z6292,Z2793,Z2793⟩⟩,⟨⟨(R Z506 u76 76),Z3760,Z7176,(R Z506 u76 76)⟩,⟨Z1306,(R Z4782 u84 84),Z1306,Z1306⟩,⟨Z2212,(R Z5607 u96 96),Z2212,Z2212⟩,⟨Z2998,(R Z6556 u98 98),Z2998,Z2998⟩⟩,⟨⟨Z713,(R Z4006 u96 96),(R Z7322 u98 98),Z713⟩,⟨Z1403,(R (R Z4970 u38 38) u76 76),Z1403,Z1403⟩,⟨(R u106 Z2393 106),(R Z5812 u38 38),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u127 Z3163 127),Z6730,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨Z141,Z3321,Z6855,Z141⟩,⟨Z960,(R Z4378 u96 96),(R Z7600 u108 108),Z960⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5163 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2647,(R Z6132 u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u79 Z343 79),Z3564,Z7042,(R u79 Z343 79)⟩,⟨(R u88 Z1165 88),Z4674,(R Z7767 u98 98),(R u88 Z1165 88)⟩,⟨Z1977,(R Z5443 u96 96),Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R Z6412 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z577,Z3827,Z7216,Z577⟩,⟨Z1325,(R Z4854 u96 96),Z1325,Z1325⟩,⟨(R u36 Z2259 36),(R Z5677 u38 38),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨(R u63 Z3025 63),Z6590,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4074 u76 76),Z7347,(R u15 Z732 15)⟩,⟨(R (R Z1442 u84 84) u96 96),(R (R Z5006 u76 76) u96 96),(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨Z2477,Z5855,Z2477,Z2477⟩,⟨Z3201,Z6752,Z3201,Z3201⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u63 Z3233 63),Z6782,(R u65 Z26 65)⟩,⟨(R u15 Z759 15),(R Z4146 u96 96),Z7392,(R u15 Z759 15)⟩,⟨Z1494,(R Z5051 u76 76),Z1494,Z1494⟩,⟨(R u113 Z2532 113),Z5958,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3415,Z6901,(R u1 Z201 1)⟩,⟨(R Z996 u24 24),(R Z4472 u96 96),(R Z7650 u98 98),(R Z996 u24 24)⟩,⟨(R u36 Z1821 36),(R Z5232 u84 84),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u49 Z2707 49),Z6198,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z421 1),Z3632,(R Z7097 u98 98),(R u1 Z421 1)⟩,⟨Z1265,(R Z4733 u76 76),Z1265,Z1265⟩,⟨(R u40 Z2050 40),(R Z5540 u96 96),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2912,(R Z6476 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z656 79),Z3873,(R Z7248 u98 98),(R u79 Z656 79)⟩,⟨Z1355,Z4896,Z1355,Z1355⟩,⟨Z2343,(R Z5738 u96 96),Z2343,Z2343⟩,⟨Z3095,(R Z6676 u108 108),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u127 Z3255 127),Z6818,(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4210 u84 84) u96 96),Z7442,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1521 u22 22),Z5102,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u49 Z2549 49),Z6016,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3464,(R Z6941 u108 108),(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4536 u96 96),Z7702,(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u40 (R u36 Z1837 36) 40),(R (R Z5264 u84 84) u96 96),(R u40 (R u36 Z1837 36) 40),(R u40 (R u36 Z1837 36) 40)⟩,⟨(R Z2775 u22 22),Z6248,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z471,Z3719,(R Z7134 u98 98),Z471⟩,⟨Z1294,Z4756,Z1294,Z1294⟩,⟨(R u106 Z2181 106),Z5582,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z2961,(R Z6536 u98 98),Z2961,Z2961⟩⟩,⟨⟨Z695,Z3923,Z7292,Z695⟩,⟨Z1390,(R (R Z4925 u76 76) u84 84),Z1390,Z1390⟩,⟨(R u106 Z2381 106),(R Z5794 u38 38),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3124,Z6714,Z3124,Z3124⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u63 Z3273 63),Z6838,(R u1 Z104 1)⟩,⟨(R u86 Z908 86),(R Z4328 u96 96),(R Z7578 u98 98),(R u86 Z908 86)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5136,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),Z6098,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z309 15),Z3524,(R (R Z6996 u98 98) u108 108),(R u15 Z309 15)⟩,⟨Z1141,(R Z4608 u38 38),(R Z7740 u98 98),Z1141⟩,⟨Z1920,(R Z5303 u84 84),Z1920,Z1920⟩,⟨(R u86 Z2798 86),(R Z6310 u98 98),(R u86 Z2798 86),(R u86 Z2798 86)⟩⟩,⟨⟨(R u15 Z519 15),Z3769,Z7182,(R u15 Z519 15)⟩,⟨Z1311,Z4818,Z1311,Z1311⟩,⟨Z2235,Z5628,Z2235,Z2235⟩,⟨Z3004,(R Z6562 u98 98),Z3004,Z3004⟩⟩,⟨⟨Z717,Z4018,Z7329,Z717⟩,⟨Z1407,(R Z4977 u76 76),Z1407,Z1407⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5823,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3175,Z6735,Z3175,Z3175⟩⟩⟩,⟨⟨⟨Z153,Z3325,(R Z6874 u108 108),Z153⟩,⟨(R Z966 u84 84),Z4406,(R Z7626 u108 108),(R Z966 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5169,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2664 36),(R Z6150 u108 108),(R u36 Z2664 36),(R u36 Z2664 36)⟩⟩,⟨⟨Z354,Z3585,Z7051,Z354⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4686,(R Z7789 u108 108),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2016,(R Z5463 u96 96),Z2016,Z2016⟩,⟨(R u127 Z2847 127),(R Z6430 u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z586,Z3832,Z7225,Z586⟩,⟨Z1329,(R Z4858 u96 96),Z1329,Z1329⟩,⟨Z2295,Z5696,Z2295,Z2295⟩,⟨(R u127 Z3045 127),Z6600,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z738 15),(R (R Z4088 u38 38) u76 76),Z7351,(R u15 Z738 15)⟩,⟨Z1447,(R (R Z5011 u76 76) u96 96),Z1447,Z1447⟩,⟨(R Z2504 u104 104),Z5860,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3213,(R Z6759 u108 108),Z3213,Z3213⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36371 ok36371)
