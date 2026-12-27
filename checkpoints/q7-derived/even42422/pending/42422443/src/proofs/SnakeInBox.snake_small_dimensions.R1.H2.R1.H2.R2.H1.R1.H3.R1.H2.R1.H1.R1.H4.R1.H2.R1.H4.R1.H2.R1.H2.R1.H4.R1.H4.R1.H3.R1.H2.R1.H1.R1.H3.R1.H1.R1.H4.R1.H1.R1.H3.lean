import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s32393 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162443) (lf 111059801817096) (lf 57349)) (node (lf 6510092321) (lf 113262784872526) (lf 120958627840056) (lf 6510092321)) (node (lf 125357547602052) (lf 94563100852268) (lf 125357547602052) (lf 125357547602052)) (node (lf 9076870068535266164902) (lf 909832138022010900) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 40134925950983) (lf 3416479) (lf 127552744914956) (lf 40134925950983)) (node (lf 1044928033423917192) (lf 1135009369000722448) (lf 8117504242315940200504) (lf 1044928033423917192)) (node (lf 12249052440094493409292) (lf 6443155508) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 1657395039200723024) (lf 1004406082405629994) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10035389081661512728588) (lf 92369916067880) (lf 6936804515414115024916) (lf 10035389081661512728588)) (node (lf 64325255864371) (lf 819740899189112860) (lf 64325255864371) (lf 64325255864371)) (node (lf 14161584277) (lf 6443155528) (lf 14161584277) (lf 14161584277)) (node (lf 16846119099) (lf 882806688410271800) (lf 16846119099) (lf 16846119099))) (node (node (lf 12550627475) (lf 10939727924) (lf 7453367401470543560740) (lf 12550627475)) (node (lf 138001260109979) (lf 819747497601056808) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827023) (lf 1004418174752014344) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 990906273606893648) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1597575) (lf 3277139) (lf 8117414143935113560072) (lf 1597575)) (node (lf 95119098552453) (lf 138551552344160) (lf 114362497499206) (lf 95119098552453)) (node (lf 113263053914246) (lf 837765192095268910) (lf 113263053914246) (lf 113263053914246)) (node (lf 1080992019110461608) (lf 14966620196) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11476770955) (lf 10939170832) (lf 7453367388276404027404) (lf 11476770955)) (node (lf 8633913990596238000266) (lf 6443073552) (lf 8117504244514963456060) (lf 8633913990596238000266)) (node (lf 8781650092566125265038) (lf 100063611781174) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 12348809272) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 107213926957100) (lf 8560181044298291658772) (lf 14161436819)) (node (lf 64324987297813) (lf 85768350007324) (lf 64324987297813) (lf 64324987297813)) (node (lf 12618104422856248573974) (lf 8053850188) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980549821) (lf 891817742196850748) (lf 16980549821) (lf 16980549821))) (node (node (lf 85835946946058649289785356) (lf 927843788759089210) (lf 8560235096289913225252) (lf 85835946946058649289785356)) (node (lf 68723570860061) (lf 1080956277062434856) (lf 68723570860061) (lf 68723570860061)) (node (lf 106994141370981130044981282) (lf 12818939916) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 6936606350433440595976) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 8560280116893024223240) (lf 4630814725)) (node (lf 100616656707719) (lf 92362466721808) (lf 134155183489116) (lf 100616656707719)) (node (lf 12101532530700077023240) (lf 100063611633716) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15772246187) (lf 936838888822538276) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217805837) (lf 10939727888) (lf 90169885884436) (lf 42334217805837)) (node (lf 12684992653) (lf 6862945485923151052828) (lf 9003056050843736145988) (lf 12684992653)) (node (lf 62128917192781) (lf 1135009369001033786) (lf 62128917192781) (lf 62128917192781)) (node (lf 13724936101522781798452) (lf 14966980688) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 5838921751) (lf 837765199141748782) (lf 93469494558756) (lf 5838921751)) (node (lf 135801968320663) (lf 1134992876326617116) (lf 135801968320663) (lf 135801968320663)) (node (lf 138003407790235) (lf 860268901815189512) (lf 138003407790235) (lf 138003407790235)) (node (lf 2056415) (lf 945863686705791044) (lf 2056415) (lf 2056415))) (node (node (lf 8117414157133615939732) (lf 13087014976) (lf 8560136018197622521894) (lf 8117414157133615939732)) (node (lf 138551150198956) (lf 1134999473396383784) (lf 138551150198956) (lf 138551150198956)) (node (lf 7852597349) (lf 936825694683004940) (lf 7852597349) (lf 7852597349)) (node (lf 3162411) (lf 7453151213295266594824) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 9002749775282748817420) (lf 4764803079)) (node (lf 31338833158153) (lf 94566053412880) (lf 8117414170323392626744) (lf 31338833158153)) (node (lf 1053955576127045770) (lf 5100863540) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584210991) (lf 882796792805621798) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 981874339434151964) (lf 101165002326036) (lf 5301739535)) (node (lf 1466419) (lf 774704904257503260) (lf 9003002015344788996178) (lf 1466419)) (node (lf 50033618214931) (lf 113256140750912) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259515448) (lf 882810542271004722) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1515669) (lf 102265520603188) (lf 7305712384087305895972) (lf 1515669)) (node (lf 66524816023593) (lf 783718702192640040) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725718491165) (lf 1004403881100640264) (lf 68725718491165) (lf 68725718491165)) (node (lf 8657969217) (lf 1044943978019749958) (lf 8657969217) (lf 8657969217))) (node (node (lf 1826977) (lf 10939727944) (lf 8560172049193664806954) (lf 1826977)) (node (lf 11806492703664705568800) (lf 1135001672419278892) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1892455) (lf 12819005460) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 9002749773083725561864) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 90119) (lf 3375437) (lf 127552476479496) (lf 90119)) (node (lf 352291) (lf 13087211606) (lf 108864268189756) (lf 352291)) (node (lf 56630687899719) (lf 94564443029548) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273269289) (lf 936830092729516052) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 9740205152082650513412) (lf 3383707) (lf 7453313345080875483148) (lf 9740205152082650513412)) (node (lf 1400875) (lf 8053587984) (lf 8560280143281303289912) (lf 1400875)) (node (lf 43435743043599) (lf 131948912312372) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194321) (lf 909832139498405930) (lf 16175194321) (lf 16175194321))) (node (node (lf 3422724115) (lf 1080956280485314600) (lf 8117396136133673811988) (lf 3422724115)) (node (lf 29140480991253) (lf 837755299040804892) (lf 29140480991253) (lf 29140480991253)) (node (lf 1810581) (lf 8053850184) (lf 1810581) (lf 1810581)) (node (lf 14020102025499227619420) (lf 1004413779926663224) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 14698373275) (lf 100066497396790) (lf 7748524313849688014884) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 837761894768394280) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12987084341976450695248) (lf 1044940126038065160) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3326221) (lf 1044950575089516626) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1597587) (lf 3490135) (lf 7674728314962298044424) (lf 1597587)) (node (lf 1026913085091496068) (lf 138551552344184) (lf 115462277578826) (lf 1026913085091496068)) (node (lf 44535120453701) (lf 95665565106222) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 1004403882979688484) (lf 1925227) (lf 1925227))) (node (node (lf 11476885643) (lf 10939269136) (lf 8117459182130410602508) (lf 11476885643)) (node (lf 24741897609229) (lf 113256140750864) (lf 9003002003250161090620) (lf 24741897609229)) (node (lf 53331750412365) (lf 100063611977782) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 14966816828) (lf 16577880243) (lf 16577880243))) (node (node (lf 1243022086335799314) (lf 94568939438124) (lf 8117504222524730900500) (lf 1243022086335799314)) (node (lf 65424633258023) (lf 85767678951452) (lf 65424633258023) (lf 65424633258023)) (node (lf 67626206978123) (lf 1080977167783559246) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056879) (lf 1004418178241675324) (lf 1056879) (lf 1056879))) (node (node (lf 103914386186389) (lf 102265521111098) (lf 97867675353126) (lf 103914386186389)) (node (lf 35738221912093) (lf 981877083783921704) (lf 35738221912093) (lf 35738221912093)) (node (lf 1876163) (lf 1004400582834143244) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 8117197971152999383048) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221568645) (lf 3162467) (lf 7231790286609372577804) (lf 13221568645)) (node (lf 6715398561535624495238) (lf 92364077334544) (lf 9002839868166017318962) (lf 6715398561535624495238)) (node (lf 58829979623499) (lf 102260353220660) (lf 58829979623499) (lf 58829979623499)) (node (lf 16980517093) (lf 1004418176631062564) (lf 16980517093) (lf 16980517093))) (node (node (lf 81000834017453136398098436) (lf 774708756574732316) (lf 7231862348601457147924) (lf 81000834017453136398098436)) (node (lf 61026049810471) (lf 7600815248872875294748) (lf 8117513257211776352326) (lf 61026049810471)) (node (lf 53331750363153) (lf 113254932742208) (lf 53331750363153) (lf 53331750363153)) (node (lf 138554908754148) (lf 14765514844) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 12282159251) (lf 95668450983982) (lf 103365099356196) (lf 12282159251)) (node (lf 9076653869361651826838) (lf 6715389554328785485864) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956933029609626) (lf 738665112055087112) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023615) (lf 1044942872669577284) (lf 2023615) (lf 2023615))) (node (node (lf 270359) (lf 13087211584) (lf 97867943788586) (lf 270359)) (node (lf 1564735) (lf 783720897457799212) (lf 1564735) (lf 1564735)) (node (lf 7852564517) (lf 990896930777956364) (lf 7852564517) (lf 7852564517)) (node (lf 3359023) (lf 9002677715489687502856) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9597689991) (lf 3309941) (lf 8560036924712169029644) (lf 9597689991)) (node (lf 101716168335525) (lf 4295393296) (lf 7453367412465659838520) (lf 101716168335525)) (node (lf 51132727140427) (lf 8053653556) (lf 51132727140427) (lf 51132727140427)) (node (lf 16175194347) (lf 936839988334166054) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 1080971123422527516) (lf 111060607123476) (lf 11745222795)) (node (lf 92487031301390908245950482) (lf 819740897712701468) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12470512453668770955282) (lf 138546787385408) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8389615675) (lf 1004413779524010034) (lf 8389615675) (lf 8389615675))) (node (node (lf 828750302433935496) (lf 4832264227) (lf 9002812838871671652388) (lf 828750302433935496)) (node (lf 1531963) (lf 92363808997416) (lf 1531963) (lf 1531963)) (node (lf 12839492372788972978204) (lf 882780300131205128) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3187075) (lf 936859779543466058) (lf 3187075) (lf 3187075))) (node (node (lf 1826971) (lf 113260637044812) (lf 103366038880306) (lf 1826971)) (node (lf 614467) (lf 819749698234925100) (lf 614467) (lf 614467)) (node (lf 7047274535) (lf 801722103908155412) (lf 7047274535) (lf 7047274535)) (node (lf 3473729) (lf 7674593206973476683784) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3440975) (lf 7231952413996934955016) (lf 1106053)) (node (lf 1400995) (lf 1080983768276009050) (lf 127555966140476) (lf 1400995)) (node (lf 56630687883271) (lf 981879282807177260) (lf 56630687883271) (lf 56630687883271)) (node (lf 62129453998121) (lf 1004423673115541524) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 92368171745412) (lf 13086654499) (lf 8560117989505461846028) (lf 92368171745412)) (node (lf 96218878664843) (lf 119852807815184) (lf 7674728343549600366652) (lf 96218878664843)) (node (lf 100949364644899552838074382) (lf 138546787582004) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153054011731804368) (lf 1044940128319766570) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5570256915) (lf 1135014319756378152) (lf 9002857866071852417044) (lf 5570256915)) (node (lf 33538930286613) (lf 85766739329052) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443482309) (lf 1135020364117164108) (lf 16443482309) (lf 16443482309)) (node (lf 14020102025498824769596) (lf 945860937456959544) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 18143888187405) (lf 1080963977066709046) (lf 8117477209723059650596) (lf 18143888187405)) (node (lf 35738222026797) (lf 92364077531176) (lf 35738222026797) (lf 35738222026797)) (node (lf 12987084341976450596896) (lf 860268902083624972) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3490065) (lf 1044956072647655516) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409359877) (lf 3473755) (lf 8117459179931387346952) (lf 1409359877)) (node (lf 56627600613383) (lf 837755296490422288) (lf 115462680232016) (lf 56627600613383)) (node (lf 44535120453641) (lf 981880382318805038) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958123) (lf 1004410480049553444) (lf 1958123) (lf 1958123))) (node (node (lf 24740152582155) (lf 13086851088) (lf 7748569336651822268428) (lf 24740152582155)) (node (lf 103915460059301) (lf 1135026961187029008) (lf 9002902928456405270596) (lf 103915460059301)) (node (lf 62127843434569) (lf 1080966172667019322) (lf 62127843434569) (lf 62127843434569)) (node (lf 9224480056519836713138) (lf 13289119814) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 107213927219244) (lf 9003001981259928535060) (lf 10537312403)) (node (lf 93696104730989123407757334) (lf 85769960652828) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 122606552866852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 115457138689183988937637950) (lf 891820491177246788) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 103914654638221) (lf 10939367488) (lf 114360350015526) (lf 103914654638221)) (node (lf 68723570810925) (lf 927833888658145320) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892547) (lf 882810539720867852) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 6124985639985762959368) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074183301) (lf 3211625) (lf 90169349013516) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 1134999473395925008) (lf 8117450195821876772914) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 1135009369000722484) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 138554573144292) (lf 1044940127917113380) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 85771370446980) (lf 89620667072540) (lf 7748371182666264117268) (lf 85771370446980)) (node (lf 131403384971431) (lf 8855193845887406506012) (lf 8560226109981379395658) (lf 131403384971431)) (node (lf 16107839694) (lf 138546787188800) (lf 16107839694) (lf 16107839694)) (node (lf 7986667575) (lf 15570108511) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237141) (lf 981891932828155950) (lf 114360215797796) (lf 1237141)) (node (lf 31339772813353) (lf 774711499985092648) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057755) (lf 1004396184519131144) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445859000902036996286) (lf 1004413780866187334) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 13086851144) (lf 108863060230186) (lf 188431)) (node (lf 516143) (lf 837764092583641132) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 1099000914021089292) (lf 15638241477) (lf 15638241477)) (node (lf 3309875) (lf 6567779555349635563528) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 101164465455116) (lf 11208351879)) (node (lf 128105521160359) (lf 6442876944) (lf 8560172056890246201400) (lf 128105521160359)) (node (lf 51132458688525) (lf 119852807847988) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943823) (lf 1044926379995160614) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892968591) (lf 1135014318951071772) (lf 127553281785876) (lf 13892968591)) (node (lf 837769598262853778) (lf 85767007666204) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 16309182611) (lf 119852807848008) (lf 16309182611) (lf 16309182611)) (node (lf 16980599027) (lf 1004418177570586674) (lf 16980599027) (lf 16980599027))) (node (node (lf 3959644179) (lf 113262784528436) (lf 8117396144929766834212) (lf 3959644179)) (node (lf 67623924949035) (lf 981877083783725096) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353181) (lf 1004411577682149384) (lf 16980353181) (lf 16980353181)) (node (lf 3285391) (lf 990902981514461258) (lf 3285391) (lf 3285391))) (node (node (lf 1564815) (lf 13087014988) (lf 127555295051826) (lf 1564815)) (node (lf 1663171) (lf 837764096744439852) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 860290892853379092) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 7305676339897124077576) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 8560117987306438590472) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 131954482479200) (lf 114362363281476) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 927836087681400876) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 1099000914557960212) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5033287691) (lf 92369915805712) (lf 8117414146134136815628) (lf 5033287691)) (node (lf 102816082649227) (lf 138546787188752) (lf 8560181066288524214332) (lf 102816082649227)) (node (lf 113813078204559) (lf 100063611715638) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896979) (lf 12819251250) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013723795) (lf 819749701120606252) (lf 8560172037099036901396) (lf 12013723795)) (node (lf 64325255864341) (lf 1080949679992602652) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426781003847) (lf 1080983764853276748) (lf 65426781003847) (lf 65426781003847)) (node (lf 17249050869) (lf 1098983324787834936) (lf 17249050869) (lf 17249050869))) (node (node (lf 33537050976269) (lf 1135014320695902262) (lf 8117504231320823922724) (lf 33537050976269)) (node (lf 33539064504349) (lf 92364077596712) (lf 33539064504349) (lf 33539064504349)) (node (lf 876647) (lf 1004392886252634124) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 6051162634893771505672) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3318163) (lf 8117504215927661133832) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 981870486713761808) (lf 120960372670546) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 100060390408244) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040943819) (lf 909832139095752740) (lf 16040943819) (lf 16040943819))) (node (node (lf 42332338626565) (lf 119859854393360) (lf 8117513225325939146764) (lf 42332338626565)) (node (lf 11611234445) (lf 6346436651858344083484) (lf 8560226106682844512324) (lf 11611234445)) (node (lf 62127843434513) (lf 1135009369000837178) (lf 62127843434513) (lf 62127843434513)) (node (lf 68727597867061) (lf 13556768842) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220741) (lf 1135001675037114412) (lf 6936723459416915230756) (lf 1220741)) (node (lf 135802102669491) (lf 85768350122012) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510733373595) (lf 134153237332063) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105567) (lf 909834883244310596) (lf 2105567) (lf 2105567))) (node (node (lf 121508719730837) (lf 10939449408) (lf 6936804525309719674918) (lf 121508719730837)) (node (lf 139100906021037) (lf 981877085797302312) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925283) (lf 909832137485139980) (lf 1925283) (lf 1925283)) (node (lf 3326245) (lf 6789068426640514777096) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1105927) (lf 3375473) (lf 7674584201973245181964) (lf 1105927)) (node (lf 57727112241189) (lf 94562832187408) (lf 9003001997752602951730) (lf 57727112241189)) (node (lf 129207314800843) (lf 6442975284) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554170441900) (lf 12819152934) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 94568470126724) (lf 89620667170844) (lf 91269397528596) (lf 94568470126724)) (node (lf 1071961176664260774) (lf 6862963500321660567580) (lf 8560280156475442823248) (lf 1071961176664260774)) (node (lf 16107839694) (lf 6443073600) (lf 16107839694) (lf 16107839694)) (node (lf 66528440393833) (lf 16376389748) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10805747849) (lf 95668451344430) (lf 134151425392676) (lf 10805747849)) (node (lf 66524279136297) (lf 9297933724652820332584) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605853) (lf 860285394489851912) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034801) (lf 945864779774967878) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319067) (lf 119859854393416) (lf 134151828045866) (lf 1319067)) (node (lf 11806208975238779568160) (lf 981879282806980652) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1876133) (lf 747678908379611156) (lf 1876133) (lf 1876133)) (node (lf 3522871) (lf 7674584199774221926408) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 111060070252556) (lf 13356032135)) (node (lf 128104447385737) (lf 100059853537296) (lf 8560181064089500958776) (lf 128104447385737)) (node (lf 51132458639373) (lf 138546787221556) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040714415) (lf 11409285162) (lf 16040714415) (lf 16040714415))) (node (node (lf 44531361882121) (lf 92363473453096) (lf 7305712375291212873748) (lf 44531361882121)) (node (lf 8929061901273685835922) (lf 1080949679992504348) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 2007251) (lf 138546787221576) (lf 2007251) (lf 2007251)) (node (lf 16846315739) (lf 1099000916571226162) (lf 16846315739) (lf 16846315739))) (node (node (lf 10537361555) (lf 10939531316) (lf 7674692301558441803812) (lf 10537361555)) (node (lf 103916399648923) (lf 6863008542915004121128) (lf 103916399648923) (lf 103916399648923)) (node (lf 778331) (lf 936823495659749384) (lf 778331) (lf 778331)) (node (lf 3178761) (lf 945870283775557712) (lf 3178761) (lf 3178761))) (node (node (lf 4362346525) (lf 138551552344140) (lf 108863999754296) (lf 4362346525)) (node (lf 11953832472922519257092) (lf 94563771875372) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16040911015) (lf 1004410478975811604) (lf 16040911015) (lf 16040911015)) (node (lf 3342661) (lf 101164197019656) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 155653) (lf 3244363) (lf 114358336749576) (lf 155653)) (node (lf 1319069) (lf 1135020368882270286) (lf 127555697705016) (lf 1319069)) (node (lf 1630279) (lf 927836086473392172) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 909808494965243924) (lf 1908841) (lf 1908841))) (node (node (lf 40133315338245) (lf 3506557) (lf 134149814779916) (lf 40133315338245)) (node (lf 8560118005452542083208) (lf 4832362512) (lf 8560226100085774745656) (lf 8560118005452542083208)) (node (lf 1695823) (lf 119853210615860) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323209296) (lf 882810541734133802) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512728584) (lf 92369916100648) (lf 7231952420594004721684) (lf 10035389081661512728584)) (node (lf 33538661834789) (lf 819740902141902876) (lf 33538661834789) (lf 33538661834789)) (node (lf 16443400341) (lf 119853210615880) (lf 16443400341) (lf 16443400341)) (node (lf 9298289549712696230074) (lf 891817741928415288) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14698111123) (lf 13087211572) (lf 8117450188125295378468) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 819747499211669544) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 70925010313297) (lf 990896930509520904) (lf 70925010313297) (lf 70925010313297)) (node (lf 3178765) (lf 1044949469739343952) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1204363) (lf 3293523) (lf 8560136001704948105224) (lf 1204363)) (node (lf 774711505958748292) (lf 131954482544752) (lf 120959567364166) (lf 774711505958748292)) (node (lf 1035941177349128326) (lf 95661807009838) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 128108541542568) (lf 860285396368900132) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 13624254603) (lf 13086654480) (lf 7674728317161321299980) (lf 13624254603)) (node (lf 8633913991695749628042) (lf 131948912148496) (lf 8560226102284798001212) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 100062001201206) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 14966784056) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 94568939356204) (lf 9002902902068126203924) (lf 7748434236364146507923)) (node (lf 1499191) (lf 85769960620060) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 138546787385420) (lf 1794139) (lf 1794139)) (node (lf 139104664395965) (lf 1004411581171810364) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280084) (lf 102265520914490) (lf 8560280132286187012132) (lf 85837127663781805736280084)) (node (lf 35738221977645) (lf 92367030386728) (lf 35738221977645) (lf 35738221977645)) (node (lf 1892581) (lf 9396019212) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 7231754255613330292744) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9463472261) (lf 3490145) (lf 6051198665889813790732) (lf 9463472261)) (node (lf 127005875314855) (lf 837761893560287248) (lf 134155988795496) (lf 127005875314855)) (node (lf 12101532530700077006856) (lf 102258876825652) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16980517099) (lf 1004417077119418404) (lf 16980517099) (lf 16980517099))) (node (node (lf 81000833945388945089052676) (lf 13087211536) (lf 6567779561946705330196) (lf 81000833945388945089052676)) (node (lf 846771849111306380) (lf 756690503600504860) (lf 7674755370644922777670) (lf 846771849111306380)) (node (lf 53331750395921) (lf 9298239979323086733370) (lf 53331750395921) (lf 53331750395921)) (node (lf 13724936103172250566708) (lf 14094426194) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1237139) (lf 95668450885678) (lf 7674611236765148987428) (lf 1237139)) (node (lf 7010591510958326464662) (lf 1080949680529866780) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 666607518017028104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056383) (lf 945863680263340100) (lf 2056383) (lf 2056383))) (node (node (lf 8117414157133615939724) (lf 131952334995520) (lf 8117450189224807006246) (lf 8117414157133615939724)) (node (lf 138551150198940) (lf 1080956277599633448) (lf 138551150198940) (lf 138551150198940)) (node (lf 7047258181) (lf 1004417075508805644) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 7674512142180183867400) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764852231) (lf 3539313) (lf 91268860657676) (lf 4764852231)) (node (lf 57728185999397) (lf 95663954444304) (lf 8560136028093227171896) (lf 57728185999397)) (node (lf 1053962173196812426) (lf 113254932742196) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7449960527) (lf 1004410480183771174) (lf 7449960527) (lf 7449960527))) (node (node (lf 3154239499) (lf 89620667432988) (lf 103364025614356) (lf 3154239499)) (node (lf 32439284441139) (lf 774704905868115996) (lf 9003056058540317540434) (lf 32439284441139)) (node (lf 12470512453668972421186) (lf 119853210615872) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13872528070710259417144) (lf 891817741525762098) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1319049) (lf 107214866432052) (lf 7674647265562168016932) (lf 1319049)) (node (lf 11511056563710617616424) (lf 819747494782468136) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 12839492374438441861196) (lf 860290892048072712) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8657838145) (lf 1044943972181205062) (lf 8657838145) (lf 8657838145))) (node (node (lf 1269911) (lf 13087211592) (lf 8560181056392919564330) (lf 1269911)) (node (lf 1597507) (lf 819749694476828716) (lf 1597507) (lf 1597507)) (node (lf 7449944167) (lf 9932890132) (lf 7449944167) (lf 7449944167)) (node (lf 3375425) (lf 91268592222216) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155655) (lf 3391821) (lf 134149546344456) (lf 155655)) (node (lf 417827) (lf 138551552344150) (lf 111063291478076) (lf 417827)) (node (lf 47833655336967) (lf 94566053642284) (lf 47833655336967) (lf 47833655336967)) (node (lf 66527500738633) (lf 1004417076045676564) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9740205152083120300036) (lf 3408255) (lf 7674674273965792755724) (lf 9740205152083120300036)) (node (lf 32438747504683) (lf 138546787123216) (lf 9003002001051137835064) (lf 32438747504683)) (node (lf 100948774286038799349235726) (lf 8053850164) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17248952553) (lf 1004413778987139114) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570207763) (lf 92369916461096) (lf 9002839851673342902292) (lf 5570207763)) (node (lf 64324987412517) (lf 8855274910680699322396) (lf 64324987412517) (lf 64324987412517)) (node (lf 2007237) (lf 138546787385416) (lf 2007237) (lf 2007237)) (node (lf 14020102025499227619388) (lf 936853738202202168) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1286173) (lf 100066497577014) (lf 8117459195324550135844) (lf 1286173)) (node (lf 9224227823600260169882) (lf 837761896110571560) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12986944728738600452128) (lf 1044909887320743944) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3375377) (lf 1044950569250971730) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3539287) (lf 8560172030501967134728) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 756690501989793808) (lf 120959835799626) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 9297996778346138517550) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449960523) (lf 1004406082002976804) (lf 7449960523) (lf 7449960523))) (node (node (lf 13624369291) (lf 13086752784) (lf 8560181039900245147660) (lf 13624369291)) (node (lf 33538124898317) (lf 1080977167783411728) (lf 9003056046445689634876) (lf 33538124898317)) (node (lf 62127843434573) (lf 102259413745722) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315731) (lf 13154902084) (lf 16846315731) (lf 16846315731))) (node (node (lf 1243022085866012676) (lf 981879287706239020) (lf 8560226080294565445652) (lf 1243022085866012676)) (node (lf 65424633159703) (lf 981870486714155036) (lf 65424633159703) (lf 65424633159703)) (node (lf 51133398212635) (lf 1135026961187078234) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056863) (lf 1044940129527726140) (lf 1056863) (lf 1056863))) (node (node (lf 103914386186381) (lf 107214866939962) (lf 101166210285606) (lf 103914386186381)) (node (lf 68723839311917) (lf 92365419806760) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876131) (lf 860288693293219852) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 8559919828922833928200) (lf 3490079) (lf 3490079)))) (node (node (node (lf 10000375941) (lf 3309923) (lf 7674512144379207122956) (lf 10000375941)) (node (lf 8486322024707362447522) (lf 927833887449874448) (lf 7674692309255023198258) (lf 8486322024707362447522)) (node (lf 50032947060747) (lf 102261024309300) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175112365) (lf 990896932388569124) (lf 16175112365) (lf 16175112365))) (node (node (lf 95118293049483) (lf 878296495806578716) (lf 7305649324896429572116) (lf 95118293049483)) (node (lf 11142328850567594852366) (lf 756690505076899868) (lf 9003002008747719229510) (lf 11142328850567594852366)) (node (lf 62127843385361) (lf 6443040832) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023543) (lf 14764728412) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 107214061273134) (lf 107763145932836) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 6862963506918730334248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 1004392885984198664) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1958111) (lf 1098986074036666436) (lf 1958111) (lf 1958111))) (node (node (lf 270351) (lf 138549404860480) (lf 101166478721066) (lf 270351)) (node (lf 532543) (lf 783720898263105580) (lf 532543) (lf 532543)) (node (lf 6778560549) (lf 1044940126306500620) (lf 6778560549) (lf 6778560549)) (node (lf 3408175) (lf 6125057697579801018376) (lf 3408175) (lf 3408175)))) (node (node (node (lf 10134560903) (lf 3342709) (lf 93467883945996) (lf 10134560903)) (node (lf 92919941079177) (lf 4832264208) (lf 7674728341350577111096) (lf 92919941079177)) (node (lf 44535388921869) (lf 138546787188788) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175194343) (lf 1004417077253636134) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 89620667629596) (lf 114359142055956) (lf 13892706443)) (node (lf 92487031319405306755432466) (lf 837755296490618908) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102158438020456222074355730) (lf 138546787582016) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8255332411) (lf 936853737799548978) (lf 8255332411) (lf 8255332411))) (node (node (lf 1269787) (lf 13086818356) (lf 6936804524210208047140) (lf 1269787)) (node (lf 33539064487979) (lf 92364077432872) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 1004410478170505224) (lf 16980353243) (lf 16980353243)) (node (lf 3195139) (lf 1004417079669555274) (lf 3195139) (lf 3195139))) (node (node (lf 1237135) (lf 113262784528460) (lf 107764085456946) (lf 1237135)) (node (lf 680003) (lf 837764092986343468) (lf 680003) (lf 680003)) (node (lf 7449927751) (lf 1004400583371014164) (lf 7449927751) (lf 7449927751)) (node (lf 3506497) (lf 8560036922513145774088) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3457359) (lf 7305739390291907379208) (lf 1138821)) (node (lf 1466531) (lf 119859854639194) (lf 134153036005436) (lf 1466531)) (node (lf 98531217821735768226848834) (lf 94564443062316) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66527500509225) (lf 1044940126843371540) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1138699) (lf 13086752803) (lf 9002839847275296391180) (lf 1138699)) (node (lf 129204361732267) (lf 6443040784) (lf 8117450201319434911804) (lf 129204361732267)) (node (lf 114912858300615) (lf 100060390490166) (lf 114912858300615) (lf 114912858300615)) (node (lf 1990771) (lf 1044928579018416170) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 783720904101576748) (lf 7305793440084505690132) (lf 5570453523)) (node (lf 64325524332597) (lf 85767007764508) (lf 64325524332597) (lf 64325524332597)) (node (lf 16443482261) (lf 119852807929932) (lf 16443482261) (lf 16443482261)) (node (lf 16980599029) (lf 990896933730746424) (lf 16980599029) (lf 16980599029))) (node (node (lf 33537319477269) (lf 100066497855542) (lf 8560199067492894195748) (lf 33537319477269)) (node (lf 35738222026781) (lf 92365419708456) (lf 35738222026781) (lf 35738222026781)) (node (lf 843877) (lf 666609717040283660) (lf 843877) (lf 843877)) (node (lf 3522833) (lf 1044956066809110620) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2483101701) (lf 3490139) (lf 8560181037701221892104) (lf 2483101701)) (node (lf 30239724199943) (lf 85766202163216) (lf 120960238452816) (lf 30239724199943)) (node (lf 57729259986953) (lf 95663954690094) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056427) (lf 891817740586237988) (lf 2056427) (lf 2056427))) (node (node (lf 42332338626571) (lf 113260637044752) (lf 8117504218126684389388) (lf 42332338626571)) (node (lf 95119232770189) (lf 131948912312336) (lf 7674755369545411149892) (lf 95119232770189)) (node (lf 44535523123217) (lf 102262634971194) (lf 44535523123217) (lf 44535523123217)) (node (lf 2007157) (lf 13288333382) (lf 2007157) (lf 2007157))) (node (node (lf 1220755) (lf 1080958479508570156) (lf 9003056024455457079316) (lf 1220755)) (node (lf 93696104730988573316399126) (lf 1134992876326453276) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584825608357357895706) (lf 122606687084582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105595) (lf 891820484734795844) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682637) (lf 13086851136) (lf 115459861659686) (lf 121506840682637)) (node (lf 68723570810909) (lf 927833890268758056) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892515) (lf 891817738975625228) (lf 1892515) (lf 1892515)) (node (lf 3227941) (lf 6272559592575707807752) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3309929) (lf 6789140486433576091660) (lf 13221666949)) (node (lf 1384489) (lf 94561490010128) (lf 9002893911361545863218) (lf 1384489)) (node (lf 99740291179273090748661770) (lf 4832362548) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1135039063198040236) (lf 1044925280483532836) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 94567463469188) (lf 107212853116956) (lf 8117306064141126238228) (lf 94567463469188)) (node (lf 131403384971407) (lf 756690507358601244) (lf 9003056054142271029322) (lf 131403384971407)) (node (lf 1712334) (lf 113254932774976) (lf 1712334) (lf 1712334)) (node (lf 16577880247) (lf 15571083368) (lf 16577880247) (lf 16577880247))) (node (node (lf 12416376969) (lf 95668451147822) (lf 115459727441956) (lf 12416376969)) (node (lf 66524279136309) (lf 8043555127638289121320) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 12818907144) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658067577) (lf 936857580520210502) (lf 8658067577) (lf 8658067577))) (node (node (lf 516119) (lf 113260637044808) (lf 114360618450986) (lf 516119)) (node (lf 1564859) (lf 94562295382060) (lf 1564859) (lf 1564859)) (node (lf 15638241445) (lf 860277698713649172) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 6789140484234552836104) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 103363488743436) (lf 13355835527)) (node (lf 128104447402121) (lf 131948911951888) (lf 9002893914660080746552) (lf 128104447402121)) (node (lf 51132727140421) (lf 6443073588) (lf 51132727140421) (lf 51132727140421)) (node (lf 16040943791) (lf 1044957720237375526) (lf 16040943791) (lf 16040943791))) (node (node (lf 927837190347636870) (lf 774711505823563816) (lf 134150351650836) (lf 927837190347636870)) (node (lf 1089973376620322978) (lf 85767678754844) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1089990970752647314) (lf 6443073608) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 990896933328093234) (lf 16980599019) (lf 16980599019))) (node (node (lf 6107127827) (lf 13086933044) (lf 8560118002699601379364) (lf 6107127827)) (node (lf 94905178124558541550665754) (lf 92365419610152) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944732) (lf 909832137216704520) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293443) (lf 1044946171204460618) (lf 3293443) (lf 3293443))) (node (node (lf 1826959) (lf 131952334995532) (lf 134152364916786) (lf 1826959)) (node (lf 1728707) (lf 9297996777246626889772) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 1004406080929234964) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 8117333079141820743688) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3162451) (lf 7231970428395444469768) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 10939727968) (lf 120959433146436) (lf 88255274378863047984037892)) (node (lf 98531217821735768159698950) (lf 981879283209945132) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132506789404841) (lf 1004393987374891044) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5033517067) (lf 94568939094032) (lf 8560136003903971360780) (lf 5033517067)) (node (lf 6862972516324592599178) (lf 113254932774928) (lf 8117477222917199183932) (lf 6862972516324592599178)) (node (lf 8781650092566125297862) (lf 1135007169977516086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8255332435) (lf 11946156082) (lf 8255332435) (lf 8255332435))) (node (node (lf 14161207443) (lf 837764099630121004) (lf 9002893894868871446548) (lf 14161207443)) (node (lf 33538661720085) (lf 85769960554524) (lf 33538661720085) (lf 33538661720085)) (node (lf 47834326425623) (lf 119854821228620) (lf 47834326425623) (lf 47834326425623)) (node (lf 17249050845) (lf 1099000916973879352) (lf 17249050845) (lf 17249050845))) (node (node (lf 51129237020685) (lf 102265520652346) (lf 8560226089090658467876) (lf 51129237020685)) (node (lf 68723570860085) (lf 927833887450136616) (lf 68723570860085) (lf 68723570860085)) (node (lf 942183) (lf 1004393985764278284) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 6124949611188743929864) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 8560226073697495678984) (lf 4630618117)) (node (lf 100617059377319) (lf 85768349646864) (lf 127557442535506) (lf 100617059377319)) (node (lf 57729796874249) (lf 100060658843700) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943787) (lf 909817291058266148) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 10939531280) (lf 8560280119092047478796) (lf 24740957921293)) (node (lf 103915460010125) (lf 6420223628153316507676) (lf 9002947964452679057476) (lf 103915460010125)) (node (lf 53331750395977) (lf 981886979388571706) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724936103172250681444) (lf 14966931530) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1237015) (lf 95668450787374) (lf 7674593222366639472676) (lf 1237015)) (node (lf 135802102669479) (lf 981870487116922908) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139035) (lf 860264503768612872) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105535) (lf 1004413780731969604) (lf 2105535) (lf 2105535))) (node (node (lf 121508719730829) (lf 119857706909760) (lf 7674674288259443916838) (lf 121508719730829)) (node (lf 139100906021021) (lf 9298140890235679752232) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990851) (lf 909804096918732812) (lf 1990851) (lf 1990851)) (node (lf 3162407) (lf 6936642379230459625480) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1006706695) (lf 3441009) (lf 7748371178268217606156) (lf 1006706695)) (node (lf 31338833174537) (lf 94563100622864) (lf 9003056040948131495986) (lf 31338833174537)) (node (lf 129206509461643) (lf 131948912050228) (lf 129206509461643) (lf 129206509461643)) (node (lf 138554573095084) (lf 1004400584578973734) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 1171471) (lf 107212853215260) (lf 8117315071340380995604) (lf 1171471)) (node (lf 1071961176664260750) (lf 774704902110019612) (lf 9003002014245277368400) (lf 1071961176664260750)) (node (lf 1966289) (lf 131948912148544) (lf 1966289) (lf 1966289)) (node (lf 70926621122665) (lf 860288695843356722) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1319061) (lf 107214061633582) (lf 6789203550022498926628) (lf 1319061)) (node (lf 35737953542185) (lf 783718697629237288) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725987057741) (lf 1004400582565707784) (lf 68725987057741) (lf 68725987057741)) (node (lf 8658034785) (lf 1004418178912763974) (lf 8658034785) (lf 8658034785))) (node (node (lf 1319063) (lf 10939531336) (lf 7305739408983605051434) (lf 1319063)) (node (lf 11806492703664705601592) (lf 94564442865708) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 1004393986301149204) (lf 16443547845) (lf 16443547845)) (node (lf 3211577) (lf 7748371176069194350600) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1122313) (lf 3219847) (lf 114358605185036) (lf 1122313)) (node (lf 128105521160329) (lf 100062001020944) (lf 7674755362948341383224) (lf 128105521160329)) (node (lf 12249052440094493458500) (lf 113256140750900) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1974385) (lf 14966669354) (lf 1974385) (lf 1974385))) (node (node (lf 44532435656717) (lf 107213658423336) (lf 7674647256766074994708) (lf 44532435656717)) (node (lf 33538930286643) (lf 85769960456220) (lf 33538930286643) (lf 33538930286643)) (node (lf 1728661) (lf 113256140750920) (lf 1728661) (lf 1728661)) (node (lf 16846315707) (lf 860290895269298232) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537361547) (lf 13087014964) (lf 8117414159328276348964) (lf 10537361547)) (node (lf 138001394393267) (lf 819747495453573160) (lf 138001394393267) (lf 138001394393267)) (node (lf 778327) (lf 1004417075240370184) (lf 778327) (lf 778327)) (node (lf 3211529) (lf 945870277333106768) (lf 3211529) (lf 3211529))) (node (node (lf 6509830173) (lf 113260637192270) (lf 111063023042616) (lf 6509830173)) (node (lf 97926681079912863791333380) (lf 94564442964012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577781959) (lf 891817739512496148) (lf 16577781959) (lf 16577781959)) (node (lf 3162439) (lf 103363220307976) (lf 3162439) (lf 3162439)))))) (node (node (node (node (node (lf 286725) (lf 3260747) (lf 115457848393736) (lf 286725)) (node (lf 303139) (lf 10939531350) (lf 134152767569976) (lf 303139)) (node (lf 47834058006599) (lf 94563771940908) (lf 47834058006599) (lf 47834058006599)) (node (lf 66527500755017) (lf 1004413777510744084) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 40134926016521) (lf 3539325) (lf 6936804511016068513804) (lf 40134926016521)) (node (lf 1044936279962468488) (lf 5100797968) (lf 9002947957855609290808) (lf 1044936279962468488)) (node (lf 44535523139655) (lf 119854821228596) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657395039200673872) (lf 882798991828877354) (lf 1657395039200673872) (lf 1657395039200673872))) (node (node (lf 10035389081661512712200) (lf 981877088682983464) (lf 7305739396888977145876) (lf 10035389081661512712200)) (node (lf 33538661834773) (lf 837755296893321244) (lf 33538661834773) (lf 33538661834773)) (node (lf 1810629) (lf 119854821228616) (lf 1810629) (lf 1810629)) (node (lf 2072701) (lf 891813887665029176) (lf 2072701) (lf 2072701))) (node (node (lf 12550627467) (lf 138549404860468) (lf 8560172045895129923620) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 837761893963087912) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555735073) (lf 990866691188293640) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244301) (lf 1099000918584492112) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335435) (lf 3342675) (lf 9002857859474782650376) (lf 1335435)) (node (lf 1026915284316102818) (lf 1135039058432458864) (lf 127556637229126) (lf 1026915284316102818)) (node (lf 126457193447558) (lf 95662612316206) (lf 126457193447558) (lf 126457193447558)) (node (lf 131957033582760) (lf 1004400584444756004) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 11476787339) (lf 100066497314832) (lf 8117450174931155845132) (lf 11476787339)) (node (lf 1417261) (lf 8053686288) (lf 9002947960054632546364) (lf 1417261)) (node (lf 1712209) (lf 100063611813942) (lf 1712209) (lf 1712209)) (node (lf 16443662515) (lf 12819333180) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 107213927055404) (lf 7674755343157132083220) (lf 1220629)) (node (lf 31339772796967) (lf 1134992876326420508) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 138546787582028) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980353213) (lf 1004413780195098684) (lf 16980353213) (lf 16980353213))) (node (node (lf 85837127663781805736280076) (lf 107214866743354) (lf 9003001990056021557284) (lf 85837127663781805736280076)) (node (lf 35738221977629) (lf 1134999473396187176) (lf 35738221977629) (lf 35738221977629)) (node (lf 1925349) (lf 14966423564) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 7305541231908302716936) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 81373255860236) (lf 10000343173)) (node (lf 100617059360903) (lf 92363272028176) (lf 6936804531906789441586) (lf 100617059360903)) (node (lf 1663051) (lf 102259413696564) (lf 1663051) (lf 1663051)) (node (lf 16175161517) (lf 945860936114782244) (lf 16175161517) (lf 16175161517))) (node (node (lf 81000834017446539126980612) (lf 138549404860432) (lf 6789140490831622602772) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 756690504137375772) (lf 8560226107782356140102) (lf 1433647)) (node (lf 62127843418129) (lf 1135009369001230394) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980549875) (lf 14093639762) (lf 16980549875) (lf 16980549875))) (node (node (lf 1237127) (lf 107214061174830) (lf 97867541135396) (lf 1237127)) (node (lf 9076653869361651925158) (lf 1134992876326813724) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8191345281055680184474) (lf 1004384089891045384) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2023663) (lf 1004418178778546244) (lf 2023663) (lf 2023663))) (node (node (lf 8117414155484147122316) (lf 131954482479168) (lf 8117459196424061763622) (lf 8117414155484147122316)) (node (lf 1135011022429847708) (lf 1134999473396580392) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 7047258149) (lf 945860934504169484) (lf 7047258149) (lf 7047258149)) (node (lf 3326251) (lf 8117233999950018412552) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764917767) (lf 3178869) (lf 6789149493632830849036) (lf 4764917767)) (node (lf 57727112224777) (lf 100059182432272) (lf 9002857885863061717048) (lf 57727112224777)) (node (lf 8634058124478159274122) (lf 6443040820) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 1004411579695415334) (lf 7449927759) (lf 7449927759))) (node (node (lf 5301723147) (lf 107212853477404) (lf 107762072190996) (lf 5301723147)) (node (lf 63225878470707) (lf 9297933718055750565916) (lf 9003056064037875679324) (lf 63225878470707)) (node (lf 12470404365078690807826) (lf 131948912312384) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2056315) (lf 1004411580500721714) (lf 2056315) (lf 2056315))) (node (node (lf 1515681) (lf 10939269172) (lf 8117369123332002562084) (lf 1515681)) (node (lf 12416639145) (lf 837761893560385576) (lf 12416639145) (lf 12416639145)) (node (lf 12839366271999406604316) (lf 1004406080123928584) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 17249050865) (lf 1098987173548294214) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269903) (lf 138549404860488) (lf 8117504234619358806058) (lf 1269903)) (node (lf 565315) (lf 819749695013699628) (lf 565315) (lf 565315)) (node (lf 7986815079) (lf 14966489108) (lf 7986815079) (lf 7986815079)) (node (lf 3408193) (lf 6789149491433807593480) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 155659) (lf 3457357) (lf 8117369107938839773192) (lf 155659)) (node (lf 1351843) (lf 119857706958938) (lf 114361826410556) (lf 1351843)) (node (lf 56630687948871) (lf 1135001672419442732) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 945860935041040404) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11342520455) (lf 3441023) (lf 7748461250260765179916) (lf 11342520455)) (node (lf 90068884532266470469812234) (lf 5100863504) (lf 7305793462074738245692) (lf 90068884532266470469812234)) (node (lf 100949364644900102929465358) (lf 138546787385396) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175145169) (lf 945860936517435434) (lf 16175145169) (lf 16175145169))) (node (node (lf 5570224147) (lf 107213658980392) (lf 7674692292762348781588) (lf 5570224147)) (node (lf 64324987412501) (lf 837755300651417628) (lf 64324987412501) (lf 64324987412501)) (node (lf 1613973) (lf 981897974504865868) (lf 1613973) (lf 1613973)) (node (lf 114852675792889672658288700) (lf 936849883938816056) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 15944730714125) (lf 981884785264377910) (lf 9002902910864219226148) (lf 15944730714125)) (node (lf 1548349) (lf 837761897721184296) (lf 1548349) (lf 1548349)) (node (lf 12987084341976450695200) (lf 1098983321566609416) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3408145) (lf 1098993770618060882) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3359067) (lf 7453376393276635529224) (lf 1089541)) (node (lf 1368103) (lf 774704900767711248) (lf 127556905664586) (lf 1368103)) (node (lf 40136939708425) (lf 1135002771931004974) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255266891) (lf 882810541331480612) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624500363) (lf 10939334672) (lf 7674755338759085572108) (lf 13624500363)) (node (lf 33538124849165) (lf 6443155472) (lf 7674737355146901635140) (lf 33538124849165)) (node (lf 44535523155985) (lf 102259682181178) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315699) (lf 13154115652) (lf 16846315699) (lf 16846315699))) (node (node (lf 10182836931262867980292) (lf 981891932693938220) (lf 9002947938064399990804) (lf 10182836931262867980292)) (node (lf 93696104730989123407855654) (lf 85768350040092) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 67626072694859) (lf 138546787582048) (lf 67626072694859) (lf 67626072694859)) (node (lf 1007735) (lf 1098983325056270396) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230797) (lf 1135009371618508858) (lf 103365233573926) (lf 121506572230797)) (node (lf 68723839311901) (lf 92367030419496) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925351) (lf 860290892316508172) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 9002641686692668473352) (lf 3522847) (lf 3522847)))) (node (node (node (lf 11074117765) (lf 3342691) (lf 8559955859918876213260) (lf 11074117765)) (node (lf 8486285992611741450374) (lf 92365419511824) (lf 9002857882564526833714) (lf 8486285992611741450374)) (node (lf 58829979639883) (lf 1080966172666970164) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980517037) (lf 990882084351082532) (lf 16980517037) (lf 16980517037))) (node (node (lf 95118293049477) (lf 783715955829489692) (lf 7453223277486374420500) (lf 95118293049477)) (node (lf 11142328850567594819598) (lf 8043537106642709839900) (lf 9003056051943247773766) (lf 11142328850567594819598)) (node (lf 62128917192721) (lf 131948912115776) (lf 62128917192721) (lf 62128917192721)) (node (lf 8121147479) (lf 14967079004) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659209) (lf 107214061355054) (lf 108862657576996) (lf 10134659209)) (node (lf 1515577) (lf 774711499179786280) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 1004393985495842824) (lf 1810525) (lf 1810525)) (node (lf 1958079) (lf 1099000917779185732) (lf 1958079) (lf 1958079))) (node (node (lf 221207) (lf 138551552344128) (lf 103365502009386) (lf 221207)) (node (lf 516155) (lf 783720899605282860) (lf 516155) (lf 516155)) (node (lf 1908965) (lf 1044912086343999500) (lf 1908965) (lf 1908965)) (node (lf 3506479) (lf 6272631650169745866760) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208302727) (lf 3252619) (lf 7674611223571009454092) (lf 11208302727)) (node (lf 128104447402149) (lf 5100699664) (lf 7748515317645549535288) (lf 128104447402149)) (node (lf 51132458688581) (lf 113254932774964) (lf 51132458688581) (lf 51132458688581)) (node (lf 16175194319) (lf 1004418176765280294) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 107212853674012) (lf 115458653700116) (lf 11745222791)) (node (lf 102816619585683) (lf 85766202359836) (lf 102816619585683) (lf 102816619585683)) (node (lf 16309248211) (lf 113254932774984) (lf 16309248211) (lf 16309248211)) (node (lf 8255266907) (lf 1004417078058942514) (lf 8255266907) (lf 8255266907))) (node (node (lf 3959660571) (lf 10939367476) (lf 7231952429390097743908) (lf 3959660571)) (node (lf 67624059232299) (lf 927833887449972776) (lf 67624059232299) (lf 67624059232299)) (node (lf 14832853149) (lf 891817738707189768) (lf 14832853149) (lf 14832853149)) (node (lf 3219847) (lf 945866978798223434) (lf 3219847) (lf 3219847))) (node (node (lf 1564823) (lf 119857706909772) (lf 114361155321906) (lf 1564823)) (node (lf 1614019) (lf 837764093791649836) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 860288693830090772) (lf 6912794663) (lf 6912794663)) (node (lf 3522881) (lf 93467615510536) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 7674674271766769500168) (lf 1204357)) (node (lf 1351717) (lf 1135026963804553306) (lf 108864805060676) (lf 1351717)) (node (lf 98530627489893313900199942) (lf 94566053675052) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820840) (lf 1044916484390510612) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 2885787659) (lf 89620666875920) (lf 7231970430594467725324) (lf 2885787659)) (node (lf 102815948431499) (lf 131948912115728) (lf 8560172059089269456956) (lf 102815948431499)) (node (lf 114912858300559) (lf 100060658925622) (lf 114912858300559) (lf 114912858300559)) (node (lf 7852679251) (lf 1098983323848310826) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 878297596391964716) (lf 7674728321559367811092) (lf 10134659219)) (node (lf 31339638464533) (lf 981870486714056732) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443285653) (lf 6443155532) (lf 16443285653) (lf 16443285653)) (node (lf 16980599005) (lf 1044940129259290680) (lf 16980599005) (lf 16980599005))) (node (node (lf 51129505521685) (lf 107214598504502) (lf 9002920925262728740900) (lf 51129505521685)) (node (lf 68723839311931) (lf 92367030321192) (lf 68723839311931) (lf 68723839311931)) (node (lf 876645) (lf 860277698176778252) (lf 876645) (lf 876645)) (node (lf 3178773) (lf 1099005865245966440) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630585349) (lf 3277149) (lf 8560199052099731406856) (lf 4630585349)) (node (lf 56628540203047) (lf 85766739034128) (lf 127557308317776) (lf 56628540203047)) (node (lf 57729796874309) (lf 837769590141796404) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925323) (lf 891802892548751396) (lf 1925323) (lf 1925323))) (node (node (lf 42333143932939) (lf 13086933008) (lf 8560226075896518934540) (lf 42333143932939)) (node (lf 11611234469) (lf 8053850128) (lf 8117477227315245695044) (lf 11611234469)) (node (lf 62128917192783) (lf 1135009369000771642) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727597867123) (lf 14966898758) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537312389) (lf 94568939716652) (lf 91270471270436) (lf 10537312389)) (node (lf 101717107957927) (lf 927827290917290012) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 122608834625599) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105591) (lf 1004411581708681284) (lf 2105591) (lf 2105591))) (node (node (lf 103914386137229) (lf 113260637044800) (lf 127554489745446) (lf 103914386137229)) (node (lf 68723570745373) (lf 92365419888680) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 891789698409218060) (lf 1990891) (lf 1990891)) (node (lf 3260709) (lf 81372987424776) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221798021) (lf 3342697) (lf 6936714439023520940044) (lf 13221798021)) (node (lf 31338833174565) (lf 837764092583575568) (lf 9002902918560800620594) (lf 31338833174565)) (node (lf 99740291233316286277107722) (lf 5100798004) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 131957100675244) (lf 1098983323445657636) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 94568470126730) (lf 819744752848519196) (lf 8560027921910960783380) (lf 94568470126730)) (node (lf 131403384938639) (lf 9297915703657241051164) (lf 8117513262709334491216) (lf 131403384938639)) (node (lf 16107839694) (lf 5771984960) (lf 16107839694) (lf 16107839694)) (node (lf 16577781943) (lf 16376127604) (lf 16577781943) (lf 16577781943))) (node (node (lf 1237129) (lf 107214061436974) (lf 120957285662756) (lf 1237129)) (node (lf 35737953558569) (lf 774711501327269928) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605901) (lf 9127583752) (lf 68725718605901) (lf 68725718605901)) (node (lf 8658067553) (lf 1004417079401119814) (lf 8658067553) (lf 8658067553))) (node (node (lf 778255) (lf 113262784528456) (lf 115460130095146) (lf 778255)) (node (lf 1564855) (lf 94562832252972) (lf 1564855) (lf 1564855)) (node (lf 2007269) (lf 738671709124853780) (lf 2007269) (lf 2007269)) (node (lf 3424567) (lf 6936714436824497684488) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 107761535320076) (lf 11208417415)) (node (lf 101716168319113) (lf 8053489680) (lf 7674737348549831868472) (lf 101716168319113)) (node (lf 44535388872717) (lf 131948912148532) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911055) (lf 1099000915765919782) (lf 16040911055) (lf 16040911055))) (node (node (lf 9346855575561) (lf 92362466721827) (lf 6936777493816350752788) (lf 9346855575561)) (node (lf 1089971177395601554) (lf 981870486713958428) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1810643) (lf 131948912148552) (lf 1810643) (lf 1810643)) (node (lf 16980599003) (lf 1044940128856637490) (lf 16980599003) (lf 16980599003))) (node (node (lf 6107127819) (lf 119857706909748) (lf 9002839860469435924516) (lf 6107127819)) (node (lf 94905178124558541550600218) (lf 1080956277062271016) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 909801897895477256) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 1098989372571549770) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 13087211596) (lf 103366441533496) (lf 8191210140627507527822)) (node (lf 1613893) (lf 94562832351276) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 882810540257738772) (lf 15638257831) (lf 15638257831)) (node (lf 3260741) (lf 8560054936911655288840) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1204359) (lf 3195219) (lf 7305757404690416893960) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 13087211616) (lf 127556503011396) (lf 88255274414891845003001860)) (node (lf 127007486173319) (lf 94566053838892) (lf 127007486173319) (lf 127007486173319)) (node (lf 131957033582820) (lf 12819136548) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 9597722763) (lf 107213926793232) (lf 9002857861673805905932) (lf 9597722763)) (node (lf 8633913991695816810658) (lf 5771984912) (lf 9002920938456868274236) (lf 8633913991695816810658)) (node (lf 8191291231262545068174) (lf 100060658991158) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7718199347) (lf 14966734898) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 878304193461829676) (lf 7674737328758622568468) (lf 12013756563)) (node (lf 64325524299813) (lf 1134992876326354972) (lf 64325524299813) (lf 64325524299813)) (node (lf 12618104422856248672326) (lf 1135026961187029068) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 17249050813) (lf 882810542942093372) (lf 17249050813) (lf 17249050813))) (node (node (lf 51131384569877) (lf 107214866481210) (lf 9002947946860493013028) (lf 51131384569877)) (node (lf 33539064438813) (lf 92364748685352) (lf 33539064438813) (lf 33539064438813)) (node (lf 942187) (lf 860280996711710732) (lf 942187) (lf 942187)) (node (lf 3326229) (lf 76974940848136) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 8117513223126915891208) (lf 2483200005)) (node (lf 96218610196615) (lf 1134992876326060048) (lf 134154512400466) (lf 96218610196615)) (node (lf 12101532530700077023300) (lf 100062001020980) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16846250187) (lf 1004413778584485924) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143965709) (lf 13087014928) (lf 9003001976861882023948) (lf 42333143965709)) (node (lf 12684992677) (lf 756690502795198492) (lf 8117513256112264724548) (lf 12684992677)) (node (lf 62127843418185) (lf 102261024456762) (lf 62127843418185) (lf 62127843418185)) (node (lf 13724936103172250681396) (lf 13960208464) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 5838659603) (lf 107214061076526) (lf 8117315080136474017828) (lf 5838659603)) (node (lf 135802102669463) (lf 9298140883638609985564) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003407855819) (lf 630578720997998600) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 936856481008582724) (lf 2056439) (lf 2056439))) (node (node (lf 6936696433977169445004) (lf 119859854393408) (lf 8560118003799113007142) (lf 6936696433977169445004)) (node (lf 139100905906333) (lf 1080956277062631464) (lf 139100905906333) (lf 139100905906333)) (node (lf 1990819) (lf 1004413776973873164) (lf 1990819) (lf 1990819)) (node (lf 3211559) (lf 7231790284410349322248) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 8117306059743079727116) (lf 1543577607)) (node (lf 57728185999399) (lf 981879282806915088) (lf 7231970454783723536440) (lf 57728185999399)) (node (lf 1053962173398212802) (lf 8053588020) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1957999) (lf 1004403883113906214) (lf 1957999) (lf 1957999))) (node (node (lf 1140973579) (lf 89620667269148) (lf 93468420816916) (lf 1140973579)) (node (lf 1071961176664227982) (lf 774704902646890524) (lf 9003056057440805912656) (lf 1071961176664227982)) (node (lf 1728595) (lf 8053686336) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 860290894866645042) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12416360585) (lf 1135002774548742190) (lf 6936777502612443775012) (lf 12416360585)) (node (lf 66524816023605) (lf 783718698971414568) (lf 66524816023605) (lf 66524816023605)) (node (lf 53332555702301) (lf 860288693024784392) (lf 53332555702301) (lf 53332555702301)) (node (lf 8658034753) (lf 990900782491205702) (lf 8658034753) (lf 8658034753))) (node (node (lf 1319055) (lf 13087014984) (lf 7674692304856976687146) (lf 1319055)) (node (lf 96718788228421268288241696) (lf 1080958476085526572) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16443547813) (lf 860280997248581652) (lf 16443547813) (lf 16443547813)) (node (lf 3359035) (lf 8117306057544056471560) (lf 3359035) (lf 3359035)))) (node (node (node (lf 22541129293831) (lf 3375485) (lf 115458116829196) (lf 22541129293831)) (node (lf 828755251310133384) (lf 100063611633680) (lf 8117477220718175928376) (lf 828755251310133384)) (node (lf 100344237589254090412032012) (lf 1080977167783411764) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13577380161132323209296) (lf 860285396771553322) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035172900632860393480) (lf 819747502097350696) (lf 8560090972305744085012) (lf 10035172900632860393480)) (node (lf 31339638579237) (lf 1134992876326256668) (lf 31339638579237) (lf 31339638579237)) (node (lf 14832787653) (lf 1135020364117164104) (lf 14832787653) (lf 14832787653)) (node (lf 16846250203) (lf 1004406083345154104) (lf 16846250203) (lf 16846250203))) (node (node (lf 12550643867) (lf 131952334995508) (lf 8560136017098110894116) (lf 12550643867)) (node (lf 103916399583387) (lf 819747495990444072) (lf 103916399583387) (lf 103916399583387)) (node (lf 778319) (lf 945860934235734024) (lf 778319) (lf 778319)) (node (lf 3227913) (lf 1004418179583852624) (lf 3227913) (lf 3227913))) (node (node (lf 4362346513) (lf 113262784675918) (lf 114361557975096) (lf 4362346513)) (node (lf 11953940559313576148996) (lf 94566053576748) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16577781927) (lf 891794096455729172) (lf 16577781927) (lf 16577781927)) (node (lf 3211591) (lf 107761266884616) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 548869) (lf 3342667) (lf 120955406614536) (lf 548869)) (node (lf 319523) (lf 13087014998) (lf 107764756545596) (lf 319523)) (node (lf 43435608825863) (lf 981879282807144492) (lf 43435608825863) (lf 43435608825863)) (node (lf 66527500754985) (lf 936853735786283028) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 79791760605864921497911300) (lf 3359103) (lf 7231952416195958210572) (lf 79791760605864921497911300)) (node (lf 1044936279962452104) (lf 6442975248) (lf 8117513249515194957880) (lf 1044936279962452104)) (node (lf 61028331806791) (lf 1135026961187029044) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194345) (lf 891817740988891178) (lf 16175194345) (lf 16175194345))) (node (node (lf 1204243) (lf 92369916264488) (lf 7674674278363839266836) (lf 1204243)) (node (lf 64325524299827) (lf 837755297698627612) (lf 64325524299827) (lf 64325524299827)) (node (lf 2007261) (lf 131948912312392) (lf 2007261) (lf 2007261)) (node (lf 68727329235005) (lf 1004411580903374904) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698111115) (lf 138551552344116) (lf 9002893903664964468772) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 837761894499958824) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 70925010313249) (lf 1004423672310235144) (lf 70925010313249) (lf 70925010313249)) (node (lf 3293453) (lf 990907373118521426) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597579) (lf 3424599) (lf 7305793433487435923464) (lf 1597579)) (node (lf 8412490009117514285188) (lf 1135039060579942512) (lf 114362765934666) (lf 8412490009117514285188)) (node (lf 1035941177349128326) (lf 95663954493486) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131957033566376) (lf 860288694903832612) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 13624270987) (lf 102265520603152) (lf 8560172032700990390284) (lf 13624270987)) (node (lf 33538124898341) (lf 138546787221520) (lf 8560280145480326545468) (lf 33538124898341)) (node (lf 44535523156041) (lf 1135007169977696310) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880275) (lf 12617244732) (lf 16577880275) (lf 16577880275))) (node (node (lf 1243008891726479364) (lf 927848737165393964) (lf 7748569341049868779540) (lf 1243008891726479364)) (node (lf 30239992635415) (lf 927827290380402716) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398278171) (lf 113256140816462) (lf 51133398278171) (lf 51133398278171)) (node (lf 9445872513900345000124) (lf 1004417078730031164) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 86322065875085) (lf 1080966176089964602) (lf 9003056033251550101540) (lf 86322065875085)) (node (lf 68723839311925) (lf 927833887450169384) (lf 68723839311925) (lf 68723839311925)) (node (lf 1990885) (lf 860285394758287372) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 7674476113383164837896) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074084997) (lf 3539297) (lf 6789068428839538032652) (lf 11074084997)) (node (lf 127005338427527) (lf 92363808899088) (lf 7674674294856513683506) (lf 127005338427527)) (node (lf 50033081294923) (lf 102259682132020) (lf 50033081294923) (lf 50033081294923)) (node (lf 16980467885) (lf 945846088077295652) (lf 16980467885) (lf 16980467885))) (node (node (lf 81000834017453136196747268) (lf 756694358065217564) (lf 6936714443421567451156) (lf 81000834017453136196747268)) (node (lf 25841409253391) (lf 756690504405811228) (lf 9002947965552190685254) (lf 25841409253391)) (node (lf 62128917192777) (lf 5100863552) (lf 62128917192777) (lf 62128917192777)) (node (lf 16980549861) (lf 14966997074) (lf 16980549861) (lf 16980549861))) (node (node (lf 1499287) (lf 95668450951214) (lf 101166076067876) (lf 1499287)) (node (lf 9076653869361651925142) (lf 774711498374479912) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675162) (lf 860277697908342792) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023647) (lf 1044942878508122180) (lf 2023647) (lf 2023647))) (node (node (lf 8117414157133615890572) (lf 10939727936) (lf 8560226090190170095654) (lf 8117414157133615890572)) (node (lf 138551150084252) (lf 783720896652492844) (lf 138551150084252) (lf 138551150084252)) (node (lf 7852564549) (lf 1004418175020449804) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 8559955857719852957704) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3277173) (lf 6936723446222775697420) (lf 4765048839)) (node (lf 57728185999369) (lf 102258474123280) (lf 7305793459875714990136) (lf 57728185999369)) (node (lf 44535388921925) (lf 131948912115764) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449731119) (lf 1004413778718703654) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301985295) (lf 1080953531236483100) (lf 108861583835156) (lf 5301985295)) (node (lf 63225878437907) (lf 783712102170083356) (lf 63225878437907) (lf 63225878437907)) (node (lf 12470512451469747699730) (lf 8053850176) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8389615707) (lf 909832140035276850) (lf 8389615707) (lf 8389615707))) (node (node (lf 1515657) (lf 13086752820) (lf 8560090981101837107236) (lf 1515657)) (node (lf 12416630952) (lf 92363272126504) (lf 12416630952) (lf 12416630952)) (node (lf 12839492374438441861148) (lf 882810539452432392) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3162371) (lf 1099000917913403462) (lf 3162371) (lf 3162371))) (node (node (lf 1564827) (lf 138551552344136) (lf 101167015591986) (lf 1564827)) (node (lf 581699) (lf 819749695282135084) (lf 581699) (lf 581699)) (node (lf 7047274567) (lf 860285395295158292) (lf 7047274567) (lf 7047274567)) (node (lf 3440961) (lf 6936723444023752441864) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359055) (lf 9002812823478508863496) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 119859854442586) (lf 120958896275516) (lf 1368227)) (node (lf 47834057990151) (lf 927836086473424940) (lf 47834057990151) (lf 47834057990151)) (node (lf 66528037642281) (lf 1004418175557320724) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 11342520453) (lf 3506559) (lf 8117396131735627300876) (lf 11342520453)) (node (lf 102816082665643) (lf 113254932742160) (lf 7453367414664683094076) (lf 102816082665643)) (node (lf 100949364644900102929432590) (lf 131949449314356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17248952529) (lf 1004418177033715754) (lf 17248952529) (lf 17248952529))) (node (node (lf 3422773267) (lf 1134999476013858856) (lf 8117414150532183326740) (lf 3422773267)) (node (lf 33538930286629) (lf 9297996768450533867548) (lf 33538930286629) (lf 33538930286629)) (node (lf 2007189) (lf 113256140750924) (lf 2007189) (lf 2007189)) (node (lf 14020102025499227422780) (lf 1004417078461595704) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 33537051025429) (lf 100066497658934) (lf 7674755351953225105444) (lf 33537051025429)) (node (lf 35738222026805) (lf 92363809095720) (lf 35738222026805) (lf 35738222026805)) (node (lf 106390194929471084095471648) (lf 1099000913752653832) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457297) (lf 1099000918718709842) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3391835) (lf 7674737322161552801800) (lf 872488965)) (node (lf 30239724216359) (lf 85765396856848) (lf 134153975529546) (lf 30239724216359)) (node (lf 57729796874311) (lf 95662612480046) (lf 57729796874311) (lf 57729796874311)) (node (lf 7181262891) (lf 882795693293994020) (lf 7181262891) (lf 7181262891))) (node (node (lf 1155085) (lf 10939367440) (lf 8117477196528920117260) (lf 1155085)) (node (lf 1351112876580175884) (lf 119853210615824) (lf 8560181070686570725444) (lf 1351112876580175884)) (node (lf 53331750412361) (lf 102261024358458) (lf 53331750412361) (lf 53331750412361)) (node (lf 16309182643) (lf 14966882372) (lf 16309182643) (lf 16309182643))) (node (node (lf 1243022086335799300) (lf 94568939520044) (lf 8560280123490093989908) (lf 1243022086335799300)) (node (lf 93696104730989123407855638) (lf 1080949679992700956) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961290) (lf 122605479125012) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 974959) (lf 1099000917242314812) (lf 974959) (lf 974959))) (node (node (lf 88521223348365) (lf 10939334720) (lf 107763280150566) (lf 88521223348365)) (node (lf 33538661785629) (lf 1134999473396219944) (lf 33538661785629) (lf 33538661785629)) (node (lf 1990887) (lf 1004406080392364044) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 6051198663690790535176) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221601413) (lf 3178857) (lf 6125057699778824273932) (lf 13221601413)) (node (lf 8486322021408760414342) (lf 92367030124560) (lf 7748515314347014651954) (lf 8486322021408760414342)) (node (lf 50033081278475) (lf 102262634922036) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980418733) (lf 1004423674189283364) (lf 16980418733) (lf 16980418733))) (node (node (lf 774704907278172292) (lf 878297595318222876) (lf 7674584206371291693076) (lf 774704907278172292)) (node (lf 96218744414351) (lf 756690505747988508) (lf 8117504252211544850506) (lf 96218744414351)) (node (lf 101553901350691461298487368) (lf 8053653568) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 8121147447) (lf 15570821224) (lf 8121147447) (lf 8121147447))) (node (node (lf 12416376981) (lf 981880387217866798) (lf 111061680865316) (lf 12416376981)) (node (lf 35737953558581) (lf 774711499716657192) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817037) (lf 860280996443275272) (lf 53332555817037) (lf 53332555817037)) (node (lf 1827007) (lf 909835989198389318) (lf 1827007) (lf 1827007))) (node (node (lf 221199) (lf 10939367496) (lf 107763548586026) (lf 221199)) (node (lf 516151) (lf 819749693805723692) (lf 516151) (lf 516151)) (node (lf 16443580645) (lf 1098983321835044876) (lf 16443580645) (lf 16443580645)) (node (lf 3162419) (lf 90169080578056) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3375481) (lf 97865930522636) (lf 13355786375)) (node (lf 101716168335497) (lf 113254932578320) (lf 8117450199120411656248) (lf 101716168335497)) (node (lf 42336231399437) (lf 5771984948) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194287) (lf 1004423674323501094) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706439) (lf 1134996726765027356) (lf 120956211920916) (lf 13892706439)) (node (lf 133603213631667) (lf 85766739230748) (lf 133603213631667) (lf 133603213631667)) (node (lf 14698569875) (lf 5771984968) (lf 14698569875) (lf 14698569875)) (node (lf 8255135803) (lf 945860937054306354) (lf 8255135803) (lf 8255135803))) (node (node (lf 6107144219) (lf 13086851124) (lf 7674674287159932289060) (lf 6107144219)) (node (lf 32439015923739) (lf 92364748521512) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103053766813) (lf 891787499385962504) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260675) (lf 1004418179181199434) (lf 3260675) (lf 3260675))) (node (node (lf 1826967) (lf 10939531340) (lf 120958225186866) (lf 1826967)) (node (lf 1630403) (lf 837764095133827116) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 1004403881905946644) (lf 16040927463) (lf 16040927463)) (node (lf 3547567) (lf 7231889363602151653384) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 7748461248061741924360) (lf 1335429)) (node (lf 29140078370853) (lf 131952334995552) (lf 111063828348996) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 1135001672419475500) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807456308923179341512744) (lf 1098983322371915796) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033271307) (lf 107212852920336) (lf 7674692288364302270476) (lf 5033271307)) (node (lf 129205167038635) (lf 8053653520) (lf 7674737350748855124028) (lf 129205167038635)) (node (lf 114912858267791) (lf 100062001102902) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679219) (lf 1099000916034355242) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 94568939159596) (lf 8117450179329202356244) (lf 12013707411)) (node (lf 64325255864357) (lf 85768349941788) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269451923604) (lf 119853210615884) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980598973) (lf 1044936275599810616) (lf 16980598973) (lf 16980598973))) (node (node (lf 51129505521677) (lf 1135007172595253302) (lf 7748569349845961801764) (lf 51129505521677)) (node (lf 33539064504365) (lf 1134999473396121640) (lf 33539064504365) (lf 33539064504365)) (node (lf 942181) (lf 738667311078342668) (lf 942181) (lf 942181)) (node (lf 3195157) (lf 5460866824533992112136) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1409392645) (lf 3293533) (lf 7748569334452799012872) (lf 1409392645)) (node (lf 88859811084653856798556166) (lf 85767007469584) (lf 134154378182736) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 100059853537332) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925291) (lf 1004411579561197604) (lf 1925291) (lf 1925291))) (node (node (lf 42334217674763) (lf 119857706909712) (lf 9002947933666353479692) (lf 42334217674763)) (node (lf 12684992683) (lf 138546787385360) (lf 8117504248913009967172) (lf 12684992683)) (node (lf 53331750412305) (lf 102259682246714) (lf 53331750412305) (lf 53331750412305)) (node (lf 68727597867109) (lf 13557555274) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1286293) (lf 107213927415852) (lf 6789149506826970382372) (lf 1286293)) (node (lf 101717107957911) (lf 981870486714236956) (lf 101717107957911) (lf 101717107957911)) (node (lf 138003542139083) (lf 122609103093823) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105583) (lf 909834889686761540) (lf 2105583) (lf 2105583))) (node (node (lf 121506572181645) (lf 113262784528448) (lf 134151559610406) (lf 121506572181645)) (node (lf 103916399599773) (lf 981877084186689576) (lf 103916399599773) (lf 103916399599773)) (node (lf 1925315) (lf 1004411577950584844) (lf 1925315) (lf 1925315)) (node (lf 3309861) (lf 6567707497755597504520) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7231862348606289805445) (lf 3285391) (lf 7231862344203410636812) (lf 7231862348606289805445)) (node (lf 22542605918217) (lf 94562295316496) (lf 9002947954557074407474) (lf 22542605918217)) (node (lf 99740291233317385788735498) (lf 5771886644) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 138554573144236) (lf 1099000915631702052) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 774704907278172292) (lf 837759151358033948) (lf 9002749779680795328532) (lf 774704907278172292)) (node (lf 855780147877691534) (lf 774704901304713244) (lf 8560235120479169036368) (lf 855780147877691534)) (node (lf 16107839694) (lf 119852807848000) (lf 16107839694) (lf 16107839694)) (node (lf 135805928259766) (lf 16375513183) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1515671) (lf 1080959579020197934) (lf 127554355527716) (lf 1515671)) (node (lf 66524816023607) (lf 774711502937882664) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398229021) (lf 14966390792) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658067521) (lf 945864786217418822) (lf 8658067521) (lf 8658067521))) (node (node (lf 86441664369572614215221262) (lf 13086933064) (lf 127554758180906) (lf 86441664369572614215221262)) (node (lf 1564847) (lf 94563100688428) (lf 1564847) (lf 1564847)) (node (lf 1876165) (lf 1004392886789505044) (lf 1876165) (lf 1876165)) (node (lf 3506487) (lf 7453223270889304653832) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13355901063) (lf 3539321) (lf 108861046964236) (lf 13355901063)) (node (lf 128105521160357) (lf 138546787024912) (lf 8117459206319666413624) (lf 128105521160357)) (node (lf 51132727140365) (lf 8053686324) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040911023) (lf 12819185706) (lf 16040911023) (lf 16040911023))) (node (node (lf 18143082815497) (lf 92369915904040) (lf 7231925398996240449556) (lf 18143082815497)) (node (lf 1089973376418857106) (lf 85768349843484) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1728709) (lf 8053686344) (lf 1728709) (lf 1728709)) (node (lf 16980598971) (lf 1098983324385181746) (lf 16980598971) (lf 16980598971))) (node (node (lf 6107389979) (lf 119859854393396) (lf 7453331372673524531236) (lf 6107389979)) (node (lf 103916399648939) (lf 1134999473396023336) (lf 103916399648939) (lf 103916399648939)) (node (lf 794719) (lf 1004413776705437704) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 1099000918181838922) (lf 3482023) (lf 3482023))) (node (node (lf 2214830097) (lf 138549404860492) (lf 107764488110136) (lf 2214830097)) (node (lf 42336097181701) (lf 94563100786732) (lf 42336097181701) (lf 42336097181701)) (node (lf 16040911047) (lf 882786897200971796) (lf 16040911047) (lf 16040911047)) (node (lf 3293509) (lf 97865662087176) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1335431) (lf 3227987) (lf 7674692286165279014920) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 138549404860512) (lf 134153572876356) (lf 88255274414894044026257412)) (node (lf 126457663250626) (lf 819750793317351470) (lf 126457663250626) (lf 126457663250626)) (node (lf 1080992019110461608) (lf 11006631972) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10403029131) (lf 95668450738192) (lf 7305793435686459179020) (lf 10403029131)) (node (lf 8633859947400709554314) (lf 119852807847952) (lf 7748569363040101335100) (lf 8633859947400709554314)) (node (lf 8781650092566125297806) (lf 100062001168438) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 12819300408) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 94568939257900) (lf 8117459186528457113620) (lf 14161240211)) (node (lf 64325524299797) (lf 85767007830044) (lf 64325524299797) (lf 64325524299797)) (node (lf 12618104422856248672278) (lf 131948912312396) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16980549853) (lf 1004410481660166204) (lf 16980549853) (lf 16980549853))) (node (node (lf 51131384569869) (lf 102265520750650) (lf 8117513238520078680100) (lf 51131384569869)) (node (lf 68723570860077) (lf 92365419773992) (lf 68723570860077) (lf 68723570860077)) (node (lf 876579) (lf 765688908842614796) (lf 876579) (lf 876579)) (node (lf 3391773) (lf 6789032397843495747592) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 8560235080896750436360) (lf 4630683653)) (node (lf 127005338443943) (lf 774711497837576208) (lf 127558113624156) (lf 127005338443943)) (node (lf 12101424440460528091144) (lf 1080963973643681844) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 16846250155) (lf 936853736860024868) (lf 16846250155) (lf 16846250155))) (node (node (lf 42334217707533) (lf 131952334995472) (lf 9003056020057410568204) (lf 42334217707533)) (node (lf 11611185293) (lf 6715371533333206204444) (lf 9003002007648207601732) (lf 11611185293)) (node (lf 44535388905489) (lf 1135009369000869946) (lf 44535388905489) (lf 44535388905489)) (node (lf 13724918087124272316468) (lf 13959422032) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5838659591) (lf 819750800632234030) (lf 8560036937906308562980) (lf 5838659591)) (node (lf 135801968418983) (lf 85769960816668) (lf 135801968418983) (lf 135801968418983)) (node (lf 120410684874907) (lf 1004379691844468744) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 1004417079266902084) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 10939531328) (lf 8117414160427787976742) (lf 8117288054694580748428)) (node (lf 103916332482716) (lf 92367030583336) (lf 103916332482716) (lf 103916332482716)) (node (lf 8929278100447367282850) (lf 936853735249412108) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 7305577260705321746440) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 8560027917512914272268) (lf 2617319431)) (node (lf 57727112241161) (lf 94564442800144) (lf 7674692312553558081592) (lf 57727112241161)) (node (lf 981897982089117834) (lf 138546787123252) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211023) (lf 1004406082137194534) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 107212853313564) (lf 97866467393556) (lf 3154255887)) (node (lf 8781505959233624260750) (lf 774704902915325980) (lf 8560280157574954451026) (lf 8781505959233624260750)) (node (lf 63228026216531) (lf 138546787221568) (lf 63228026216531) (lf 63228026216531)) (node (lf 13872528070710259515496) (lf 1004406082942500914) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1220745) (lf 107214597963828) (lf 7231925407792333471780) (lf 1220745)) (node (lf 66524279119913) (lf 783718699239850024) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725987057693) (lf 828737104602660872) (lf 68725987057693) (lf 68725987057693)) (node (lf 8657969249) (lf 1004423676470984774) (lf 8657969249) (lf 8657969249))) (node (node (lf 1564833) (lf 131954482479176) (lf 7305793452179133595690) (lf 1564833)) (node (lf 11806492703664705601568) (lf 94566053478444) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15369543845) (lf 765693306889125908) (lf 15369543845) (lf 15369543845)) (node (lf 3391803) (lf 8560027915313891016712) (lf 3391803) (lf 3391803)))) (node (node (node (lf 40133315338247) (lf 3391869) (lf 120955675049996) (lf 40133315338247)) (node (lf 1044936279962468516) (lf 102258876825616) (lf 7748569360841078079544) (lf 1044936279962468516)) (node (lf 12249052440094493458444) (lf 113257751363636) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1657386792662138960) (lf 860288695306485802) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 82209907356971112272592904) (lf 92369916002344) (lf 9002812830075578630164) (lf 82209907356971112272592904)) (node (lf 31339638579221) (lf 819740898383806492) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443482323) (lf 119852807929928) (lf 16443482323) (lf 16443482323)) (node (lf 16846250171) (lf 882810542673657912) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698127515) (lf 131954482479156) (lf 9002857874867945439268) (lf 14698127515)) (node (lf 138001260109995) (lf 819747496258879528) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827035) (lf 945830694914506760) (lf 1827035) (lf 1827035)) (node (lf 3293449) (lf 990906280049344592) (lf 3293449) (lf 3293449))) (node (node (lf 6509830161) (lf 1080977171206242382) (lf 115461069619256) (lf 6509830161)) (node (lf 11953940561512599404548) (lf 1135001672419377196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15503777959) (lf 1004411578487455764) (lf 15503777959) (lf 15503777959)) (node (lf 3424585) (lf 108860778528776) (lf 3424585) (lf 3424585)))))))
set_option maxRecDepth 524288 in
private def p32393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9261078248884b0fbc212434387aa0d0a1a3c3d5068d0be610982f885e7084c17942f784260bda151c2110545108e1f78422883f0fbc20f442187de1082230c3f108c1118e1f884628a9715fc2a545478afe151a2a2c57f0a8915262bf8548a5f70fc497d442787de109aa09c5d927a94ec610893b0a82317749bf539d841a4e720e3c213038d503e0279312a81b02f463b540b82120ba49c1812ca81300fc1fe5407825a50169c683fca807042c5f854018b5e1b229ffc7d71053211441447d590e61f529fec28f07054fee0be81bca7f3092412580110b4608a29fbc6bf07fa4fd63fb8868a7e704245f853f18f3621a29f7c6430c9216fa9f6c1872655109e03c85ff084d4fae07680e900550ff61f283fca7d315dc3b1858ca7cf43bc907819920fd4f9637a856f0e4d4f8e2e686228f4b1fbc3d253d784024f5a9f0c6f7070916462bb8590a7bf17d431146698cd619a42df53dd87aa051c1a153db907e21c643988709f433e849ed819d033e3e5a9edcfc503323ea27d0cfbb1f42066c8104bf187ca00fc095938d07f92c365f88b1b161a0e4457153d982f6032c0de53558eca4d549e385bea7af15dc3b1858d26ba4bfa9e1c3f10c8216fa5f8d3c317fa0e4c5f853d5809a0afc06c438787a60e1a9e9c1d903c605a23e2c7e10f894f460f081ef02d14f3e9e293cd8406078c0e053cba78e4f26036824ea78f17f42fc875085d3082c17453c5840605a29e1c39d075232ca9e0c6f7070d4d563b29354a77f02249dec8530eff20e43bf53bb828e0d229dcc3ef0be6108a42cc20f0bea092a3e4c8590f914ede06f82cc87130f4c1c453b587a61bdc1c453b382fa070a9d8c641015a0a829d7c7530d721c3216ec3d705b908ae10685dd04554eb62e18618a7570b6433bc6770ce616fa1fcc3e507f14ea6104809505194e9e5468b1f017630029d2c4390b860ff295ac47708ea11ac95a53a39ff203e483851afa35e097c90e53a18412026c146539f841a0aec9c947f790721fda9cec5df00aa08a29cdc5dd0d914e66085803d06424cdc9cbd32f02551e6e41c879aa72b01341115393809a08aa9c8c5d50e421b229c7c3e508f2066c99e9351271b1fe43cec7e10f391c0e2d685af0e054c062ff93008eef19843bb538b8cc20f4406f82ca87bf1d541e5820107560f7a9c4c75707b94e1e2bb875f099a163a9c2c0cb022a01c401553838f9e1e529c0c3ef0b02109a3e7c8790f9d4dfe106805104514df609084f2865f0f3c197537b8ef61fca9bcc5d301b14d6e1e5935aa6ef0cd4980445f8146117a9bac7e326e722243e45371a182095c86c536f907a4db6440879e8de71bcc37885bea6d7154c6084227a2a246c412b900281b3083411340d581aa004c06c424d841e09329b4c0a308c14c061079300a6cf073c080449f8b0203c424f53658146118a9b1c6f909da151a9b0c5cd0c6a19529afc57704024d6c2c7935d8fd6210e4228842a6b708041f053598dde05dc1b9535787a61bfc9aac6690ea14d4e2bf83d30e021d42200c0530801071e357812105e907160e281d9038d4d46186810902594d3e2e2821ca69b086c043934b8f621dee43d877aa693018404453478dee1d429a2c26504354d0e3b487f0a683081418e82a7043d1dc63b888670d81200640088790fe1135633d84d4a67f05640a681f4a67b171c01f83fea6771a2c3438750a673042c09653378b920c8410f533583f6075c2c687a7111220ea999c3eb0d2a042c2745331825a4cbe3da879990ae1e62996c66f05b94cae37a8546a653174c112532387e219040568460800b00140019322a64f08341348222a64b08342ec822aa63b1f3c43c88648f774c743dd449f8cf2127a16dc3d705b54ba62c08679094504560d381af019607d408a820f01a200ac0d381af25d14bf610992fca6471a5c17453218b02127a3dfc14503e91dd63ba87bea63f1cc4341888710b3222442c47fb90f220023b4c7690ff54c7643c884e901b217c40647c190f21f02410c7711041001e00380012637179c20b48518c321db63b68850a63318642cd86ba8ffb1db43fe531787da177c20047bd90f61ef298ac2bd20e54c4e1f685d108010b5e1eb82d6a62321e43dd530f87da1002986c20d04554c2e2f48618a61304143c7c8410cb7217c3c746578cb6169432b4149829605240154145828a050c01553078dea05fc2a3530581be040a981c5cd0d214c0603c824ea5ff0f2c1ef477790821ddc42e86809933045c17a4b8399320d741a7835b1705326697f8c9906a22e5297fc35306be2dea97ec1170d4a0bd293ed2fd24de11bc93e52fd88e211e493452fb82f605fc23152f9a5f24bec923830725094bee18982fb24ad4be6925925f06024a9210dc2050435491610785af05de09428add15b248a4be48bf82fd2499456e8ad831305f60c3c8b452f5a5ea0c4c1879158a5f30c0418b915ca493452418591e8a48b49148add249060e0c748ad5249a2ea0c0c92452f5a28e0c749025245a2d649141859264a5e74bcc97792f525ef33cc2668a8ca5eb131c2588d0ea5e74bcc68f8aa3099233d2979d2f1152b341c2618a94a5e312ec25f84a715514bbe25e84c1095633ea976c73b0e724bae03892e980ea07d2017d2e925d600bc0199042a5d74ba47d780391f2d4ba60188037007a3e62973c20107b9) (ReplayFast.packedGroup 6 0x52fe01d80c6a97b07f462e54bba97611e42389216a977486c237922a8dff1bfc1c447778ebe1ddc2c853aba756070aa5cc7670f5e087aa5bc3ad0eae4bfaa5acc5d0ec207dca59c0df0cc24e22a58c65b1082162aa56cc7715f6322c2ae8a75017a07dc26d8c5d0ec6163c420865b295630a433794aca95f193464854ad83ee1d8c2c788410cb652ac614944702020ea41c980db17be51cc62754ab81be0402a54c05102d1529e2af87550b1d529699581c72781528e14794730e7e0e22a50c6e906e9527e31b829ca93b08043b18590a8cf1d5ca33549b90ae1f92a4cc1fd017e51d2a0cc75725fe1b9ca0c5497826a04c4015549585ae0b7433982a098d331a463b5493834a4db441e858aa9230874a47c7b90ff1523606f828b02024e2c9b9878aa91707ac0b454898dde111c299548782920d22a42c0e7091d520e380854aa903192c2df547f880a51f636881410a4151ee0a38346a8f3005417a547781be51d697f87c7020151c63309470a8e70a3c16d5471a8aa218c340546f8e1e1e963d2888498d312fc634546d82ee1bbc1ba5463a8c6322c1c68c5d28d71d8c1009452a8d301b41265421a842163a9b3d3670349519e97f9419a8321f92a32c5f50499518e63b8c69097e29d2a30c5d90449517e0bf8548a8bb17fc212545b8dce14caa2cc203026e06faa2bc1ff0cbe50c6a1886808d0b062438085488cff1a14394867ea8ab07e4a275453a89a51463f588430b21513e3b092fe8f8f1e443f542afa5fe0abc3e387e8a89b1d8c97f544b808e08a2a24c19b21e14dbe9b781a4a88f1d8c97f9445a6ba163aa21c64d191d51062e78622a87f2174341543da43611d483f543b8146035aa1cc1a526de163aa1bc6f50a91218e3f68862a86b1d9c3f85433808e4edaa18c8610b2150be374870e88831014220542d80d60242430c84310c150ae33782daa85319e416d54278cce0b32a12c5f30c451e4e08187930d051e8632d87a0a84720843fa45318dce14c2a10c70f283f215c41e541d8f1e040aa0dc25f22ad506642b870ea7fb1fac42193e8a7971fdc3d447c58f8a1eaa9ddc051276f174c11453ab82fe3212984c1ff098602fc984858e80d701a403581f4a74b003c3d453998b9a187a9c7c1d710954e2608086810f271e4c43153858cda12829afc5c727ed4d560238222a6a302fc63b534fa296171c8ac53418cde0b6299bc1210d5e0bda99ac8570e214c6e1079354a633012c9c253058aee4cd2973c5c12631223e1ea93ba911b0f5c9d5488b841e4f2a2c6c75b0b1922261e5935e910f0f4c9fe4881806a4e9243fc3d1276d21ee1e5938890f308149cc4873807e4e3a436c3e72635219e01e933690bf17249a04845840a4d3a41cc03f26a10866102821887c30f2c1f042cb87a20b2a146c2090519115e1f48456906707f4982458f8aee163a209c3e7082510661f3841886630f3c1984239840e08e211bc207046d0b361e882cc88a70fa42294333879e0cca196c3cf06590876102821c843f081410f42eb84160baa3f7c3cb25cd0f761e583dc87b70f2c1ed43d987960f621fdc3e507f50ffe1f283fe89cf0fac273441587ce105220bc3e7082d106e1f3841a89c70fac27144eb87d613aa272c3eb09c914ce2bc8532891b15f4246452f8af214ba3d3c7ef0f4d1fb63f787ec8fb31fbc3ec47938fde1e4a0ebc84503ad1e8e42287a2902b211440a47e1908a20ca3c8c8450f211ee63f087b88f131f843c447818fc21e02007c839001d20de41c88368f0f20e43c348239072208a42ec85f10b9204e42f88128f8f217c3e3482790e6209a3ffc8730ffd215e440887e905f2204417480b9102202a3efc8810fbd1eb644487ac8ee722243b9482d911220b2407c889101d1f7644487dc8fa722243e9484d90ae219a41ac8571069200e43688028f0b21b43c2481990f620623edc87b0fb5168643c85a08ecf21e43b3481b90f2206a398c88b0e61212e44787309093223439847ad910e1cc22d0c8490b411eae42685a08f53212c2d041d78f56075a3d3c7ad03ad1e7e3d481d68ee71e9c0eb400f8ee6003a3b7c76f001d1dae3b5800e8ecf1d9c00741a383f615dc2c7883d11021e7c0b681a310fe1ba4386883b11121f741868373879a0dca1bac3cd06e914c62bc85308a3b15ec28e451f8af6147a290c57b0a41122e2be848a892315f4248448f8afa123a228c3e908a111561f4845489d30fac27454178aee16322c4c5770b11162e2bb858aa7db15fc9f653e984024fa29f0c3d327c14cae2bf932aa793083c9e453c384224f0a9e0c3d327814dde2ff9376a72708349c95395841a4e529c3c1ff270d4d6e3b1935aa74318bc9d0445f87e2117a9bec6af26f94d961f89364a67b0f9499e5359879a4d62994c20d26514da61f8936888030fb420053638afe4d8a996c3d726595056027930ea60f15bc983532780a24c9a16cc3d705b10b7e1eb82de845308341144223841a088a112c20d0449128e2c084a28537084414d429f84220a7a14ec2110539150e2bf854288cb0fc4232445d87e2117264cc213193112762c0849c8937160424d44a18b0212821a2c3d506890d261ea834886970f541a5438b87a60e2a1c2c3d307090e0e1e98382849f083c127424b841e092a128c20f04a10a8610882a085e3084c17842f584260bd2279c3f309e5)) (q (ReplayFast.packedGroup 6 0xb6c16e8293047e16fa36fc6cd0dbd548e33084cb0d05534607394d0a9af07fc07094d70b215486044934b0439547e02f803501124dec1fc551d83121c042a3470d8eaa1c323e3c7c707c1546e1dc93b4aa331d542a8858eaa2f153c22384a9259d54563b19512a5db1cdc97682dc822b07fc25b8114aa2707fc264859086631b440a08330aa231b3428f540d8ac25032398c7df0e61543e912842d243954361309156aa17172c1fe540d87425032a84cff9240609948a3467d907e2104438885d0dc61cbc33e47d98fb2211aa83c1fb02de154c9b7d36f282d54163739420823f1b34370411b823e046c0fa4b3d8ab615742a78b3ca767070c9d9817b0541540e008801b01ad54061e9817d03e953fe33c80f1094153f61548e1ca9f7452483982a92399518e0a09462a9f30e44a36c28b28d953dea0f915aa89b0a2c1c886ef02ee51341ba87df0fc953d605094f38c6e0a7aa56c3bb295953c6100944c956b53c455a8d21097e3422a78ca8f154a132467b4a8f8952130c25d8a8ea9df05f49e04a7d869e29f2313c1fd27161d849b987e307c1189631285a30c4d4d9e0fb87910f464d9aa76c0bd03ee130ca75d4a729d31e3c08042478ebe07fc123413982821b440eb87d7065d04ce099813900555366a6c818305e1539e2ea86c8a9cb017c11c54e385825162a70c137038152be33c94aea9bf0b5c0f5834aa9b3071ca6c82f2a9bb1b9c3874b3fa9ba2cfc2b08d20a9bb157c2ad8b30a9b31ab42a354d7891a53564098840a99f0b8c9ac541f822e0bc2386d417283e1c32a65c4f30a2d50863aa9420a97b4fac16e54b587e60fc42a254af81e20b72a37c6a52721518e368832e902f1e9c40b5447830607d2a14c54903ca4c823d2c7a5034950360b686e928de06929d5c05f0bd24e92067c04b019d068e2af81a2a6a30a4416d4fe984760b6416b874503d60d220b8c17106e532460789428991f1e243fc4c698eda1fca53acc6914e9322e1e994ce990b507ca0b4c6998d2041263fd36d034931de100944698bb177411242ed852a0bb2627c047264930a681d8fd904b23fa25efc58f15f71e3ca5549838406070a417c82f1079260697f81a503b31e8c3f5411581c20402082ca75020a518c4c1898118ba04545ef8ec11d7a48341d483ab07222bec6488c4f02fa1bdc9da93c103b2028431b829f185219bc3b286910ea21aa42f893ee9853041408a8bdf18ba29d4a31920d07522bec1c88c4f02fa0eac64893b503b218dc05080d3005a0134021804f22a2400c90c86550b96173491a843904ca21143dfd48f07f9091e32f94b483b304145ef935120f5045653a940d1916045463b80cb019a02bc62e94bd020a260c4c087630f7e48cc2ad94af0a9e32446478c8502fe4cac9b184ef005652cc3278647057230a42df824711190456645810520f6518c9068c5d13062604a658c29022a313c1ca8c910c9a323c63b8c7f0a9a153c9d58479038a32140ec92190a024caa63fc10524664e1c2b7883b190a20b43778177291214cc63f8445093d532ea5e8777191e19340828c5d28c648346488395189e05f4a6a5443840606f2a06cafb18ba29d4a5e810528c648341d683931922313ca0680af288630a414793b503ca0b6c32e866f0cf2323c63f8761296b03849c4544394ea2bec62e9463020a48341d68c91281a02bca5a9442a81b041457d940d20f50bb6176802aa94305b4a5054c782f205ec01553aba8c615342a793aaa9430e84a5054ad82fa4ed2a51c1790262070208ad4a303ba045283fc6e9072a1c3a620c75707565262443c757072a51d21efd07f20ea11b483c4333901e123208ac17d110e0a3ca5181bd022e0b0c02893ea820b29d4a5e94ad28c6260c4c08c8b09b631743b194cb020a2f7c08a8c7706660f7c648876518820f5ca63854f190a15fc983817f0dea1524276864326d24fbc07893c72659531e1eb876528c631743b194bd13062604766920f0b1e0e444208c4f0cb605f437b93c102021c9c06d86a5265a4f1c9f74c4197be518c61494770722313c0be93b50142190c14f43df8ab60eac907433394ea2f7c08a946318ba1d8ca5e854d035a163ca23884107220eac32d8c4f19220404a5583d30dee4f043b293b501b6038461480a1265a31fc33780d30b021d4400a833f0d520bd208ad46318ba1d8ca5e8da51b4241cc1ef83911922313c3b2817d0dee4f041708c77298e15342c7883f10821f5432d81012956036c0e88c29265a19bc11687510d960cfc1998c40820b532c6459463295a136c62e876314ea52f44c194d7019a032c63b87bf295e3b24766858f111221041a6865b02020414a5580db00f630a49968115279d52be2ad94ae8f7f31743b18983130215340d681b30b1e210432d81012956036c0708c2918fe0f5c2c087bea9af532c64594ad1b4a31dca6b94c7a98e41fc2ad8c90a99729d4a6c94caa9b70a2c8e643df8ec60f7aa6cc4db295e518c05794ad29ae31dc6458c5d0ab6483c1ca8c4f04064ecaa6bc4db295e29d4a5e8c8b295a31742a69447072a313c0be94ad29ab518c10181370379534e22394d18cce1232a67c6fb070e533635487508597199c16554c7a8c641fca6381c4a9974d445ef54c980a24c321efd45107bd531e2a78c8509f64c1aa62c61929871db43d854c1a5f6128aa51c17d2945) (ReplayFast.packedGroup 6 0x38ce17d8efa9c5b09aca994503859a140c71985c50b8638b2719cf470b963942281c2cd0a0639626fdc5ad0ca1374ea9887c910fd359e33d86169abb18d49b445038a0635747168d670a06560c7198e2d1ca210acac68e2327e6143c6e94d67ab0638cc728842b2b1a388c72a8a750dba389c0b093f31ba5357628195831cfa35747b08f311eca560cac68ee314ea1b74781958702c235b46fd843927e535766ae8d669b1b04240954d5d9d9e36346ae4e138082553c10e4d8d885601041ea954906cd3576215804114ea384c6ae80611e3935766c686dd1ab9384e020958e9acf3d1c7a58e131ace561c77f8ee18dba29d273eceab1dc2140c73e95831d6139f673e842b1d9d39f635993f31cf9563ea99954984a6563a789c03d04c25482770c5031d563b847898ecf085a01840208f1d84ca5482789c04107ca140cac18f6104ca08743db87f711013bee1e9836b18893b86ac18ecf1d623aac770825304c654cc6ae81611a813b862158e7f8082563a709c265006610cc03095209c0316d43644503ab060f4cac68e7f1e6238b4770959107ce0814181830905fa3d2c78e8e131bea3bfc390958707860f046b38503036a0a9415b803300c23d046d88e011d0539fe70e83d30082565473e830306120bf470995492b323bec1e082a5056e0b0410d87b70f0e0f4c1e082a50786062c6f081b902c23c4c73f8dab08f25572accc7211df73bec0b08df0ab0f09bca9955499c2e058478c4e1384a654cc7098f9504ca3632709c3d32b0e3cac70987212a91561e1328d529cfb5634ac18ef72b0e3bd473e825304ca54cc6ac4e7d9cfa0104acc821a9cfb0f4c15295691cfa0a9ca9d8edcab3310ac3df55978fee0ff2acad58d06163a62ac9c3d506cd5646716830b1dc11856a618614aa9f1ec43b6954eab1f1efc10e4f5d9eba0872ac6c3d307aa0f5cac5c2f305e216bc00e8250ab0f0f4c1ea9586ab130f4c1ea8f4b2ac63b82ac3cee32ac63d92ac2c095018953166dc83fa9ebb00d47ae532f80c236e27c4cdb911013d7621980611c0d3d3e32080ad054536e63fc8781011136ce703821a859b175c1664d83a986185a166ce5907aa0f5c16685f504a234ee008930e859b396416683d507ae1004a0a930f002200b4024805509ee141428582491b12350469d8d471afa360c6c6825306422114085819b2661365631784529ae71d9c3d7821c89ab16b423042cd9e9e01ec26a8e592b060f4c3a681f10792077c0f383d507ae1004a0a930f0022004c00a802d00aa13dc2829585049209440df82530b5a16bc2fa82a308c60be46dc84a31ae636cc7c48cc7196e30bc64e8cf1163e33b40a0817703f2199c0738d950f9a0b326d9c1df03ce06fc7ae8f571b663e462928b2a9f1310142198d0d1f1214947c84f4f80f6135472c958303da077c0f38401282a05a42829585069a06fc6898cef1a2a33ec5948db30aa610cc7c84db39b6637ec0cd8f5c99f70f541eb885904e23a7a26ace5919f613549874e898b8a53144224e398b920c2c10e4e07a69602226eec373274136562be80e703ad1de60848309265d1356ac183d307aa0f5c0088013002a00b4029804900aa013c124825104a616b42d785e10bea0a8c17c8d9509aa3d847438dfb1c663b8c2e282a902120c2410d87b70f3604b40cd85051eb913561e983d705461de47098e071a82374c6ee85c508660184154821b0f5e1ec43b4876d082e185c24184d48ef30f4c1ea82f907ae0a8c3bc8d471a9e35641548109061208643db879b025a066c2828d828ef30f4c1ea82f907ae0a8cac284631ae611c404b8e390ef210cc2828f908ef3081403083e707a60f5417c87790ece042c08484f31ddd38e62828e4a9b971ebc3db87670f3602d40964d9587a60f5c1518dcb1b2236cc6d38d3b1b2a36e4219830900c2118442284830f5e1da44364e01812a044cac3821a8ef31de43d78087017e54a410d83090b8a3bd26b9ce011e9e3a246b98e391dce0f9c10482a9012a018418481092b0e54a26dccdcb1b2236cc6d38db91a7636546ce83e704160c24084806101362114ac3c00f0f6d33ee25281f10e9a560c2508a8f951e4bc467d84ad152556163a181e709ee14142a3558387aa0f5cac0c5ff00f20942abfc03d062a4cba9b2c63526c955f600d80d0aaf7025c3db8787018d104e2f38412aaf301bc2125577813618bc22a55758d2613a2ab9c721078955c60c58705078955be1e983d502421abc17c556d8c6a1942ab5c5d12a7955661e983d72ab155a61e983d7293d559e09593f10d7d55960f681df02d1558e35282f2aac3176415f9392aabf0e4c628555d812a031a3d9c7850f65550eaa1821caab72bb4575839515f95566050829aaaaf0124aaac5d7261d4cbe095932f1089554e0308418aa8f042caa35551807a5512aa7c42b0bce4eb2aa6c15f04f9552e2f98424aa9304dc1e15547807a1724aa2d3970439550e35f9541909a1ed2a9fc70503160f0aa9ec049261d54ee39083c0aa731e3ca895537808e54d62ee8228aa670f541eb806d049154c63308680aa5f0e9c43d43cd879a1ba43d6552daa5a314c1ca8c44aa5b0e6c1d38caaa8eb07f4a3a552ba91e086aa66c211041e0b62356c6ad2999441e8839285064245ba9a8c02b27d64d42a94c03d0431549e05e81f7034954962ed94148527))) (q (q (ReplayFast.packedGroup 6 0xbda69cc5e70866018420b4c9b866a093a610c5e929c90f263de876a846b0cd417a42339eae20920c9c5a50b46124c211801b08c1063e020821e820b008c06b40e39c3a350475580410b960414071818f1b4e36446d6937b0612042410f87af0f6e1ee43e7879b025a067411a8dc905d613fc34e8dc4831f063c0c98303061237c20c9cea5031e172c0208f950f6e1e6c6c68de0831f172c0208de71dba0c6c7ca87b70f3636740ce8df481c7172c0208c9b1ae6038c76e8f950f6e1e6c76e8de7025604bc6f3810b1dde067477b40e38b9601041f282cd07a60f241eb8d591c2e3cb469c81091f2a1ebc3db87b90f361fdc09683ff07fa062c0ce8193031e3d2c1938e451886308411980e30f4e312c42384bb0ec6163a722c18b1e960dac9cb8e949ab3378475281090d2e172c0208d591f2935ce64d85cb0082369c6c88dad26f6373c084821f0d2e35663d787b70f6a1f3c3cd884d05d620e41d086c0820b3aac70e8d41020a36846ac8c9b1ae61edc3cd804107a60b046f08f21077d35662e5804107a639146ac4df58a0e3bca6cec12d021613e47774d738b9601046fa82cc9ab30b346d38d911b560424184832504aa08743d787cf05d21a7427c8dc4820b368470e8eab0b9601046a082cd05824da464d8de11b3a35cc77981051dea059c6ac8257043a1edc3fb83ff08e611b47758e871dcd35ce16093691ae63b529d0c75d07ba3dd43704d7382120b0416686971ae6095c0b38d529def13d47794c9b9936379c1908ef6a6d30f4ca9d4f618046034a76dc5c90d2e087417487cf0f5d36760dd8d9c9ae700f42e48d73043936761e98f60930307e44c04d7387a61edc3da879b109a04b4ab886c0820b379c77b83210b9601041f282cd04b208743db87f707fa220421a8d5902ce3b6c36e810499370c2c1848e168467172c02083e5040e08bc1198d72985b1c84160936885cb044c34e84e8846b0dac6ce810907ca0f541eb819d07420e4c6e4871f193630b417282cd040e0f4c1eb8234a72f0b3410383d307ae0b941c98c23046b08d411987ab0ece18a404982a2a6f70a9415395691b394da62ea93618c6a19627cac21f054a0a9caac8e769f1b017c0444f89872a2f4a7bcc75d0dc20f847bac7ed10ed3d961d68bf29ec30b041df4f578f3a04aa7a5c3d307aa30d461b839315d13d1e29284e89c8b1c84722488783fa221a7a0c7750ff13cde2f995789afb166c1744d419a8235f470e4f318926134a741c7670f29391616083c09b630accaac4d7daac236826a0c2e11a82172c2e495889a833aac7068d411b42378476780411afa36c47228321043a1edc3cd8e831e43062c0974e8d8036034a741c3d307aa3cac1784e459b620104722954507a60f5418a8f309b6336c41664d7d9d060f541b38321008255bc129827b043a3a343db8d7d0fee0ff421b842d1ef23c847ab4e45820e3912798d5631e313a361908e8d04393c862f98d4f8b9a353a788c3d307aa558a741c3d307aa3a0a746c10b272d38361e983d5283d37d610e8db184aa3a7a6a0c3d307aa507c6a04d478dba1afa6a0cdb11bea01041f282cd04b2351c6a0805f08723e226a3c3d307aa351cab18e169a8f55bc70686951d1a059c6a34e8d80820b3412c88450f6a213435f86dd02ce37b26facdb100820f9416682592ade0f4c1ea8f21108a1edc3da879b0fee21346fa88811ada35f40b3812b1e22041c36e82f90d261afa6fac3d307aa37d4ab18dce9beb01041668259108a1edc3cd8df51d1a0f4c1ea83d701420a8c2da82f29d1b55bc1e983d51d1a3a5408586a5025a0be40c58f2b802a008c0684df580820b3412c88452ade0f4c1ea8df52ac63e326fac2cd0bd20f4c1ea810b05e61a4c3528df49e430f4c1ea83211d070bcc3528ed49beb0f9416682070f5e206c2d084e90c5e148c9b28f749b630b841e983d51b62507cac483211be936c6ab78f4107d636c416685e904b2081c1e983d507ae0bc4a0f82f3020e008c6fa86930b6a00f415188451d061ebc40d85a109d218bc29193651e6d3bee29284549dc7021c9de86169cb3179c30b4d6d821604aa6a3c317064237b267dc10b26721b042ac84e890b30f4c1eb8d888a070874a4783fa859b39641ea83d7059a140c42c826d04e633ec7558d6d008200d46a34d6d87aa0f5c42c826d1ada3872743c68d26c135b66b682fd2b1a3a626b6c5cb07aa0f5c2fa825100b2216412982732b0635b2722c10b07a60f54ab782f90d4a3e32711c1090216388cab78e449cfb0c5c10e4e33806a0ff49bd80869c5b1a3426d4d6d843a1edc3bf8d6d1aa536261618637054535b6044842d1d61353e346861c8a070b3472c85031a9e3bec1348e9e8f8b18bc3e293a09a9f083c1ea83d71a9e4fe26b1c267006a36e26a7d5831c5a3b3c7558d6d1cfa56346c48d59056a0af46a78e331ac5362673e958d2b0638b47678eab1ada362477182b5057a3a1c7198f209b133aac6c48e2d1d9e094c01a95831ada3c761fe8035265d3bee10783d507ae4fe26b6c42b087235b273ece2d0bb239f2748c5ad0cb139f673e8269261a07b40ef94a89cfb0f541eb8249002203626c4ce7d1df636247488f03856a55a277dc20f07aa0f5c13493f89b1339f47a385c71f2a560c7b08e2d1b1210b41e98f152b1a3bd47198f2b057a54ea73ec5c31d55) (ReplayFast.packedGroup 6 0x82c34b810d0db21b6c2d0862b089a212c41481390a3a147c2158065082d04e62c08d270aa62cd2088c5810bd2179c6ed84271bfd043634b86bb0e0a1c1c2ac8df3018e0a941e340f79662154c69040f59646154c68440e588e215fc2c084f71c1e14940728dff1a2634342028cf081cb160477b40c58a1a3b34aa78ed309f63abc1f285c3007611e406280e51ede3ddc34a83ff0fe203d42d08205041238f4ac18e8a81eb16042f485e71cce109c7a840e59da6170c27d8ec708f200ec77d880107fd031606284fb1d8d03162ce85991d9a553c757847900763b4c2e1857507fe1fc43fc881b0f12341469b8f7702be35dc21c80e505ca138c274800d00160434088945d0cc604e4733841901ee124407a8e33018a099413382a51c7a4c9c7844491902e123207bc4790076065c07b80c2883303e4546413988721fc498884790076097c61082370efa358c073813881cb10e423c803b0b860ffc3f887690b02039469c8f51084e399c12f951e81cb10e469b84790aea33cc33185270dda11e401d85c307fe1fd442687f90f121fc440d87690b3a154435d86d90db61eb4425883b102a039424895910a361062072c1cb01ca35442c85591902a075c2c2848c883316742cc8418ab1f138420787669aa311e401d8553096e030a682cecd2a9e3abc23c803b1da6170c1ff87f110361674317852509d2002c6828e972b06395c6a8815f1b1d35463fc87810076563a682c59d1d9a3abc23c803b1da6170c1ff87f110361494274800b0fea21346a8815f2b221afc18b8ed30afe05846b084391a0956462e183ff0ff21e0436e81611ac2563e21c8265011135460af8ecd1d5e11e476985250c5e15fc6a8843919e135466a895831a9556362c085e90bce562673184271e691df60cb80f70efa030aac3c5811cea109c7b355838bb20ad4a6455718b0217a42f38e6f084e3d7a10fc5c50072087aaa7c50f1bc9552629282e4a99f1a94a5dc11705ed52a613a944a831f172c0c7549b808e4c32a2ec57f0b023432a1fc57f0e3e15ca3bec77d010d507e03385ed082d4fe634a8f4b26714fc62c084d2a72f4f6c3714fdd8afe4ce4360818b1fb94e4e03187668f3f209c3cf538385763eea9bdc06f27014da62c0887ca68f1dc43fa4e918b463a4298bc5d7282940d66398af10aa631c2818c46f07fd40b61ff948f031d3d5e7ab87f8a01b15fc2c080ad0c8211927f9c6a505ed1c8e39185729fbb1c142b94fd780aa4c5a7e8c7290b1d3f3643886e29f83526c3854fbb8bba4e4a7d9c57f1dcd3ec62bf8581083e10842d6801b08c93ebe020952b07fd3e5623c83fe9e974fc436042cb81ce0b2a115c05104551e169c681268efb1e143be486190c21a0a398c6ef0e62533a796c1c90b213c86a1f87e89def108420f80110b464c3a779c5d926fd3b9e1f9937c9d2b1764a254ddd857a51826dbc3210439366e6db84271b35372e15e8d4f8bb25322634c57f0b02220e31a845c90fb01bc21047118eaa1c4240fc70103120e221efd4bb07bd200e82290e908de43923f0c20f041a09fa3e1c07928b91eae3b2934685d70d941a44231a7060baa0c6cc690c2d014e024805500a600b40098ee70d2a08c40c68faf021614147ee819b0f863f5c23185230f5613a23e1c0550092014c7d785051fba066c0858695005a3e543d5c8250f3a049a208c335248a0bd20c6cee70d2a00b410285c908221f0c1908dad10060b843d582a910ce1ebc3db87b50f82206c3cd884d09d24ce436086bf031a066c3a986e70e1e220c43e87e10fba377429947ab9dce1f0c43c8803005a104477387c3064208c434a85d7009e01240298013054a207c3d5879b26723c8415083770a0a3e823d5c5c910d21eaa401c02d08223b9c2e487c3064208c434a85d70092004c43c82a50552200c40fc2a50642172434a819b025a19643cd870510d21b02401c8031e420a841b482eb0f9e21943d548038a0a40323e1c05300923ed2208c053009210423d5c6c10e0a1962118c04900a608c4208c10b1f6908c677386350b6a18a434a804900aa014c016801500220fac3d58faf1f8208142e4809708221ebc4018ef5063a0c5c17b82f51f763ee41b48377066a3ecc7d882a92752086c3e287c30462003a208c5ad0c520fac40d85a10ece139c2088e949007087c15486371f651eae773881f10061724190805500923d2c31a85ad0c521a542eb802d00220fac41287ab09ce109477985e7082210342048d4f10ce087415482530c4618dc7fa4d4f8b5a1ebc6e5876719da025c338849b1a9e40d2779c0110b5a10941908635009200b48168ef31e59207e016880306423d5a401c055009218d431486951fae3e5440f88031dee3bee04b84711df53e56024805509d2149477b4f4b840a082431b8fcc9e5b14148184f218a0a3fca77bc5051fb93bd677a830b061a3eba77acfb706423f42779c0970216066c2388525025a1e543fd881b08aa3bbe2ce84e89dd71a3432885ad1a9d3b9e024900a9c8b18dc7224dad855a36b276ec12d09d2206c3ca4e95884a3efa411c8230fa11066273800b08313a1e18e82ad043d39161bb82a09c2f1c946f34df5863e066499c4df18dea150a6f3c637056e19626e2c6370ca936b618d81992662087a6cec63508c1364632084629b1b05940ab81f49ae7002c0444d598776)) (q (ReplayFast.packedGroup 6 0x17941f2810f19fe22043fc879d0c061aec086862b01ea00c459a8127021e33fc35d810d0c0618ac2f283e511021fe43ce8581102e109c2ee803103161de4a1f8e6e966b137430186bb021a18ac09295870a2e17941f2810f19fe22043fc879d0872180c35d810d0c5603d40188bf1024e0c7c0c58527057a1c941e348178bca043c67f84390c061aec086862b01ea399440b958717e20c6418f8b350a4e34be1348ddc8117561c2f280f5024a15fc2a6851707e64df40458d05861a2fc240bc5e507ca043c67f88810ff21e7430186bb021a18ac01885dd0a0e3d7c3bcc0f5024e06740cd8527273e2c8a086c58102191aee3bc9587021e33fc01985c50d7618241908317102e2cd235dc6bb1a9a1de4ac383eb021e33fc01987b70f361fdc44085e50a1a37941908d6c8ef3553c0878cff006609946828779011534160878cff04ca03d401985c52a8a0c6ca3785268f3f142c2f246bb8afe0fcc9be808b0d76043c67f826500661de235dc4fb1bc9181e1dd87268bcb1604ac440f58216042407a8d4d0d5e022a2c9c33506cd149e2c08d50865b09942e283152afe002c789410fa6d23ad207ac57f020e042c2798d4c80bb15fc34a86971a9a4df4045405b86323b8202cc5e10bd2179c02d8cff26f601646f2805d011603d40b08b3480bb17842f485e700b633fc9bd80591bca017459a8d050a1e561a02ed37b1b3501662f485e700b633fc02c85e11cca0cb4087826b289604442d3958706320c7c1868b3500ba022a196c309062a022c6bd8b34822309aca9b40f580b2180c17e82ff1bb501763a581f31cca3c8c19a82f505e600741bb82db04a1016e69a88170bce17a402e9587065a563421c803500b234cc2f285930b3615d42bf830d07fa1fc43fc87f510361e743c0884d01163ecc6a6810b09ce049c274818b02de016c30386bb0e0a15642b9957081171604697405d8bd2179c27c8d4d0a0e55c42cd8d3502c20444085832d2b1a10e401a859307fa1fc440d84e90a4e139c3fc87810f3a34cc2f28575024e062c02d860701e9016e045808903ee017402d879f0a4134d62f385e9166a3414ac386db2a9d323e97e8e5a8db701ec647432d8bce17a41968b350db6341602c8603062e0c646ed432d902e178468285e70bd20cb436dc50b2b0d0cb602c85e70bd20c8436d810e80b3179c2f4805902ce33fc40b85e70bd20cb4ac68593006234d408786090f6e1e6c6b684f71a9934d62f485e700b20cb4ac685e11a0a1b6e36d8e649093067438393f88db709a49ce460984ca0872196ce110bce17a42c985810c120cb421393f31cb63ecca018d4c865b384401f859300b2179c2f4832d2b0e18241fe87f90f721fc43e7859b0bc2399436d93f31dca1a9417a8a75003a181c127821d04d2043a36dc323066a3b9408482e88c13179c2f4860900b10cb62f385e900b20cb4304c43902ce33fa196ce11007e182408785e70bd201642f285e30b26166c2f0858127ee1b6c303832d083e3992196c03f07fa1fd442686c1069a34cc2ba8581084e09a469a88490faa4fcc772832d066a2d8a69ac2690afe1b9c5b84d338b0234d42138d328c13164c2cd86089c23205c02c46098c124fdc1fe8607292118262c9859b0c0a1824aa14e0faa8208726edc62b021d366e7328d7b84de01b464d477b8ef61e5a6b1c03d0255354679184271cbd34be77284271cb5016602c8c8f1a5d35362c08e6d084e3d6a697d54f0bd2179c59a8ee12b0d323e09293d080b301647d985e726d23d6c0af8111191e042c2f48b350b26160409587990f361fd44348d2f2b0e142cac683fd09a604e2697c5930b36351a647cc8f007a043a647c5e90bce180c3158037007e2c8cac685df282901662f485e70bc207bc3a3834700b204446978e65191e00f4018810f1ae209ac9e44d2f8bc23412647c059022207bc3a383470bce17a42f093d126d2399477293c904a609ac3bc810e80b307bc3a383470bd2179c59a85930bc2180c092862b021e098c0af8cff006608743db877f1a0a399402c843b191d01660448059050e093a682c581083d33fe2c08d71084e3532647d3f11ea92cd62c08f07084e3972591c5811b35212e0198e06905716d42d38658902f05846f2410f8b02043a3bec0a1053d1bb62bf93651d751b661328d568c5b017ca90462b818a55846d240c598d203122cfc4d11c15031606285091bc9161e2688f3e8a5313447b54491890a507a244c3ff191e031a11bc5e900be097c11b44558b8a4d12226c5c50435065e2e18196881f10e46b1420b8c6e0a820cbc3fb027310e421584351eaa4da46bd410f8bd2179c086ce1b084e38da072c2010ec64ff41f040c59da61604aa780c51c22381470c85c101ca37e401d8f950ff21e040868dff084e4da46ed8d4500be10e412f8088821b38647088df90b8200ec7ca87f10ff611c404b80af03c207a40df810d08aa18b4315859f0b3a11441f4857f0856122409c8cff0856170401d8f950fe2103c08787668273137428b410f827a04442e0803b1f2a1fcc3b687f5106a213469785750afe383c1f9937d1bd6043c09c86cd0d761afc9d687070616094c6f98ddd1bad04e628f882b104e1e9c42481970b0e1592086c1110b8200ec7ca87f5109a1fe43c487f10ed211c404b83e91a5e15d42bf85250a52383c1f9937d1bd6) (q (ReplayFast.packedGroup 6 0x17c43a8432f8d9e0cba77bc28f103d3bbe050809d05b539d613c93789cdf05fc2a34d298e8a1cfc3588668956716c42d4861c9557078c0ed81be95532aac55484b3099634a2554caab155212c45594aab8992131c2578aaa9cdb17dc2114e6b80e607d2733d2f11cce2a842598d0e9ccf13242578a9a9547399c26484c709762a8a733ce67156612f45504e67899612fc68f4e6584820d22731d5091cbf099ca864ddb81c212dc2454d9b87b24dd443f4d999cbe36646ed84331b35366672f8d99205210bc8154e5f9cc6376c72f8d9a9cc736648134e5f9bb610ec9564d9b9b364ae26edc4371bb5397672e842b08524b7272ed2cd086a4b1a72dc1090191393e72783090642495a727d12d061643ea709ce1306160c248914e13a1f20c8492a4e119c22496c19090fc9c230c2c18491329bb710e421692c49b3710ec21892ae9b33366481d842b205d366621a84292065361e13c94329af70b3412c82551e29359e16682571aa535860f481e71aa31ab417b4d4d841e0fbc2ff86f29a7f0e3c1c98af695e70e3c1c98af29a6b19c42df4d3381be1334a74938691131d8c4444d13815614e42314d05808240b267fc0a10541323e2bf9446966f05bc0fd81a4966b1d6c08f479f807a0c849fc47798d2e0ba2391c321061a389236dc42b28111b662bf855d0aa6344a30cc57f16522cdc2a78b388b270ae4069456982163d1a087c10906122fc207ac6a50d91032601e9331043902c6058850b1d5d02c602e86030b8610ac2b4879f01620324087826301ea38ac6cc80c5006e06640858311280d149e9c6812c81eb099c02e842b0b8612ac301862b007e042c07a410f819202c43cf856900ba10ac2e184ab0c06043c315803f0216164c07ac3fd0ff21e740888d6501ea34fa087c0c901621e7c2b4805d0b86180c08780c50d7636646d7852700820c3c7ae410f80ba10ac2e1803f02160ff43fc879d0f7221247158d9901eb0c4430c40c9816215a408780f50b26149c35d80f5021e02c43cf856900ba10ac2e1803f02160ff43fc879d0f72212406446bb82be37922c9c03500ba10ac2e18f1c8a4f017421585c30c0634fc6a580c5006e1efc42440f5821e1e7c2b4805d0856170c25586030c56044401f810b07fa1fe43ce8781269234fc28380f50336049a087c0b10956099c35d80b104c61e7c2b4805d0856170c3018d99018a00dc08583fd0ff21e74064c1270afe062c391810e81633a8c0b08de5007e017421585c307fa1fe43ce879f021603240588253024e059c2b485070db23774087cd990336393a064c79f1d4605846f2810b0162094c2b4805d085612ac2c9803f0b860ff43fc879d17e2049c7548199060a36a2058cea30192010402e842b0b8612ac0b08de507fa1fe43dc821d06360c24058810f1aca51bc6ad40b1819201042e1805d085605846f283fd0ff21ee410d87f10f3e042c102856907ce0184719876701623692064c56900ba10ac2e184ab0c0603246cc862b022200fc78e8d3e819312ac0648e290a4e04446b04619833204b2293c6030db60312064c05d0856170c30180c5006e0ff43fc87810192059c29340c980ba10ac02c85c30c06031401b83fd0fe61db430c86170eb21fe43c487810fe2206c3fd879f021604942b484ab03c207a42c085dd022209a411282a52692141c6c381bf033611e43bc8ac9159e032432f84b529ad212618a821c902f13447be45698ad21e7e27c8ec68ad3553c02e842b2ac215a43cf85071c9d1e7e2bf93650f3e38f22b4c57f26ca55842b4803f00ba10ac2e183fd0ff21e743f8881b021612ac13186d9102e04b40c5943f1d763b347519549021f043c74e481784c63a8c255810f166915a601f805d0856170c1fe87f30eda1fd441a87f90f721e743f8881b095601642bf86170cf64d942ea8c8f19fe205c35286c90e0a1c7c2b4831506364cbc77e810f1ac915a671e8e4f10921494236856899ff17549c88721058216d43294c8f8afe4d94085812d043a062c71e943f1c9e2124292957527212cd61848e9c96471d6ca8348499c9e06747154817902e389418d8ede902f0c241828e2a8d7704446ab45e584d60242293d3491a9512ae29384ab2a9d149e30184ab1bca18ac70d85270b8a017473a81611cba098c36e8e130a1a398a293c5271cea0c5c0b08e5c8a4f07bc3a381611cba0d2417e8c8e895701742f28e630856180c25585c307fa1fcc3b687f5109a1fe43ce85271cda016435d8e6f0a0e39d440b8321063e386c72f8ddd057a1c941298d670cad205e34a8fdc8d7701742f28e630856149c73686bb0f3f15fc292846d19e11de62928eef1df517969f885271cda1414737805d1cd6179435dcc691ccd17962bf8581090a14942348d0c8a4f017427b8e630b8610ac27b8e630afe0fcc9be8e5b0a4e13e46828e748a4f15fc08581091cda3b9c72d44ab807e01043158e1a821f09bc2c9410d89562ec207acd8700624d2202ec05d0b82561c2e1879e81170c7c424405d811613dc6a6850507da1794ac3805d021e33fc30186bb021a18ac0188125273a03d413493d081eb01542ef80f51cca39bc2938fb10f2a399c40d8f468bcb142c045452781ea049c0ce819b261a149c15d8b2281171de46a684f90ef235342c08817084e17940878cff0872180c35d810d0c56022c27a8e6e8ef3) (ReplayFast.packedGroup 6 0x57be2ea8650abdb0b8c65155eb8c1a3842af4c75d07b9579e58b8caf074233a2af2c55319ad32c6277854a96331a9417a4b0b9616316c65883991631578e3ad875d19c94e1e3ae9386a69b00cc9a65327876633aa4c5c5f7083d1f9e3ae83dd0fce21c499386e30d9a262a4b3c96713921ae44e64b0f871e0e941d38b0eabc334fc6608b090766312aaefc35d194156b62e695acabbb12bc25489d0abb727c44fe84a713b957662b085591a2d07660fc83a52b7607640d04c4d874a0e9c5a24b0b96162be41c98c4c96170e941c78b0aab9b0ad41c4539b8e9a1cfc3a587372b994de631c84609e5b1a949cd481186ba25aa247c405091e2044407882710763cb49bc4f09813e02740fa4a4b9e12292c2548a48abaf29342578a4a86f304741bc82f0abab01cc21155218d9a1014a908520aba718ec14f55d185c6518aae7c0a903e957369e3825081af069c06b4ce185ee0d2a664cce11992334c2578cc699c3338466c84a71995572e4e08cc9136557260f2838aab8f084410989bb27fa266aae2c3a314e9570e09d834aab83156c2a88c70ab7f154c0b79304a8731574a1c5495803603b4a4a55a78ada569aadecf750fdd4e5eac686cd272d537e108820f0426537aa6ac4af080a1644a6a9484ab7707e41d283dca5771c7c32c4e5d9cba4aeaadcc1ff096e1642a6bc35d29ad56dea4d8284ab6315ac9b14ad995b22b5c1c98bd0a6371d3439f874b0e8a19a498d8211042656c256cc3a5071e2b628adc6c922b556d60c2829eab6356c41a555b3874a2fd2ad8c1e307150d161078213068956be2f7861eab5b17bc30e55ab8c62195269ac6751a6956a61d98adaab4f13b47375533869e54ca49bc935126e16fa498c92f126216faacec7552b3956960bf81beab4703cc0fa55a183f628caa22c201074a5112acfc6cf264e0b8c997886f03921f4c197559d8ab61622a17c1fb285d541e0609506a85f162c41e80c126da2cda688c0a5053d33f667e84bb095e344267eccf9095233f2664c4a909763322642cc85285d566e2578c6098332e642578ba6981f300c6078c19094e304a607c4bb181d49d69419275085649aaaccc10b01914ac61d395049cbb3974960842f2561300e6048c0309523002607c4af181d56562b7945e94df29b453784a914e1564633684d28e6315e4398558d8eb61642ac4c0bd15b9561e25984bf181d3c262618f08ab0b157405e90b2a2cf384470984331de9432e0a0851e8f771eeca4a4731879e1cc27f0c75b1785384670890cb22ce469a727ce4f233a433c18691629deb3bd47f0471190ae1c4285ad0b50dba42daac1c06f0939459e186832122cd5436263950caaff157c1d69350a577397495d557583c60d2aab8c3a3269151162ae9444aa931d8ca22d4450fdd551620286cd0a41550e3af8590a197384486a4e139c26432aa99c3a5269154860e8848eaa1b18344305505895e4d22744c5e71d1153d602083fe810f01840438e5890c31d7c4308590a66b4cd43f254d7874a4d42a69c5ed083552de282850d09ee44bc08592dea94f1ee410d549180820872a44c4c90eb652227e4c0411f9152260ff859128ef1e3c07f547184060352a2ec1f9201f0eb443d4fc9aa563c1a3d9c0392b0a1ecc10d47a582de1e94a6e4ef5842a3bd47e48309201d2d4e9ac8b52a88f02f45a8543f864234120d1c755034550ce21180ed05ad46369bd80790cf239b253cca7906a629a28b0c075049d432e8c690cb061a4582a0fc0a301a5501e13a9354a7fb06241c5537b80f209323ddc0e926f508de2f482370f76185a7f0cef51fc14f260f293c905ad4fde03b8424a7b71d4c35c86e0a6fb4df45f4834f17f93d067a086daa7930df40549494a77b0df4150538787ba3f367e687e6a6fb0d4c1ae8be2a6f7028416b5379880a14829a4c20126914dd62b880d4a6a34fa49ae87eea6931d8ca2887ee810f4ef4043534583760352998c11b09e54cbe9cb8590a64f1b3c371531982161d9a983c06f27714bc69ed859090b721c442d4ee186263b827c4cf8917e74bc41d3838f17e54bc65f5839b17fd4bb605080d29d073a0c0964f8997c23e245e852dd8086034a966cb59168e0e9c5a652c780de108a962c18d07f54abe5cb83b515854ab6096800d018d1de60848778a4b72d6455c83ad1699495e00d829ea4ab0b4414e42f98b4e168c19a8c9b003a0be2899c20f26311f161f487c4a24753349a842938cee0a4a6a3c5c11a8d366e0fe8d9aa06300fc8184edb86163b6a6d6c0391b5943e62a895049ba719846e942478972091a81dc76128e140ce0fe947683470e6c0d1488baa66222a6b0c11d1ac134ce0ff8d32966f154c59b46098b8a1822424c03d109140be01d90308db7170c36d47ab87a61eaa6fac0371be93e5601d8f94a05b03b4976502b81ce534a814c17729113d1e0fe94aa8b1b15dc2c64f078b963d1a732c2731e0d052e0a58e64a04f0ea4a2a445580661152610c25f18410bae0a382ea9fbb07e4a5b4fb183f6529a440c3e51101219e10288668fdf1d8c3f74e75808e39d27afc2b929e93d76092862a9ce715fc98344ab895639ca7a3c04107f53c7678e8f47135a0e4c4774f47872a0eb446b4f1d9336272c1d088d89e2b0f041e38f1382fa0e2a682c5cb1a093c265d384b7175514d629a84629e0f173c9ef4efb8bde))))) (q (q (q (ReplayFast.packedGroup 6 0x4d161609344ad1f03a4150568d84ee4ca2b45c5f5049d1a86350869f0ea1581e13893de87c307f43ae960707c15a2637b838aad0f07f41d592fea84f039ca1355fd8b9a18723e3c6472bf9040e0fe81028f2707f407087610cbe12e43c941038f8e040ab42c4a50d213c2e3af81ff099a164277fc725037d36ae7858dab08ea3bfab41c1bf015e038ab2bc5c710721a5c7a5518dacae4634131825d22695a062fd8750acff3bec30e4cb9aa5a32e24c5c7c305ba19e44c5567d826a04c41eb93eb03ea05eca4b567b8c1a2dd2b3cc20f05bd007e00b801f012159de0fe9636973b2e745d252e383fa4bfa65cccd1071e32e2969d2d325ca149497156238eb2588ab3ac7c7020144ae0a38168a22b4454895567380e6126ab38cfff0be61872b37c60d0dc559b6b368bd517ea0e9c606566dacda314c1d58c6aacdb0e8c1d88cd0abab16bcaea566b8b4616b43294b9d973a2da2b34c09100d201bc2505657a406595c8a34b9d973a2e8c5239609171d01ce21280732641599e03780909f9b3f341f056658eba42ae10090aaacc7051c1a547cd8596534440a87cc816302c476956618b9604be0859550825304bc0018128acbf17cc310524f8216042492754498336067c871511da892420288ad11508564472af3cac3172e0e845c255e1abc2579ab2ed0810552475ab13d21d210211bc9165275a4ea589c938842924f11e7e2e4879ea89b0804a2655e38eb2578aa42c6672909495631d92548c1300cc30455a78df2569aacac6f52b294dee2ff937aa9df0eeca7754578972515aac7c3e72b1d3bae2e68eeaacb7480c8fb842b23f12dfe5bf965d2cb63372b2ec35506c23292b2dc359192959664478ca0a31b46d412a915699432df4650835906c2324a2fcc5f9231932866508355199d17be34385eeacaf09648d5565588f211cc845565388e611a490b46398c7211725f6cbf717da2b7ab28cba1173e13045cc564f80de39b2b26c5cd0ca9592e214843525315926036962ea15b11b485651dd85524772281c5cb0082140ab1ec47708f24862086d63d09820432b23d151246a09648d85635ac6a0d541b08ca896f32de41c98abe96fb2e3c5d1835716f959164319620ac873fe4901825f235559065fa8889181158fe5c78889173d3e6e7d5825d1f352d265a68b5706ae2d225bfcbad17220d5c5bf563d975612d45d3563b97262b3c1d48b54ac732e3c5a783a9158958de431944eac6b339c1ac8c96ac672e4c5c08357177d58c690191f708723fe27d2cfa508563eaa431c86328a1365604d8d94ac5b4fb46ce51bd8bae56aa3dfc18f0b9601043df5173821644fe2e38bf0a26f171c8d34feb8a0a1c9a7efc36106b22f8a7e9c2611fc53f2e89b8feb1fbe3f2c12e8fd29fd744fc13182551fd544feb169018a26f44dc133825b04c244fa89bd1bd226e097c8b951bd84ca095c8de562f8bf20932b16c2591fc94d3e9a785c90b96487aa18c6970d8144e6a0d900922723f3aa0dd431283644d2a18c26504ae46d28e0d00904c63f3a082c015020944e613282591fc53f9e34a86c09fab44e48118fd504b23f9a89cd1c122fa097c89c51c184ae09948e052159002114a7ffcfff243248547fe4fffa86248542148ffea86350c48015215886210dc90a44a9973612a45cf549383f6524a2f7c5ef2731543ea879003246a10e490c550faa1e10d421d8ffcaa1f402421b921ca5df4bbc8048fff08563ff2977d50f086610e490a513ba5de33ca80ad2832376097c80a4c29a27630a28e3d26b202a10e4941513ba38e097c132913aa38f466c12b91c6ac5758ac811901b086a407ab15d62b087610e4948562ba52a10dc95155d385a2574a1e4c10b0791515601f935ea86310b49104ccd999a50c490e84292449333690c9221085648d225ecccd097a33642638cc6897b130425e8cca9e431d847909454ac5307e4afb5627a4ea10d4217926697db0e4c1d48becac4b0e7465656238c1a1a0a977d2ef1a0d58863b083e09f93172c7e4561fa1021b7484154518ec21a02a18c42f086a4852855d45126b5339621690aa99b71d7ca184ccd99b6333425d8ce4a8a71d8ca29561d90c6513a3d9c2a90f6556d69f095b52781586e366851cac3311fc405883c998b0e3c6624cb1830632c2addc16705010886110808f050d4cd61d393352b75585e2ea80f4a4f711bc93d4f759eea54ba978c55b0b1d2a2e3ad92f116690dce53f8a8a865f0cbc0e68372a87307fca1c5615873632b2a1cc0bd28714cd62b093349eeb3dd49ed561384220834161561195160ecc534560b80ce08e253fd60b14660e8453f560f87320e6c58e4a31874a0e3c5184cb3874e0e6c659560d80860342b05c395075a28c2b04c6b90ea607f41ae952f2c0f3dd408f5605863644b2437c86f27b5580e2b08aa0ac0318c4328558d83fe5632affc2010b2157f632785beabf7215c3845477850e09fc0468250a88b1d8ca225397a8ee163a544c75b272d29f636695f494f329f453c8a8894fb29f41ae835714c929f653e8a74abf32a3c7338a8cabef1b3c1ab9386a9a7019ca6955ad8d0e56b2afac1ff0eb6132499755f3abe60e9c1d68a2eabe728f41d28a76abbb07e41d29386abb7005c01280d0aafb0044abe49ebabb657744ea84bb13d557c62158e58a20710ac8814cab873232aa642c55f1909) (ReplayFast.packedGroup 6 0xf7a404c7092e6e27323d4c4a5099a12dc4e287a1136d1c263d489c50e121294ae587a187de0fc4b9c4709936622ac4e0855b0eaa1e8438281ff0b1e20f442b89670e111ea633d87052dc11e861f883f30dd25cfa331d0f521fd17ae0ae8e108a5f0cec127448d87e20fcc0b7816d125a520c48e447f8f422cda203c897296a22e21f1c3e3143a1d7c51143e38eb21d6c50c41a587e20fcc6f84173898612b44fe40b9a39241bc1549144801f2704455973d136e26cc25683f107e607fca8b854d001e26f4a41899d017227343aa858f107a4db40b9856d11b505ce05e81a481730fcc1f8800f137a520c4ce89b328ae39cc46d89c90eb64dbc3268920801f545c2a688ab03fe5cf44db89b3095a515c070889307c6111c404847f08f602fc05980b9124219344e687552a321b9c41d883d105e203c416885702e6376c246852f0e1217ac33186950b8e1ea43fb800f080e0ff2404c809101a203c4208fd10919545eb9e89b709a622ac4d984ad004e00641f89517137a52d446d80d12b09204e2a78812a8af22acb9e89b7138a27043af9456ae7b19e4b9e573f933a1b9ca4189bcae7b0fbc1f880f109455cee1f783f10cda128ab9cc66d093552d60bf94b4ae6f009c00c864d01a54ba607892e89c1f171c7075721ae422eaab9ad301295d5cce5a68b5706ba2d1ab98c2032a01557e1d6955a961f556c587955eab4b080cad2572fa50a467418792a4a2d32a8cb2850c3a1860c7487f50c3a2d2435c18390c2a2d30c1418f9168ae5b1c6c38a8750ae57124c6ce57298d2217cc9f1572786ba4d22b92c3b727f536260de817d1b115c8eabf8ac4ae432b1cabf8bae8bf717ecabc571f8e2e3a429b7c16d0aba0e74060936eae3b0c54b304f7188f211bc7b8515f8a7a145a88dc4af1911403e8af911a8e23157c80783ad0e221f92318c6310c661d42b8dd57f1455568e78495a29bf7168c6fd552b8b9654aab8cc66f2e094de6a5793792e3138062d28e00ae334c8c16c445b81d6116aa95c0412a555c5e64484c314e554aea9583fcae2b52bc9915713876632d21fdc47500760feab88c2752a6d32c66588572ae0318dcb80570f856e53cab86c4ad17615c2e829847522dd5c2601d97078b8617a496257058eca1a423bec2b30ef95c0e39a87450d215c06105829d014a0b7222dc45b264139fe2e58e7e8a4f00fc23c852707f539b63368e6cadff18dc15c8cfeadfb0d6461b5161828e4582a02d4050251567e8f9830921e5446e88d9186ab131834acf4a59ab12296206cc5dd01b118f631e853708c55bee2498426adf316bc2d3861c8847064c249930f0022004c26a8422a49b02cc3b350f586160c7419090f4a1ff43fc184831b249943fe888830321fd5bde11d82dcacdf1b34b3741a582da0e840d247a58ab21e92aadd55b161e583c58256f587a6077c0f382bd077e3bfc1e056f38b9a1a3432856f19b62038ab77c5af0b4e188a180c30114e940a62d386509063175432a4813888e1bbc0bb90290a6620c40e5881309195bb61d28a74add7176414355678d2a042cab34e878b923a1a76ec10b1b5a0c6c2cb8edcab3f1d7c263959e905f153c22385338b1e20bc2995439898650e2ae7c30d22b138ce2e184391c650cbe1cd832e85370a6c05295ceadd3095412b8ff89fa73f4c8d55181a2a2460482856e7936626c401542e982260ba28c0c46b08ea4602b72c63508c55b8e94a9291085e4a3293dc5b90b561962934d269210e422c2339088a4d349ec935846b24d149ee23a927aa4a716cc2d5861ca23708548af92530612446a89bc5c3226d187e2d985ab0c3d5b862db85a90ca15b7e2d685a50c3959e61089678adbb531c0de56db806e066406356d9864a30dab6bc2b72ad135860a383d50ea20d2c1c08d60a8935124822819d20e55b5615a8222ada7082404a8766ada31a3432b53f58b02107a90ac467242a3c1a707d02f27ea3f9a437c5c91c1e3f9a3e9c5d72ad90cbe1a982e30d9e1ba443787d30fba0cbab67d37b01e2109ab66c55f03f61c32b65cf0b26ba5882b64c6690d214dbe0fd936e883f17cc20f4183830e060ab54c0432d515b1e0c48701070d341e54984c51a0d5ade1f885d52d6d060e0c1802aad8b079424c854aa9070624a4156c38df21bf42df56c18cda4c82a1dc2c128755afe2e48707063a3f9a556c57b0aee345468084bf15595af631a94818156118a733ce6729015aee40096b48acb5a8c0cd8805106a1592b5cc6330c6a150ab5bc6350b7d5ad62be8579013618bc22b56b38b5a1952b58c3191a8d39f61318e7ca877012ca1d56af86421822b51c57d0af25a8a067c1b7019d5ab60af8e14ad5715e42bd869509c55aa6051802a9bfb057c6fe56a7813a028c99044138afa15ec20956a584c62122b51c09708a1508ea11969ead43066c2b2569f8af215ec08584e4ad3b018420a543b836a50ea174c69d05d15a6e15a94f2881f017c207569980aa177c986554984025522afcc0470bcb01b42f25481abf22a3c67984b719d94bae32294809b2302b46c84f61802a3d8200bc017004a034a8f0d2eb04a1457e8af8321061643da8efd3170a1a06fa7f7d1df23c210cc7f75589817e5622b4bc16702c2459a8afd0c9061a457ab47c66f265a5a3c16c56958b5a169431156938d5a0bca355c6ab0d4e1d42b48c3210191)) (q (ReplayFast.packedGroup 6 0x3e00c800f13ae101c010966506ba25ca08fc61306b257d2013c5c30db6179c9e54019940e003e01481a507de0fc40078a0f117a006408f80270f4227c44fe8447258610144ee40278052047c00785bb0b5216dc2d880270c9a24c2013c029001e22f400c811f034a283c01385b7054a05cc2a6857111ca27c426980c102de07dcb9e973b12aa0a7c0f294ab0f1a4db4a93838d073a4ed44d24173801e277445e80190dc225ec01086cd07da0fbc3ae81fd06ba0e8c1f08103270e1acc21984391f5e499a08fc4db0052003c50c89c107c622f400c89c5034a283c366857b07e20fcc4ee8ab30c1a4b4496b852d263d006600c8a190996277200cc17313e1003e3d4800f099212ec458400f8eb61ea40d19513108e1fb4420865b091a0a9401481a50b76009c00c80d30916003c2c481370d324e440e2400f83fe02eca55811f001e0ea4a78411f929624f408f89508b131d6c3d481a32a26210432d81ff091a234c35a88de89171d6c3d481a32a26210432d81ff091a00a40d287050a9a15c42458589136e1ad635a80bf001e52ac467458983fe02eca6b83af2956003c5918950891707fc4b7897711a602fc24594ab1301068e01481a51172228c2c481a3112d162645187a903161ad4010448d891a227401481a511721d6c458854f0b1220fc43887d50f891fbe1a68b348fab00a424687a9113a1c1401380190ae2141c28480d10c9a1fba246c7a90eb600a40d28705004e0064a8988410cb612342b885070a1203443f7864d0fa91fbe1f683ef07e20fcc55984db1b32397488a816724ea42d436e831925a24ae470792d68fab24b449288cb166e02f4493973d122a3d1c010448d8eb61ea4a89883f10e200a40d285a9004e16dc00c87c5125a249432a8b370a9e249cb9e973b122a036c0f283d101a60fbc1f99459119602f424693052172146c85447c580521ea43ad83ed07de0fcc3268ab309b636640b3815f24ea145c01086b306ba1b7c306897e8f5300a44e881a513b2153c010881101c91ad63ad95ff107e21c4014835d2ae2152cb3786b30d32232c32688e88d330fb41f981370ccb15c428b454b84020d74545448b875250ba0d2c56b0349068e2a994d70041047e1d7950681cf10ac8724029805228a44c3802106ba1d7450586cd07da0fbc51089e70402039c9a495ff15164cbc1d2883f063e0c1c30988f10faa518c488813713320d94881910481cf280c2638a268053122c08f802901ce278c38481a31426154401083a727ad039e36689d7080e039c42387ed00420e9c1ae87ee880f132445a40298916047c3aa80290cca21d442180e7094a101cadc8f0b099227544ef4407880e4fa401040e78eaa57fc0104029891600a408f87551412278c384854b0cce039c247454b89161ad4014811f13c61c2434c884110ba196c3aa8a0111861ea4a988a232e7627d40f281dd0a961f144d581ff13c61c2408094ed015e272447647c58ab607fc1cd942083470fc41f99483161e26ac0d188ec8a970fc41f986e50dce152c50947098992230a34cc7552a26230a08fc11f140d199633293da823f287445e9609004100a624586b500521a6401086b90ea60e9c384973d129a2554ade811e8e131c244de8a0713ba27f49ed887510ee20a43f69545039254ba384c3a713d64d2234cc95b143a278cb9e800f25622802014c5bb00520d34332895b001e0d6c1a7890d0e122652332c35d0041122e35a85bb005229d43a9897312f625ac815893d2e7a003c4b88201095e164441f882728fe257c245834d06c21c2447d448bae7a25c4202800f04021d4c25785911076203c41f88272a8a0744245947f12be3fa42bd906f133a1eb4332961b108e1fb44388891054a0fbc43d8a8b265e1a641ca86b70c26258c3e288fb051e0d948ed502b92d625ec7f4875307da0fbc87a90ff11a640ac0b3896f0976567441f88710dc6180c97750ffaafe008287ac9730af625ac4bd906f1fd21d4c4ce83ef07e20d3481588d30abe07ec6ed941712e220ec3d6865d0946228c06d94ed12dd40ae4b9857b12d641bc4ce83ef07e2080c09b8b0f12ee25bc25d959d1076210440787ad0cb640ac32e89710946228c0f5816900f620cc010506f87e20fcc37486e712c6520c4bb4fe98d9a25ca7e8d1cb228e0aa48384faf87da0fcc0b085169c231d54b43935d2b7127563d089d49407129425787a11405376e33394d4888312bc2204d3386c255fa59bc3ef07e2120c223840509a64b0a587c56d296905ce25287a102e526f63668a068f53230c50080df0f511b8607080df13791ad62d485b70cb11a6634c86b50dc127e62e093f8939b57ec41e49c9826e5c924e2c3cb07a2003c4aa46838ec21a0a4e0c65f0cc226f64fe973d12a926de46f857113f126ce05e8d32933b0f2c1e88981801e24f24b3c0bb130125160f487509243172ca48491d82fa0e0a04cc099272513ae2bd857909d50d8e1e783cb06c5236e1028039012e52e2455c5cb1f5d224eaaf8b0e905f1d54adf480d8b96086a404c6610cbe28043d4d73d12b517b62f6960a8e1308ec7f493dd051e0bda203c54d0abe15442034021938222ac3d481ff001e25140108777138900860148021004e0064b738709139a003c4a288ab01be20242a689c103fe1ea42c588410cb615c446d80bd0201202640483ed07e2) (q (ReplayFast.packedGroup 6 0x1c3e10991e88b77272c2dd891f139622c446c83b312c916ee4cd839b12c916e646f891e897316e44d1435182fe15b4a2c40fd86a203f448f893911e6246c4978757072a15dc10094f10fd61f8c12383d10426083c10891ad239a47a411782c9058e0dbc48c83cd03ae0f3e36595c281fb0d4407e84b9079e287c1ca89a2879f12e41e785bb0ab626b41c789848b7727dc1ca899e879f12e4106821105861d8c1008247015e0f3c1ca85b917be229a1e7c247118a27dc06f83ce81fb03f425cc9cb137e12e42ad89b08973272c3aa820d04220b0c12380af136222a406f81ff079f130ca74858e81fb03f450f9613015e0ca63b1824713ee2314261903281fb12e4123820d041e1d5c19487eb0fca1e4442b85bb079e584c057870f116a22ec06f81fd01fa46b412b9148916b15342a8855b13da228e0bf878f84065382387c8e30ab623721e7c3cf120d0ca6109820f07b653c41a68329120d16ee3ab83510e1e1ba44d18c770b73267c26188a6897312e41a8818b1e3a16e448f891b0eae3f7437487e30fba528412383d1126a228c16489290af61b343d645b9831616ea25cc35103163c7400f878f1ff50d461a8890f0972265c1098211070605f44778247045e272c10791ad074a26121a8c21304220e0c0be83510b7223641d388d0913f11bc409c03b2ab916e61098211070605f41a8820d075a247caed82c286a3091c2dc8351045e227c47945b9842608441c1817d070a1b9425c86991312263446a81f90ab2519a1a8c20f042608441c1817d09721a642dc889f10260d441b391b8913f084c108838302fa1a6447f8905118e1d5c0fc87a49027084c108838302fa2344107821104260e0c0be8699102615cc8df48138d321e4e2b0855913d916e648f892b119215640fc94188973084c1078211070a0e0c39e9574879f156c481432986aa4f744c74025804a16e423089f30a9e15742ad8a1111ce56545124247848e227c45a88fb09ad091e44f8329048e12e41e784b711f622fa123c329113e091c45a8213041e0844a66934105ae1d1432e873f117e0794a6f838b114e1d7c45482010f26226c1c896368f2722a4452879311420d3c9a447939152229c459838d11da0e54b0988c51aba22bcaca8813116d091e123879311fe227c12394cd0e8a537c4c4889f299a083c1089341048e0ca44e182130e7e0b5c0f2838b133624344b2834d138e56244d7490d8422083ca66873f0e961cdc9a083d70b5659fc3f04247865207fca29824704260844469d1ed06d6474a123c89f0652091c109820f042253349a082d70e7e57244d343cf916a083c108934113fd091e0ff9453116a0e3446989a1079e246cb0980af048d0f3e123820d04220aac15691428653227c45a89fb11f6285c32f857d0426083c10894cd05ae22ec25c87450e7e036c0f294df0716263c4d189bf079e084c10782110ec207f48f691d323620dbc193c371064e0ca49c748fb841e08449a04793913e083c10893410f2523c6b4483be91d31b2c1a54793913e22d43c988e9097222fc25b89fe91d316ac2d98253041a083c31096468f27227c45a820d041e27ec50b88bb0972089c8a891b100f609643c989be8973227c45a84b911d222ea25cc89f116a133425c89fa91db22a44538393112923a625a88b291cb084c1088f1291bf0e5448d48d3842608441c1838503ca1cfcb3c48cf92ca26141ca8960916b03c433c9678913f22d44a188cf113e07f4a298952919f252444f84bf128d233610096369187477484b48b9841a0844a7d48b5916a244c4a183a3127522d64a1820d0422230c46681f9116a22e44ae8757075a0b0c3d280af129e252434c940d12811e961068211058602bc3d248b5918622e44ae88cd12760f0c45a8699129d22e632688b89187254c46188b91292156c326895c918722c44a088b91286227c0fe89530ec62524261858f107a215c326907f12b922e645c88c291971304aa448c392a6255c4a182012d96227a45ec21304220ee49f048b5928607e445a87e510ae0eb42ac86e7275e256245cc93b12860d744ac48b592860e9c109820f10f60d341a793dd127d22c61098211076e2472451c20f2359227630f918c8d33062434c41038eba040a1f7c3ef2a29225e344868f0d4122466858b210ab2340a43bc7c30bf717ec44748758b96170c8ab4785807e1e12408d231246e43ac43c91508f0b1e141fe480983ba07940df81c1019a0f023eacc651112314a3e2c04901211ea63d496532456119c90d47a9a44e48cc23692188f430e9c599478f921e231404289e48f1b51249f347098742317a370d0972542066c88646b583f607e40fb8a868d33084c108870107151a060fd855d098602f49cb45bbabb6584a2dbc1991db916c62d8901b08664a522d8c42d0856408a2d4c5c707f916260ff8531899a52ca296c43324cd13863b190aa891b404c2159018891710b421c9278881b1a349774407add23f4a1f9c73f0e4d0fc621c91e287df1e3c41943ed8eaa505a1f1c03529890f8628f81cd0a6106960ff8100834749f484741738e7a1c9a014c4c303fe563405f8afa804313343404019881a13849d2400f8042003c01485bb0b5216dc2d88019126e19340078a1d13c61c243b195ff10822174511880928a100660078a1d13c61c243b195ff108e1fb410092ff2b8a) (ReplayFast.packedGroup 6 0xe3412383d108fe02eca55865b10821fa47d894f11396266c37b95c687a3005c1c6855307a231dc48f4333802e0e344fd892f134626fc34c8a0d066627ba23fc91b0d3224aa1e8c1ff002e0e3412380bb08fe52aa1e6c0250596225445d88a70d3222dc2a98017071a31dc454402586d20b2c00b83c3079a193401243cd8596005c1b483be8597009400b838d059622ec194d46b11510b2e00b824706520f341e88a1f13f60eec1de89a3125e0a2c3e682cb088a1f2caca87df29f228321e8c017071a51aa1e6c017071a091c4da89cb07760ef44cd891f05161f3416584450f9656543ef946d13750ca61238329079a07fc3aa83d1136a26e46ed89ae87a3005c1c6824729e231dc3f587e30ab615443c8881526e620cc4f4807b048e083410794d1290a0b2ca139577100e1dd42f6895928350f3600b838d048e26fc4fd875725c628143f58815290a10144ed4329802e0e3412383d112b626fc4fd87570afa199c97187eb0fc61f9440a885729a20f344d188e50d321b9450687ad29ba14ac19443cd879a1b3c50d495b802e0e34a3581ff002e0e344ad899b0d3243e44dd495b938e0cbc4b24025942e005c1c689c3004a31da4acc68d044d255e0f381df2d0501de03b8e6a92ab02f49b34953817651d23c5c18929491ca649681be888f02b4320829e866703840fe80bf2932111c080872906661e2a4a8c39128d5253e10193d30379253611693c70bea02c24a5d17f061a45724a4c0ef0055251e1d48c76914715b445147c580de1f122c9c0a10b2525162eb85f3261e250e0088424928309dc9bf40018002002c095493f821613a206bc09f01ad24f637385510f5a20ec1f6493b877a07122fbc5f72d0124e61ae8f74801f003ca5e4937801e5aa23e3c00f0f8d24d600796c28307003c0c14933801e5b72498c00f2d9124b600794c69253003cb3e4927801e521a492c00f25d50bb600782ec9247003c69a4919801e4c6a48ac00f1a51244e00791228527003c1494911801e525a099c00f026519de0078676921f003c9f74669801e19a2446c00f1119243600791328de7003c3794149801e05220a2c00f028900ae007802a8b7f003c2df4905ab9e4512481c167231923ee00b88bd077a235a479c213041e4f744c448eda6560f0a475c2cd1ca2097471348e98e7e1a42473d06504b24242470c1e71289237e2d585b30c450dbe0fd836e8d071984341411f8d9e047a46ac38d2185233eab096f4918f0804b6548c58b8a39f245cc07b1cc52036020880c916b359c70e48b18cde5bda44dc0391d0d221e2e38f94910b172c89b46718b8a5a9222dc67108b521fe5568e0890c72ab475f47c9955a3cf23d2caad1af11e4e5568f828ee72ab47c0470f955a39a22dccaad1e1914c65568e4089732ab46e044af955a3da2247caad1ef5101e5568f52879f003c162824727d50dc6257848e86df1d546424327955244ea164c35d2bb90b1e1c7960e81fb101c89a914704b63f3a00bc247042212e400b94db097203f44978923113607fc2619453123d03f607e864d041a08442dc82c30972091c10791cd235a0b2416388bf115222bc1939637098222ea193c20111750b1e16381ff03fa26fa163c20f097246b410891cd0e1e3a9c05782c7064e1d643b089c6864f270c3b18a16858f091c163801706e20b241b784b907a20c9c29889c313220f3c50b4531848e14c49c484c513dd16e625c870f0b72005c12383d10426083c108889b1266247c06f866103fa1d84a2791cd235a3a9c3f1836f06e21dcc19387ad027623a448c45b9802e12e4123821129b5005e109821101fa4f842dc891b0972005c45c45b98426084407e93e1133e229c25c82470c9a269c33084c52cee266a25cc5b90f261e941c8838f0972245a3d2c7930b7212e448f839712c91e4e109821101fa4f842dc899b0972246c1d189608b7741ac15390508b731e4c2dc87930426084407e93e1048e229c4d38961134607f433084cd10c658841ae89a88b73091c1c8838f12f2228448b897d0b7216ea2c4c75f0b111e4e4e188a9137e07fc1238661099a336a385c20d041e46340b391388b770804b0980af0a6116e63af897c8973193407e43cf8aee091c1e88213041e1d8ca7887eb0fc6075c1e787ac870719843af938b0f92008207ec0fd054a49ea195c79311c2154447143298fc64dcc3f583d101be07f443f832b03ad03f610982110b7603f449c83290b720eb41c1817d11910ca607e85bd0b561c2c48b40fd8b760ca407e96130972576c45888ce897316f4109820d0b56456a07ec0fd0b760ca43f0820d2c26083c13e940f04a616cc38791f509720bf48d69207064a063c3d793110bda55e490444b9841a4522194c5bd0b5612e44c2832911de0e94385c8b50d92484a194c9852c2602bc45889ad071e0ca450f44b98f4a22c425c83a7119d12e6b0987a511621d5c1a680af110e22d425c86e90e1622143f683da8973584c45880af048e229c25c9032916b084c1069248910f091c4b088a112da037c44384c312f11e963ab834d2c2602bc46388b503f21e9446289750d322584a06896c918b0834109924928ba1f9442b8757266a231438548b5918e23442de85ab0d9222d447548c7874e0eb446848c58426084437286e9070a267a2ddc5bb12ca272c2de85ab138e1b2445ac6b92425)))) (q (q (ReplayFast.packedGroup 6 0x2c7a0d0c0c50a5215fc2a986d919ae346c2bf86cd034231c2164c57f2a0a33c20d0c57f18221d2c39c835d059255c43019684820b058471440c58a5215fc082854b0316161c38580c506da1b442a98d190cbe07ec2bf8d1b2a8620fc41d8827101e548467840c5824a304c68f83af0cbe15fc68b816f1a3e304c2c08cd9204e07e43f587a30342031430183271e411f9e1858e288a97152c09b81048a9714a42bf8587165a2b7c1b6870b16262cb41d1946a820b14a42a681e103d215fc08281bf0b0e1f9c1b68815165e1d043f287390a9a161c32f875f0a961c9c1c68529102e58dc58948178a521b442c381cb16621b341b88b1e8a9714a436886b30e162cc42a58b12902b15340f481e1020a06fc3f3857f0a52161c1b68de50b02066c2688dc28fcf15340f481e1020a06fc3f28de50a5215fc2c08d17165a06740cd8daf11061c846de8dd10a4a371c7d98da9061a31ca3f2c5290afe1f846918d170ab22cb23f0c7df1666154459547df8aa6157c68e47cb848e31e2385c5290afe40d2082c57f0a5215343a087390cae0414393838d2ac21c2c3e68ee70f951f363918e191bae0c2c6f5470b8b0231d46398c6d0e16315432f88cc8e471c8c77c83091cad1f2e2a6810508bd1c2e63a84b518d9117e98b851686db12d459785531a3106562da85a70ca9041632b857f0b02117c294854d0e961d040f981e103d217543908655038216b42da8637020a540c1c484f3270206546f280b1045a0b7c1b68f251d160674385436d86da1d040f483890a52146429285531d1e1c2e5838adf05162b9a1b6c74103d20e24294857f1656304465d8c31033a0a2c74041958a9a07840f481c10afe160422f85290c060db40ca8dff1e463d6c2cfc19d1f2106562a681e103d207042c384850329161e294857f0b0234346878553164d06562c0859f0a9a07840f481c1032a1466294857f1a2e2cb4292819d1e5106563018581102e14a42bf85810a4a34645958d0d0cbe0654430436d8e8207a41c4854d03c2070429485750b0234dc7028f251d163dbc7a8819d0c322c1c5968b27165e14641b6875f096a197c98f452998d21c2c2c0852908d211b42c38c690a521c2c2c084d108e211a498b8dc28a531c2c2c087cb1e7611cc29447cb8e1616042688f6b262e11dc6de47758bae1952385c70b0e961ce49f886908ec3017c030805c8e171d842c0857f0e1611743ba940f1e7611cc3468f6a8eeb36f434684771ed51d86236847108d216043b084d31e7d1d862c0931709a6370a385c74b0e724fc43b0846908e211b479f870b1b851d8631a93f11ed611dc6de84731e761d2c39c870ba81e1a42372c0111d191b4636c86188d3314dc8af46618c9624c430d89248c3f35ec47545eb8da2432a295c1672cb512b62e9894087a303ac0778132879b0c64ab343338216139a162c5cf01e9091eae08c730aaa320a00fc01f1142007c1628965048e1d7453a4247922e091c06f8017071a25e44b684c329310b1600f82c5130a19344be801712ca0ef4468852b12d90b16162801f002e0e344bc896d0b562592162c01f1141009605d94ea803f0094106820f058a19b41e6833311be007c1e84333879a0ccc109820f0e6a598c25643d1a2721a442528907079a08341079139002e0e34a3588fe879b0ccc1e883cd07a2005c1c685eb138e23044f08a1b09924d222f5c017071a17ac45488ad11765c9c25d88ae8bd7187c2f583d10666084c106866102c2059c77a4661802e0e34106820f00f60a0430186990cc226ba34cc6030d9e57d44df8603002e0e34330c1fd2bed187e109820f06ca4f722f5c3d1066622944c9820d041e26242f595bb0c06005c1c681fd0fcd0f46109820f069a4f7430f83d106ba262230fc32306a60f422d5c4c30ab631da295c761002e0e3412384c5017a40ca1e8c993069e271a165c84b08a90b1619982c5117e230416583d11132187c29543d185960b1445f88c10666084c106820f24a60a040ae95eb11590b2e16285ab0b660b2c30e87e085970834107889d11310b16109820f07a20b144c993dd06ca0b2c48545eb879a0d7447942c5802e0e341238213041e0b149ee834d06ca187c38588ff121207f41ec86610fd2240442e84cb2c4514ae109820d041e183c2f59138858b0ccc16284ac88ff47b491b830b22a10f461998323048e0f44117847e895b0d9c5c183cc88ff0ccc1e882c5120211fc2658908858b16cc2d5861d048e0b14106820f0502059ca3b447f848e12b4117898908fe2642256c24711fe242423fc1fd08fe129e330964487a3084c106820f07a111fe1ad834f11f90f36109820d240a451c18591e68667005c2de9390804b00941e6833287a346a489a830b236d0f361e689e9097e274a1e6c4ad0966273a199c8b3004a22bc25388ac865315744d940258666005c1c68329004a0ccc123866103fe336a199c247004a198400b838d117659dc4df432ba1e6437c18590c08597187c3854025802e0e341658025079a0ccc1e889a311c61a6445e81f7141a26fc50f86e70656519a1e8c3d108fe07fc00b838d13361a6445e89bb21f2272a23fc017071a31dc2af855d0aa6267c34c88bd14290f4600b838d11ae23ec34c88ef11b20cac63b4333848e0f3406f80250596005c1c6833307a2232446c8763293223721e8c1ff002e) (ReplayFast.packedGroup 6 0x8922c1c40504ee0ad49944575a9ca0c8c17a80232d350cce00c858285d70134202874b03e60acc98693950b4a09a416e877c813709d474a40198afe1014198809b1dce0064315831f1d51026e2898edf063e37aa00cc5d3080a09dc114801106da01349948d8706624e741ba8575063e3ca46b28f1f1b5e3c8c17586950b8e01841fe87f10ff6206c199893f07d615fc2c08883056a3c94740862f013611bc6ca8209003115d620283311bc910162028ea28a27144c1828303080a0c1caa78e191cae15d47ae4583890e3cba289c513018a3b34283830d1db1146615e96988a27117c6f284050a2614646e58e288a33146428984ad020915d678d84ad1cad144e0628ecd0a26101418581611e3514660628ecd0a2610147ae81610fce3c6a082c4050209117e6f9840502c23bf2202c405069a07bc22f85191b0e07840b445299b1e3d342168f668a4f0044126451988be18ac18c848706223cbc15e834d1eba313c9e84487818a141c766445f880a0314766850708be395c18c8dd688bf0c5418b8e18880b03142848ecc87bb0c349f943d98066098443743878212052a1bac375007e00d46a243759bf200c46b54371864a0ba21b6c58127710cc62568f5c864f066c29342eb9aca10b479142e382ba0a02164c03f280905be3fb816e84f700fc096938d07f1085e2e4830b2861076634a86971c923ecc71241d7861a595a0e4ca3d1472154451d41778c1a1844569416f8b8600fc1ff414ba67a00fc7ab414184b2388207bc9210b96523ca7a40e184021b3449c40c5818a05043a080f70e721534326857f0b02220c39380e10a52052c2c3836d0a1e13e42688e0b1e4e3dac2cf8f7c829715340f081e901ee07043a087390282143c393414181ee0384294854d03c207a42bf94e10fc103de06280f7071a038406285290e9607cc2bf85870fca072c100864d056e0db416d81410aa62cbc32f963682833464595903b186103de2a681e929c5038629480f70afe345c2c0888301c23b1a07bc52919b214a47d98141197a31cc68a83cb01ee0e3c69086cd0eba052c3f181d707b9052e2bf8d1702ee1bbc2c08d0f03e615d43ee87ad06ea197c33382891a3e50ac6194141818a1d040f4838707720edc3f240f78a5207bc3a3834d068e328c1a78c72818b14a407b80c518e503862928eba818b14a407b80c501c217540a0814b03b205bc2da86c50cb105be4f781c902de328a0ecc74103d253bc1c38de7071507262ea874f0e8207bc39c87470696253448786c882df304c65e839705c654ec76f414b8282038429480f713de304c062874f0e8207bc39c81e90e8e1f9459686c50e42243c1d78edf070e253465e834b2bd90506070850f0afe3b9c0a080e10afe1604441852901ee304c3f28b2d0e420ebc6f985191e49050607086a50a9a07840f49391038103862bf8581110615340f480e10fca052c0a08ee7026e117ca2c41418afe14a407b81411a2d052e0f081e92ac2353c0df414182821f3427d814b0a4a3ddc1858ee882973e3c1858ef0828338f42928e491f6613ec3e640e18a5203dc0708cd906ba3482070c52901ee15fc68b87410e721534393816f071a304c06281f301c207240a083bb19b232f41ec86ef0fc61f74a7c837518660a24a1541418a5203dc68a80e10282328c2bf8d170e821ce42a6872702de031432486430b02220c4f78c13165a052c5d58225042e38f42928e4919b234847d9875d0e4609ec0ec414b83e607bc3a388b106ca0bac0a58243077e0d1c92285be81c314a407b857f1a2e1d0439c854d0e4e03840b7c16f02ee2cb41dd8cbc820b04146eb40e181ee14a466c80f70a521d0439c854d0e4e0e3407081d783fa2a82070c3cb0b02343c2ba83d90fd6075c0708aa084f702ec55041cbabca2c4a0d0caa70aa22a7a07bc5290a9a07840f4858101ee0c9c20281370b0607041c687310b0a4d245fb8b91042e1e8a07bc1cb0342031413d85290e9607cc2bf85870c322cac589866701ee2b9c45882dd160208b41ab83310fae210c414949d090e51f213dc0c50a5215340f081e90afe101409b81c1071a0b242c0827b03c207a409b81c1071a4f44398836528b20eec36c8371269233546698cc7192a32b4a3f93ff2ba11b669e883652d1a1b62398cc6d18aa5414630458583c207a499493951eba06fa1b8c74b0e725a1213dc74b0e72160413d41cb864e101406281cb0e961ce42c0837104f7399c2698f0f04f61a421b8c54d03c207a409b81c1071a16049e8836506e2399c9a44371871a14a42bf8cd519ae31544078cdd192a0eec3ad86cd0e6232b20e5c3270a9a07840f4813703820e3420285290b02160c9a48cd519a62e446638cdd0c261d6c3668a8903960dc22c1c54d03c207a409b81c128b2160466485830b0a0e3405785290b0220541578c0e902b16046078c19042e566c63642c9901e0b249a4480f99ae154466f42c98a5215fc2c08cc919fa15441648d0c8f47160473384d31c851c2e5d7855117511b662c08f611cce134c1788e431c160c2477646d18086034c2a5c01b012110161a685290a9a07bc0f081e90b0204dca2c816927e24da47338e0b1eaa101418a83191c863eec7c244058b0231bc636840518c10c9e0d0852916620c9c589835d0e150c9e0d0852915be2c4c19383a30e150c9e29485872a0a)) (q (ReplayFast.packedGroup 6 0x1aa082c009278d033e004888a818b002448640b180124cea040c00926ad01f6004875080cb00240fa40639cbe470202ec3bd02fe15bc4c1405980121aac9984019967a1f82006c637056e0a7422386848013002435d800c8013121c004844500320312004c1e9003216040068009260e033c03e84871eee3d9c233848519d9006600c805d00b23a7202ec57f1dce3b1a02cc1e9019e0dda00cc1e90b8e0062004cc690011006606780192805002603e84a503d200fc769810d032e1fe43c4808104a6003475d800928264d546d282a5057a025cb6d8ea8801304147698081028234c403e84a503d200fc769810d032e1fcc40c87f5109a1fc43fd87690b86016404080cf0032017405884851cae105c0ec80090016019403194550d82114413d860f105e133a082c07d094a07a401f8ed3021a065c3fc879d0fe21da402c8081019e006412c805d090a000420b40c58afe16044418f768103033c0f4803f018a020476985c307f902060628081019e07a401f83f9020a0032062c10d0189041609c8279020904e603e81e908ce15fc2c088831c79043603e8581151d041603e8581095103160678139018a04140f040c582721fcc3b687f10f9e020406781e91da601642e186171c42003400c80c51d9a043413a826b1db23a8c255871f09fe3cb476383711d3904362c0810d00f9078604084871cad04e606781e1020a078409c8eb50fe2033c040876900fa00342bf8581110638f424284911c3609cc5d341e1819e02043f9876d02723ad40f48ed300b24eb436e8e210fe21fec006804700fa15fc2c088831d763a8c24282751b2a5b5473d4139a6d20032082c00d04f22e62067c1e9007e01f400680190afe160421480cf10fa121c7b3933d070e1fe4772879d1dce35b47ad408180fa07a400680190b0224843db87f7010210a443e80cf090e4cf47b340cf8b02003443e807d03d210a42bf846711063d42040c0191cfe07a203ecec1019e07a403e8ed327e204e203ec1e907ea00340628ecd27e2057c28384f506e90036006834d06610036082800d00fa07cc718407d820a00346a581e100fa3b4c9fa8e37085a05846eb8019018a3b3428384f51cae45cc724407d82c2375c1fa8404801b078400c8d5703d200340b0807d01023b4c05bc2651cfd02060b083e5006608149fa8eb500c2542c3f88de5018a3b3427a857f0b02220c75d8ec7012e4c6203ec3f507ca00cc1028019018a3b3421c842d1da6141c27a93f50a523d6c6ff810b10f25984095814b01021e6405b876e801b36946ab800d018a3b3428281e1020a006403e8ed30ec24fc479f8e43008210e41328e070c11101600c80c51d9a38c42e184392806392427f8fb31cae0ddc712407d8b02101403e8e42880b031476685050b02101403e8f3e880b4fd4202842d1d6910162e5816127e2382c00c80c51d9a500c7be84ff1f663e141bb8eec819f160403ec68d09a1003637684a50e961ce42c0800d0d224bca006c0c51d9a14147578d5727ea3ad408284051c42006421b84671e0e1fe43dc818f054a1e743f887690a0601f401a80c51d9a121420b8599242a003404980cf02563792202c46727ea10142428eb4880b160454d41ef8f621db472c41e183c207bc202812502d110160628ecd0a1237ba1eec03304ae18b21bbc5c707b90dd600c8e0b1f0a3df48b98f3e86db1a5c1928779263a5ac2082c10506630314766850927a104160f4810504ee094c3158ed30b8600fc6ab876108720cc476c8db90b510cc600c80c51d9a13fca018ec683d307cc7574105820a18ac769833100320314766857f0b02220c6ee94130a0a0dd46d281e90a0e13d41b688810ff21e741bb8f251e5e3ca4237810b02950dde00c8199025a042c763436d9aca363c6c08d771bea4e342ba41e983c207a40de8ed306ea369478f819900320314766857f0ae6141c27a87051e9a27e47a241059bba174c11481e9020a0054994874103de1d1c1b3834b2dde573417b41058ba6581a00cc36d0032101408282bd2d1a3b4c1bb83312d32501c1ba8ddd04a61d8421c8db911010dde0828019057a5a64757436d820a006415e96990bb24c3400880c51d9a1c94748938106ee196431484052d1a34bc25582071da6501c1988de5090e144c6c78d7106da35ac34a802686ef0f941f38f3486db15fc6ad8ee71b010cce158837705f20892082c40502c20412175cf410bd904163d18105064237920f9c0c50a0a3b32082c4871db1026e9a582ea8033121c00c809b1cae3cbc18d81051c31026e04d81f285d700cc02f8257011107ce00c8e2b0642117a082c1610809026e00c831d063e041200cc513018a3b3400c809b09fe3ecc77c409b8136144c74e409b80321014198874103d215fc2c0833303e60e2404d8d8704ee174c9ce932904520dd4152801100260054026836d05ee3fcc7b385b51c323e3c6e88e971b1e3d341f3806108ca042c0cc96d31eee1e0c44f409b83e600640628ecd05d6026c2888ed8813718ac01b809b1da6121c7c78e971b1e3d341f5810b041202543b094351101026e04d840485d7006424395611ba107ce00c82eb0b063b642ee85851b4a1014b88825303e6355a2bac5c3206107ce0588ed300b218ac80687611d76025c1f48037045a07cc3a582dd040e1a94763810b0ed61ef42ba4585856a) (q (ReplayFast.packedGroup 6 0x273e2b08ace9397401c2199222939311e423a8f7e938f00fc82149c5acaa4a0423a908e91cf239c82949c38cde59224e0d083137f456415491d8937b5c845c849bba0f6486491b90eb23da21cc91949b982ce3f424dbd151236209548fe49b587a6019203bcb8300ed26ce83a914b0552473a4d8cad3157e0d5c5614829a38e20a421d843724e120a680884352031149e12f8828844b089411185a30a4d0f3601883cc8c7f18fc14e49af98e6039462a49ad971e51ac5cf49ab971e13845cf45db8bb64c3a4d4cbc128d62e5a03bc07714ea0d84b7e49a7a4223fec21c9206934b48447fd825f23590ed61da955a9347452490882651ff526862f886d6876b0ea41da839d1969267e7558d5308723b3a4cec2431319266e15591d69333438c1909212932f455c8a6842b2295199e1da8666932b39dc1538e1c9327454415391d293230e8c1d783b1163916eea7d85bb055a0aac8a04981854a55a44c0498fa3ea41c41569146931b190c32486f31219262638b86330cb1039e87880e721cd261e6848c9f2c522c82448c01911212616577855d18c9260e3b286491261260673b94fd1b4125fe11682cd04a25c7c3f344678d5611d4233907892fb00fc860497b868e25d439a8745260525e66778cf918c2331c67b80e119e5228666384e119e51cc64508731062e44b24bbc61b0d0e1a342e6801f0b7e399c31a932092eb237c1a3497391be51ea4b8d68d1cea55924b7c5cd0cb1258e0af896292db02a49de496b808602424b2c6d711d707d4475496382c209f24b0c4ed0ae51d462e696950c461d4432c495f8eb21b8a02cc0590a2d0e2e479838a92bb174ca64495b89221952407c5cd2bfa59ac38e871706e9035e02580d68df71734407437d8ba64e7a040c3d300fa020437d429b86fa0a6a4acc7651251253623390ae9297046436049418e024ff2497c5d51c02194a495c1f529cd24a62888424923f334462986b9199d0cfe19f86c091d31ccc474491b80121092124c61104910cfe19f833905090d2e39e837b0695245e08281f2921f190c3b286490e2e243646f807c85b30f5c16c82db00e223fa47dc8fb1f4a10e4672490b878a24262b984f5290524165c78ba52e462e7a480c0cf231923fe082824e91fb07ec0fb8a4c91f7427c85384331f4523ce31986fb8df616fa340c1cf0d011de63bc8ce691df175c6f348eb84e6145a472c04d25d9238e47191191f8e10b489048e391c610e42158fbe91c73ef4219911291bf1b5436985be8a9324d40c1854891bb010c2c948d9ae020b6246bc6d50da6234631b85be86fb0df403248cd8e2e1c7403e48c999260d4c66740f3814a03ca460d6e32c964a8c2159296917f3d2c0964087806a170c04343f19fde22fc1f88ff0917f10ac2168ff4916f196437885be885f22dc811842f203d22de45b929908624a8a45bc8b7085f10bc21d901c917b030405f8a34917702ec588488b82a2056c03245b18b62222c94648b788664a5a459c49108be1962458d479261922be0558d9c8a5f17f429748ad81762c4a454c22d059a050419f84910b7d229e0f281dd038120e645388391621229e1d583a9164922960d981ad00c9228639890ce913f4abc1d483ab15a9227618a95509133175495d489782165a4244ac5d50fc21962445d29908724072430d265064244023f0c6490eca13fc38987e08db31b6495248578e3207d2425c04f01a520e61da8cd087f7170c962418d8b8606341fd483386ca5602417ce91258d20a602f85e91dc5206634387cc902f132462c4815863245fa407d6b30c391f9e08282508fcb0cc406947e1820a16fa3ebc16302aa01923e6c0170c361734345810d0b7d1ef649680648f63045c01546ef8dde24123d5c0692b051e8e18a831922b11df618a91508ef30d4c64b476fa6fa2f3c5e9876b86ae29d23b0c19b0e721eda3a8c71703b11d3e8a8907b055a48323a5c9350a851d1e1928ae88e83050c0914739806e1e6c3c392ac8e630c5418c919c8e471d0c2a446ef8642567a2cec5c9007a36da232c59d0c5213a429184648ddb45348e882a920ed1ba683d91510552474a36cc32122191b060a082f4896b223c2f88622896312d436084b122351b0625a8c7d098e31ea35dc31b063a43ca25acc6718c612d4632462b830a060401541a78cda56ba0acd5d7096613245d8406b809605340ac83310c5603440d3806a8d5b1734ab646aba0ea486423592168d433334b27950e8ccf0ea462f466389921382318c1dd291518be1ea814700c918b6331894b218d18ae00f83310096244406846198b9653d2308c07500e201922fbc1210d5e08d205bc439016d167e21483768b0f018413384330b0d16662e0930a8b0f00c4044410f8b96043a06cc04701b116162e394088b070c343bc458190724e342d4457f815201922bac6e907425b322b7c3210f7d14a68ac8513a4860994805407797062d8c53a835716cd002600480768a2300242fb44ff8012225a267c0092d2512ae00495a289230024318448780125cc222fc0092e59105e0048d8c8537002414d4405801235821c3c0091aa10dd6004967e86e30024494433180123c22139c0090d5507d600486a083e700248f041e9801250b20f0c009267d07660048efa832f00243d5414180121ab209cc0092a01046e004811a821b0024645406b8012) (ReplayFast.packedGroup 6 0x3464212439b995e0e6c6744c9daa5a32e4635494da4960c2488648d5863a581236cc6d922f111a6234894d1a1a32723d0c7a118aa2bc41d68c788c5b235431647a18f42337c1d98b128f430e943d0446ba51e4a4423590949a37346c852819d2091346e0cf8199222d346638185109a1f1c64389890c9a1b11e485641db83c6076a681c6351a2533f66f08ed50b023a62676c1b103560192673c5a328010c368719213061a47a2672d0eb063e48da64acc9521812b9e08c8ae699c339fc8a34cdda1c6481c909858123d1336e5b3934916e531f637b81d8834749f40d18c7d08da4222329c5d509221c4c3294cd796ce13845b94cd598ca13846294cd3875a51aa4dac11d023226d417947a38f46451c87083212409183e53a8cd316d2183c6334cd38c2659ea65ed0e1240a0c348f34cbb86360c248f44cb7a29254ac9034ca5a28e438418491e6994729045ba84cd16e52fa65f4803f0076411264fce012bdd3276851847125651e8e3d190c1192f0c5c8794c95863e45623bec77d21d5322e64591568adf48648a892370ade43aa4ccc9992291324e8758321246d322e878832124851bbe63a8a6d099a31ca195c6ef0655321683d922708e248ca63ed27d210d30c60208c3098e3157459249fb93f62fd226ac49309aa4b1a486c3d5121931be95090b3033244a2636d051229611bc8a74641a6f23062151c64105465b1c6c84c69831e30c410c4c3bae6a53fa31ec63d00f930ce29f8516970f32449d892e88aeb2e945c38b9f0aea2b124e3c03b138d30c601c803d209130666c896c71e9d30460f282da8e9713b43a54c0d83be06f2602c981119a16ea310c5cd0c4216b4b264b43980a2ae20bbc1771686184c5684c0596aa2d6450a8b4a97d341d401b90e497cb1cf439f860092b7175438c895a97bf04142df4bcfa43247b491b858121d52ec62c09144974f168cb594b8b91be23225c2c5b520510fa608483e8970743c48ab830923e12e0619a81410d552cf639e86aa966f487c917846f21052b9600f88c90dab1b4c36a892495b347ec838846f23ed076e0ed81bc831b10d40c640878856021a1b6c31906d90f6618b83d892a70ea44a949f9828e338204cc3e7013124ce00b893286e3080c1b84469894a11a24efc9df15b126464c889f893bf0e8c4ef494b83da252a2c0c03f0b011f7e2ae87de801f53340074293803e0a4a446c01f11192b365728e9e91cb2b3474f42b385662392467cdcb119d236e3248643003e16fa082c22d02090fa61f488da8cfb1d6433e40218ebe00824b3c3a912cd1c460fd87108b6f00f42db423784be08da176c21305d92cae87091f7228e15bc9024b27a182437415490449647292c5d546ab8c96007c49286690c010dbe63c8c4718e60dbc578446788ce1aac913846f20f52c7618d831d22152c6e90f914b064243921f7c4c907dd1cc63989106941328248fe4aeb808603442a5c0130a9525d697d862e924f249c57583a7075a2bda411c31d060e45921a3c89312e90b96172882305d10d1666f855f162505261a3834502912c3e4a083c292eb54b4668434392ea083c1a14b0988ee11cc84a494d88d24b3c859846f256d11a6234894c96032c04584835d06b62eb2584cb9106be3372580cb6b06b6315257fd32716352beeb85916c95d731641d98b16924f2d0467483a5191923261a289268ed723241a795de86a72bac1a98c3b0ed631521a9c353194a3374a998b3086a70d741a98c9495d73484639835d19b12a2e4e28a8b08ee421a574c9d700c92b9e08e806495cb0b3412d8d5293d327a45cf9549171d2b3616682551c392afe5628ba5075a2e3a559cb69158a2e7ca228b8e86b32c6c1ac8afe865f2e545bd8b85172e0cbc5b34aa98abe33e254dd1fd23ee11d48384a8fa40610d48fb4a8b938a49ba543cc59187a29d4b148af6930f261c6654a3994722a1c62c8399195d2a1e69f83a5189528e658b8d3f161128a66308cf7196e33e41978c9c944f2e045e08b73177e0cbc5c54a258eae3f0443d46b1926a1ac229dc53b0ae51c263848c42858f0b1cb894a2384e61d2a510caef18a60eb46354a1f9126579a50ec55b0aba2c724f6c75513d9286e7b88dc893db27342c7494d93da4ad44a64a1998162fd41ab8be4942f09fc502cc4f050927ce5fa8a0513e526763b2822d059a083c4ce498d87aa1d944c649ff97c227fc5e946ef824a1bba4fcc9f92b522ffa4eac01513a928561d0836e9427185ca61880c942330242708bf4941f0d7c1ad8bfc941b18441264a0b86f60e1a504d1f7085247e2503c1390415281656e83a517a9280e1d08bea880b18bc46f840486b70d6c1b08a7494030e4c7b249ff875a2b5a4fec4e1183927ee60683ad15b927e61d383a515c927de3668c0487b71d741ed48f191e20f1a4facfdf17fa0d545f4424b845a092c082c2cd020927ce5fa9349181127c6288891a93df13dc48a49eda56e4ad485249eba39e10e47f649e9974a2e7c2af8ac48e47079c39149e7a2f6408413292a693cb264457683ab15f9278e2a7855d15990e761ce8aec93c30e441d48b06939f156c4e749df87220ea457549dd87120604360838493b7143c07149d9a0aa45e423b917a93af060ca4049cb939648fa4eac2f51e2911a623b846908e642824e9d1e5055246624e8cbb70aae2b3a031c0632a11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c9497789a716fe124cb138b370dba2c341e9819701a656d248cc9190da527861428ca0931b331c67b835d18c11b4e369809b050a36024a1d095212e11cc84c490b850a01da3e6c9e12c4a2c4a3a9c01b04151b0e36180768dab1b545fb888918251b563a388891159185e02f85e90c2d1b4e111834f0c9a08de45e90708447026c14282230d8601dc11b809b2c6108de04d82230d860a1465082368d87007c36a888e846f026c142834f0cf6590c5cc8ba3174a2b145c78abf148e1d4c05e93a32122421c7cf9065206608da111c6c31232026c142834f09a64bbc24982230f9a1b4c1ef890b134d088e7488fcb1286088a361c09b131a1294361828513591b0e04d834f117a1b0a4c6c09b050a0d3cb8196591b5d246604d950e91772afc4f446d38f9a227c61c86d286b329246de84c917550d561ac836106aa2c0a3e6cb9117562ebc5248ac70992334a3bcca5f017a2b82369cab916b215843694747954202ec59646d395722d645a68b55075a31da012c1ff004912d645d8c771a950f766bc8b4e869f026c00f828501aa1914325834f01aa0a9404d82852826370c33d852c86af2e3c5d28b9f148e2d3c7088b9a869f035c03b409b8d1a026a07ec34f14ea31641ab8c3c81a71aa46a2409b896a04dc369809b057a034c36980fd0c360f74702876b1ba229e400f8a9b0d0e1a2c3268925125605043d084bf20f646c48f692f9017a1d1a25ac0d30da603f404d861b07ba38143b58fff27ee4f4c9e282bd09690d3e3bc834f06ba32a225ac76b1ba229e430d801f15361a1c345864d0c8a24943e68141124e132425a46d38136174ca6483dd01a6186c70286d304064f1489593f71ffe1daa369c0d30c360f74702809b0ba64c340088d51078e0efc6eb801f111e1b4c48c898c9aa3034c30d83dd1c0a026c2e994c9261a005400893d31aa2375e3b5954b1ffd354600f93dd111e1b4c39a874511be0bdc6a886fe9ba33aac75e84371aa52a6e9068ffb086e481a4a5d073241a03e47fd45819bae43848fb92050b02479a25ad20d236247b444982fb2db10f7604d82bf013601342e9930c81a7026c2e980d3096a188c2f98e0e81a7034c04d8d612652193415e93bb129e28cc8fa40d39b32026e13e80d301fa01dc04d40fd803e223c36985f11249026e06982a50135035e46f888e813703f46eb914723ee3fe48d5809b1019034e069827d01fa007c2e680d7160201dc2338dd1111d035e54d8d611491034e13e80d504060f740a880d70096034c04e83310c5e01dc74f43dd81aa080c13e93c5225601dc6eb914723ee3fe48d585cb07ba1a1c345894b1949383e7ff8ca09c170f443184e09924e13245194e0783ca128252cc0cd019605149e2476b8ed629622bfc0a50afd296652c8a74987312ec25f8a5e94b330e41ab8c5294272f5c60a835d17ed27ee88691792522598494f429b9a220a6a45ec8bd274d0f3636e85c1079920e6942909308ea49ca296d6311425123641c89fa891714b4245848c917b22f452c4e059ac2375c54d8a8c9bff107c212801b01de5b949904b25850a590c5924817902e29a26fcc49500c937ce5c983a717812c8e59192cc915b22b454248bb91762a0a4e6d3211a1a03bc21243ed8eaa27341f64def96aa13845a640c181822b1c05d8a489bd7420421c8f9c9bcb400c8a89235016e48626a8c01f0c6e3544b804dd7a3ee375c7fc4dafac860a1454d8dae942747dc8d59203228e21d42f48a12948729345158a51142a290a6edd07123960aac8fa4641815a1902592d631135529165228a4d2e362942519d5f32c2228ca510cb251441375e21b91fc9ba318d446f4dc794ae138452f452da4e214b48084dbd897e12ec5264daf8cf636bc6de8a48805329d45b98a4100522d6a5c4cbab175e2b1c50a8b889b87094ca098fca9b7b370c6de80f920225c247f24dbd9f3e421c01a8dbd20c9370e80c80f92121370605380649b7b17a484883fb210d36de42b87130a22236a11bc5c3046d2c8e5918b9707462dda560cabb05162b026d7d015250649ac8dd9709211536a656d80bd14ad2c8e1d883ab16cd292e5258b228c2f4efc30b46c78d8a1b1c2df4da5866203426ccc04d276d363e337800e9b1b4f7c25a4d8186b62e3c5b4835d174501ce039841e96932efc5c9835d16e5292e525970d149927d64fa8b48821b4f0c08693b09af73e7402990049af3291c05d8ac49aef04145064d71836e03526b5cae705e934d669a9246935b58e44d6435f884a262c92b435b86b6333c1af8c529a3f35ac7cf4a0f86b6283c5e94a8ba5ea2a2c68f92129ad7424413290529acf037ca0e4d65a2a2400c13091fc9ac34e8c8fe467983b216fa1a4c8df0691030606080bf14550b7e33c82de9ab72e646abca4709862e7a6a8c8df01010b7e07882de9a972a4c05d8b208d871b0c7cd826704b641a2670cce123ed351603e85110dad34fe01a803f1f711b0e8488f9f04be419235ec6c30b2e1af23bdc77b0251163e2a7858e9a6f0c7492f4d35a50a0c2c8b74d318ab22aba694c11d07112186430916a9a3f0c5c8a44d1d95ce0bda545d2f523e9271654589c524d5346626284c114e13436491849a99d32efc2668a4e99bf585466f4c4b98960e546464cbf871e0e9c65f4b25964a33441d98b10997333cc0728cc6964b0e9c1d28b24995f) (ReplayFast.packedGroup 6 0x543a16bc2d7084e168ca1947c79a46155c69547bf94e229dc5178a1514cd1dee0ce819f2095189e389871906e906060c0862508d6136c152825304ee4544a95921889a32e6c268456f929a0c6c18190fa81131dec04444c1945e130453844c5a36248d412f9002898307ec2c844bd978a2efc2af8ad288d7246454a84c509822a4a194c2d726f50be699b851685a32eb41948b60854741cc903846f24150a466358c610ac22bba0c2cc911b224ba20c0c18105720ad415b8289054a0d340c282a305a20a4489c42d1971e2e84523862716b90a8e0c2818105720ad415b82a505020a46168822d0c6e0d3426d8b852bde0a442338b09015a0a8c19a8c99097a15ba168c22d0572136c1488b0d08ce15ac6c84291951a33cc67a8cc7123230bc3b18dd2830b11ac0c2818105220a3c31b82b9056a0adc15284db0ca257bc16882f9193a1efc0b0862c88d7060415a8281059e08ec1298185051e0f5c31b82b9056e0a9426d8a29193a105c2358d1311a90b4689c937908ce2e620c2c18509b6193c0c08637056a0adc10882a5069a232c168816106ce22ec68783350c5a27820c2c4db03020f5c31b82b9056a0adc108834d050208fc16882cf0f8e215c0c28161093e26d23bbc77718b522ee1b381611a1e15ba0c2c23d082e058402b89d68303061415f82a5069a060426d88cb1176327c0b0856f13c2246425e84731635232e26d89aa9177191c160816109b60d3410180170ae2228c3e181c126ca079424e89b50e261c6408286c689af0cd4ac54411860a32ec8a24181830a0b0415f834d0302104414091392ca222ea208c181030a0b046fd8a21082113466308c6718a631944c288ca882355f426b825106ca09320c0c185057e0d340c0828122722dfa0c0c185057e05845ac82c1030213441a6957d1e56104451844d1869a4f845184181854a0d3464884d114624bcc9f08335030215ba5cdcc4518a60e4c5774b7faca22ace5598b9896b30614160834d09b64834903891908e612f2419c8330501135e64884d725e6483250ed29b213211bc9494345943a0d12446c49d093603bcb1742d79922109c44695d505ad2cde134937696474144a959074830b061464f818502c20a941a684db12f22c8c2b78b0909792c8e2ec956d08cd06160c287210e3e143c26d893b0f1a2c3458f418582c22c8c0c288938ae224ea0c2c4db057a0d344498a31103e4f84a8d8ee7030a145cb72854d08ce32e2518cb37150628c4535489389b6224c90649b5a5e626d259bca391616231c5888cab18a526d64da8b2599ca4832591c161054a0b0c39283b90a2e4cdc26d856f06562782586cb09287a48ca584d63d20ea11cc83d49aba2720a044d54aff83ca07740de4a63a2a248d4132900292bf45547e4921a90b7455491f8265200d19fe306867f10b6257a1c0c33706720e0447080649293313457f47bf8c1e45f43df92949127246458484bc8e130c1486742c78e12556c44982c6917722ec5108fd48e13224c384955a845f08bc531482381d625221b7c82306dd26aeb2889aa960701c42504ae998aa2c4c1cc8cac83034f84a8d81811631246655192f719e9235648c88d4957f0bbc9f04ab9894203acb7243f38e6e0fca4e8c9e313a1129e2708c89094e309a0b9c73502e52a6eb31836694bf58b44414a0f820a1f1a4f4cd131bf127866338a6b098a31824d5cc29135526d62588cd488d74604a95846a897b32e425e80e51a0d26c60ec9398870301941c08d1c92173e844858d1b087244bc0cc90ba929f22142e485c52581250e00e8c9a9233250c58484792521242e810929308724a9a46ac9e722f654ac949439b91aa0e6c1d3838f198123566258c58911f091c646454582fe1512240c80b0901208e63c8af10742311a377c823234a0c0c92c46d9936a0bd2369c635092a2ba22c0c5810ddd1b0e8bd90c703364152296c52d0db1160668c97168a5b23548ce831f219d12ae09b93c485073e64133905e848b0914141434b941e5cca141c14706e24f12111c911278906be0d787e4828706cc0d684aa81a729644a7409b8136050c14286c301a6050c04d8285054a19ec11181350c9608a47e5852c8447007c069814301360a9433d8a59129e590c15e852c8287034c101809b003e088c324864301ae050c03b82832ac2353c4a793d31dfd050e06981370446034c10193d302863bfc4a7414381a64f140a1801f0446192432180d70136370cab082830ae24f3c1dd82f1071a0d2c2528ca519b50d2e06993c50286007c11186490c86035c2b893cf07760bc4390818b0b01088e06982030136088c3698d4f1f960a0c0a89631121606a403b83c107aa223c1a5873513e24bba485cb23134d00a60148b6a8da7034c101912b0da6026c48546d381a6080c111956527a6026c2458e911235088e069813701a6080c11193d3037e026c369828527291b4e7e582831739088e069813701a6080c04d912b13c2026c11184a51649088e28380d3278a050c101912b031620ac17a858081a7088c32680d286ab0d544d8434f83ca07c44f840d3803e088c324864301ae1b4c1a7809b01a61c9448c40d3803e088c324864301ae1b4c1a7809b01a6246648c84a509a60a1459292ef16fe124c1ef40d3803e088c324864301ae1b4c3b2834f01361c7c38a8919094a1a242698285295e)) (q (ReplayFast.packedGroup 6 0xfc6a358b1085570fc415588fa989b03b40c24c4b9d56267c67e49919322335a624cffb235a017c9038ffb1c664842619cd910a7230ca622d0f108723ed24c8cb6b09762dca333c9910ccd27fe4ff95b315b927fe1d183af1621199e33389fe920b49d4482473397d60e6456d46538e7a1ccc3294397872e0e7258dc5df2a792c5609b8b150a0a2aaa476d51d11d92c56286816895ef121c57b81c103ce347257bc1ab0c5e0bca384cc1b1636304a268c4d115ed1bf6a8e93b105421bf42a1456f8ade458c384917895ef2bdc641855718e51206240883c8397072c2ae8b14824707ac0918822987b2d9c63b8b729873097c9214a7b997e337a117ca7b045e2932614cc411725309e54280e51541308e43a914b0b8a48725d3d65d22ad26564ca8ea493cb0c0c86f44c19f6a1304805488f8656223a333c66713c91b5e5d381952b561b5c4664bf3939237242398dbe929b438c65d91488d83253436041af81aa012c0d7488f911e452c8728e5b23d5223e73f888f22b129a653480e514e12fb62ea882b0d912f367fe80f920e92f26736869097732d6428b402980522d1a5d8d0bb1f52099482e4ba397a64d245ed4b459f3a097c831488f9cfe2ec48604247848e223a58bcb1701ad289e91a915104c647f2340c68128710cbe197807726a2289a59fcb3f168a349251ec55f0aba2a9a51dca3b146e156c51e4a0f8e321c4c32385d512e6035c3528a0e9683041412847cba2a2483418d90ea831b498c92e925f210a46e42f4818c848f1f2c123854f190d2cee6f98b72947328e462c4961939e258456a47c78f8e00645968b410aaa2cea0d0c1a1155e2ee455041a1974606825dcc555156d2d1659f8b450aba34b24b0c55d17811ac62b989610d612e8e2ad854f15612c5e4548972818b04c406242cf848622a2079c2cf01e52c5658b854f1629282e42285c51b0523462e280c88eff1dfc6b947e18c861f823efd4f7061d166612e85988f8f1f7c3e3463b8e66282a1d8c3b117e50b4e31d82d28f63084c3d84211842223424b2c73512c90b2e12f82ca867f1cd419f4895841e225249ec57912791f8610787e09153084c454452b8a564bba013c3e7004d282e39f8a0a974358d4b194b9b9772154c5df4b7f96fe452a5c2cb1d033e067482342dd85ba23640f293c096ff481c1569074960b2f242708bcc838724b40e14397875e277c1cb8b0487630e8c1cb83b119692d7617a8d2905e51b863708c6e96b307040bc817f09e52c768809261033642123e6c7cd17d92c6e2ab8ae0961718dcada949e95f30614b638b8695eb1c6c38a8d449327264c90646d588ce1b5483d48d38c6e527c6888d6b2b69230e17a82f3023a4ed2153c8d3054e230a1cec9df18860e745e94aedae2a111a169c2d31a212a56b5e8dc12dc929fe1b2912a854f0ab4153906c91a741648a182ab22f1166636e85988cef0f3c33b82da90c3234c90648158a0a0702062c22d059a03123bbd3d91b110e5663c8c55072a311a253c4a718461ddc62c430f90c20c3c53f8815218d29fe189831121ad21864308b1d22ea0c7c8624a3983fe29a2518ca312e5e0c4c18b917894635cbc69b916e944707fcad048f391e60e22187c315061e0c5c88849e195ce0bc24aac7e705011f1eaec87c686e70dcc53f8a81072628f24a4cfa700a640da449c94914e921662eb8401112520260f8874d26410d3e0ee834e8f3f443c8bd8321255119f62d78723144519461ea83390921134626890348c1b25543f544d18a9e157457a44c186423f3a24fc79f246110be12f90d884e309c415e89e103020a9427b84db08d62042138c1811fae09c4312827109b62784235852d0c1e48d21f4ce09144109c613881810bae136c1f482bd085e1944a9e96df050110be15e85d70e3a1c5ca9e846b05020dd675e837487d306042eb83e90ca218dc7eb931705850fa60c0931709b609c44f081810bae0d347eb953d261e0a0400988932bfa56b442c846b0be214b422f92330dc228bc57b8af9118e2bb2138c181262e08b4166826906ca175c9878011002609c43e986351b3a118c37a84db07d20adc38e8c910fcd0fa62b582c30f163d3c149c7c329fd09c60c085d7261e00540088271262e09a4137836513c2007c21782b709b60fa46fd8b8504a20a4c11a81e50716141440483c287d30adc16b82a5077211ac1788e4f07d110be0c085d7261e00540088271262e09a4137836513c20a941a682c30c6e194444984db08d6127c296842714ea10bc12885af046a0fa2217d5e308d6136c14784d1085e28c45858a390d9a183433e95f50981127e134827104de0d9424f88331529223624f937b11192c263068af895e748dc3839232952b126c24e807127350fa6801922100c248d48759237244e41ec8a891ed0b820fa2533d0d9064244d2235caa308d51b863bd86e0946331245798c569453067c84043d187a2128250ac23d122527862868180929f08d42d78c9a910b253c44291870b8246124dac039294d26ae19c837b00f9262e41184a08997132c53984c91911132e26584c714e1261690c88ab22a125361e982f092334874878924306ee47c20c0c167030123562e28dac919737ac83a42d785ae560245dd6df0ca1060645d818109b61734b384405880a0d9a16bcc9105ad03b64c580ed01e2108245dc18109b6) (q (ReplayFast.packedGroup 6 0x5d65bb8b6b148212fc0ff88ed0b1620fc41386cd0a421024205875b00fe042c0c581290f321fd43cb87db0f2a20f44058871108e15dc47c88f509be03741f686b708f503761fb86db0ece1b8c06e817506c61e9a0e9c58b107e209c41d882d07c2137c37387ff039a074c28d8533127a10f422485e30b4104f60c5807f02521e643da879516d6290425f8b7303fe23b42c5883f104e04dc101813d04fa13e428e92bc84fb3aac5b78a75031604a43cc87b50f2a1f3c9888137040623dc28b92bf09ba16742f5961b23062d8c2f685832386494419a95f9048a2f9a09ecb6f14ea1b3452084bf03fe162c41f8871104e23e447a83f7124209f409e851684fb1d6c5b786b30dbe2cd4215834d28fa2d8c89588772a6e462a03fcb6b148212fc5b981ff11da162c41f8871104e04dc03f8a7516de1acc283850b0eb61b7c59a9117085610e41a6911f28fa3f1443b8b6280ff01fc1a6899080ff01fc5b58a41097e2dcc53a958d107e209c5b786cd026e080c13e807b02aa1104221840310ee51f45b1444396e62dac52084bf222a134c5b383ef16b60f5c07892e9192230cc0324441948229d45b584bf00f6563441f87ff03fe2dbc10186032d2a3cdc544844116da2d9c03b83ef16b603c44ba92e884fb04dc10184ab225655949e9813b0a42100c471862504fa026a03fcb6b148212fc5b98a752b1a20fc43888270ffe1d6c4768b6f026e080c1fa939d0a0a434c898807f22121b74221912f00f6503c58a407f8d9a0d340b386e31f8a1814219860900fe51f488f87af0f864c4411c90da8a3b04dc5b58a41097e23b428e85070a16445a28ec6b309ba2dac52084bf03fe23b42c5883d101620fc438818b11f223d4094810b0f2a206c1f68e7314ea2dc43ad84e909ce1b7c302860b08f71684224847a87db062c094879502162dac52084bf11da07fc5bb83ed0d361c341c688a316e213a626f8b6e87db206c27486e707d904f626e851f0a3a074409e813f085a4934a4448ed8ab6153c5bb8b7111460ef41dd8b67168e25445b247358e6a0ce436046bf8d2a1afa463c75d06c23f32353c8c7146d0e3e57486a7160e0e3c57846a787260e94623410d8c86192400f868915ae03b43478c91295e31346248b87047e062408683bb11b61c9435388ec8fcf1f9c04d41438dca050c06a4cf58f8653fc5814ab99bfe220e55c888299bf3f5c6554c95916e1c9c32c48b78c6622da518c68b0b9a0764311499982b605446d2493b84c25c72497c62527be026a0a5c319029523262e48033062e098410e48c38e4224ba327c0310642099443740ada64602b4a57970e88ab01b44b541ef8b8a099422a843303dd0b7616e969a8c8f174c13b9424876702ac3eb437586ea0ecc1d68b6686eb2af41d38ac285e7266435d8c9484fb1844b4540cb8c9a193c06587190e26046626d846b06e9032e06580cd0ae204d449d40cb81960ef49898c8d0c9a11ac26d86470c9e337c00b95fd2b5a5be42f885f50be609f413c82b5295a230c97c82f702320d2417948c39ffe3af4630845f161909f6065864d2626337cad695fd0be217d423584db191a09f475e845f02be24ea065c3bd26263234326846b09b6032c15f82b9146252b4afe96f90be217d446488c310c247b48d891fd19cb0c9461a4cdf8c9a1892606c1e71819216698b885899b70f540b0824b0135095e02f8257193d32ae13b8caa99a717449ef4ca59802459c5eb4bbd82c23a7a4adc7450e9a256c1f94ae3807255ec652494387a60e5c75246d98b760e0e3c688be85170a2c1c1438187021b6211ac5a70b46250c11a4857807e171c9fc46798eca173c38986430d0e215c33c4ae1808e09e4b334add838e5474a6c4adb8ae219940e083bb266d21ce90090e120e247dc8f38873240928b6346964c917f28b456e8ae109922b6c27088bf15c52b5e1eb876500fa065c379823f2d1d22fe1ae8ad690631a5c08488be8ebf18d441847598eb21d7c7f04759977a1d645df4cbf8302195a4e3cc31138d1a0eb0e8682997747dc4559146996b126c25081eb152932b603e8339099d32ae1368279013532a667395fc994b00e410d4c9f806636ca63ec6370cda3124a798d11003625642514c4981da4ba257fc27309e50dfe2df8c7d19fd0b7615a9461056a17646e282b52d325584134827504ee094c6a782dd15fe312216ec2b50bb24c3400a82690c6e5a3c337827504ee0f5c34782dd06fe0cfc03e42dd84d219bc2ec82dd0cb12bfe13482772e324cb457f86669893252c6244b03ab022c0c1284c9b981e261264cc015003a0242646c64d030102260188088991347c47fb82652289048e0f28122990f40f40298fa899075ae43e34b0ba0a23e74132908095f3134c32186490d122c2c57c94af00f235344ac4af989a6320c57c8d109907134c2518af9183131e6308852e98df3ea485d84332151319e03e833b0fcd0f261f583c898b3175c0c04c4588da03da4fec9fd17f92ffe2ae87088e67277c1cb873307392fae62290e49407280c5ff4be7a2564f4c1244b9b97362b4a217d0f1085e3ed256fcc1317ae2f9c56f953317ed1f366098bf70f9a4d4250cc7130e323512119c23326652846107807900550e661cc8bea91e7005c4794461815611822d8c22d059a44ac9e981f287e30fc459042ab855616c247dca191421) (ReplayFast.packedGroup 6 0x186c02a801b016219140118013122604cc34686610b9a4c3c66f923303e2072c7558bf308f20fb615d80e283e31a3402a801301620a942e6930f19be094c0f88eab115638fa0f8c68d003e1a2c343861b00aa006c05886450046004c48981330cc217349878cdf0397258c47541338b9a581c58b82508163015400985cd261e337c00d861b0d1a1a2c129801f026648cc05885bf0422236c31a845b0a921f1c0e58ebd0922326c3748993013a06c40da843d19d9072e31a87a8816304cc00f85cd0c3622dc02a8013261e1a1c346868b1056072c0588ebd105609cc52f843f08d102c6346868700aa004c2e6930f003e186c45b81331056072c34585b5121a48cc66f8ebd039a05041fb80b112ca04dc0b083531a6a13420e5c0230036004c00f898b1d7a2562099c01f0b9a186c45b805500264c3c66f802300361a1c3468e6703e25a9c4c5882b12b23aac4c08bf31826296c2648c0080ab186c2e686870d1a1a2c00f813300aa22dc20485b5105611041c683ed08c6072c7339321069e5ce20e5c5b508c6035434692330816321483d874728d6072a205c8bf0e122ffc9b543ed8d16173430d84090b6a04cc415844119be0154343868d003e56c41f684ed2a3a11f40f284a1128a11ea204c0550266035466f801f0b9a186c45b868d0b7e084446d863503e248cc37487c7081622fc34284fb078a1b820f8c97703e21022221c98102820caa123ca6f0966132463d4055826e080c00f85cd0c3604cc45b805519be091c4ab80b10d0e10f400f896514fe023c04687e50e5110f60aa8a7f1341102600f861b0b9a16fc31a868d0d1625dc73381e503ba27c4b9c4247803e173430d88b70b7e18d4a2f88db262e142c123897703ca07740df42478b9a4c3c00a8cdf0d0e1a343459233048e1cc472786510d81015666f85cd02661a1c34585b5026e102498b930f1556004402a41338c361734343868d0d16007c32686450cc2337c09995a708c610f473392330886004498781370811110ead3891108124c5c285930f2a7a071400a83b7048e393c1018a7f05e110f6343868d088504ce66f868d0d16007c33086450d0e1934152861b0b9a094c21e813308fa118c039844a88fb13ec49a83ed0a8e079425087c312c510f62e686870d1a1a2c00f84f7261e004421e873d0e9224a422583ed1c0e151a225c6450d1a1a1c32687c708c648cc24d8e66887b1734322868d0d0e1934345801f087a1f1c23192331cce110e0399738826723ac3a480e31d5610f44e488ab0f8e392a02ac61b0b9a1a1c3458055262e32ac06a9317015e007c2df843f1222038a02ac01f0266015448881c48813255c47540558266007c488861b0b9a16fc343868d0d16109410194590e5207940f3896d011e12840fa814111d6088c02a8e671c9e1ba42044133803e186c2e685bf088604cc27d84f109ee00ac655808f00ad04ce00f861b0b9a16fc212813308961a7c354861b0d0e1a3466f83bf2a3a2ae424d8e672466393c268444b8d16186c2e68687003e112a23dd5730a2d112e04083be8887186c2e6868b0cb2110600f86c7192910fe98b83e111d510f649a88e126c5102e30d85cd003e16fc46d8c82881348cc286931708120d345d14409871a1dec0e288be880717346c643f78df219f413988af0a8d0fb62d79363115e1d2a1f0c13701a90e062af8d3085cf5054977406b80d60aee28480af0a1a3504755838107c20aec70e80411daa3a64764830b1c7203dc3da846d109a3adc10b943b0e0e3a9215dc0af0a1a35041c883811b620aec39d87430e4e0f4c1eb8ed51d323b2473b8ea50e0e0dac6608a811986162461542bb815e14346a082bb05cd0f86129959302be2b321cfc8b502ba23921c8c2cd045a057c286816101350e061c082bf04550e065de815f07020e441a6861f073d0eae16683d307aa3a64752832516f22dea1cfc3d50a2a267c5be439187021d0c39d83d702be143466d862487030584166822d2a990b9eaac81e7036a23c20b8c6eb05ce05c21b1c24301ad0b4e01d848884fb04240ce81d3807e04b49c683fe839b175433c862682eb0ec40ba8c5f17c20e4462841758e0a3e241cf83ab188504fe09f8bc10aaa2eaa09fc54f0e1504f603f8b68827733e466383a718c103fe07694fe81bb126c169849c813305041c040838c6a1dd203fcb7301322ddc2b88083031601fc09487990f6a2dac52084bf11da04f49ce84f70a16467c2ce92e08133020c5b58a41097e07fc476858b107620b441f8827026e29d45b786cd07c22dc42b695a5262e04f2041ca7516d6290425f88ed00fe0374085818b02521e5440d808309d2139a041cb6b148212fc476807f01ba23e447a80990105037626e818b02521e5440d8a4103fe2dc4999893f114639cc34d838d0e1a2dda04cc13f039a07443ad810b031604a43cd88690f2a12fc0ff858b1082196c41d882d107e21c404c83f70ece02cc22580ff28b610e442b86de8133146c09d86cd0eb6162c41f88710ffe10f421f860b00f6074c7f387ef0955020e366875b00fe042c26e818b02521e643fa87970fb61e545b58a41097e07fc476858b1082196c41e880b107e21c44138847026e15dc47c88f50a42102c0ba8e7316e2037428e866510b22d1c05f930908fa0404041809882eb062c03f81290f2a206c0ba933307d9)))) (q (q (ReplayFast.packedGroup 6 0x294c2ab80bd18dd04ce7eb953d05020a1c98780110eca007c34889312e321b149cd833513dd01660068fd70c9254f40048281050e4c3c00980110eca193427e871f0e4a1c5408288db02661a44b8c80592ba62afc9cd4133845a0b343b2864d0d12134c0868c6680b31d9400f86912e32135c48a400d801a15c402a87650c9a002402c86910cda072c73388bd20f5016600680590c86192438a87650c9a002400f868909a62434284810d0266065c9868c4f00221f9a0cbc27f020a51da099c2cd2aca08b4a4d827e80b30d34006856b0ae2153402a864d00b21a2433686391cce1b5202cc00d0ae21c54392854d00aa192432187650c9a002400f8691121a134c086805907a627742238c7c80b31a44252949f00b204cc45f9073073a277c1cc4133872e41ca02cc34d117a01642dd83972952269a02cc8bf0f9a1de405e8da9288a294a006c64d00121d941298055036608ec34884d3021a04cc324836500b21c841378517032e071c00695a512820efa137cd4f05c5065e0b381610502145c98688cf002a2bfa02cc13306ca1d94326800904a601540d9823b0d22134c086827302c207140cb805904dd09ce0d980090eca094c326805504761a440998365094a1bd44518add0f161c9c0cb8af91b6e09cc0b38383072e0aac3c683f084df1d9432486430c9a11042d784a502ca234c137427384560b8a137c34d02ce05840ab8165152a09bc15583df114109be45f840b121627ca02cc7650c92190c32684410b5e134c24b8db71a8a1bd40b0816500b1065e3b2869109a61294326874907a63aac0cb83bf0926250c3918adf0816286a0cbc6490c861d943268197077e1804220423b8cf61a2433686a1161a399c90c907b246a5c248d841b382660d3402a86490c861d943268009045a09bc0d9865d0d1219ac337950f08822c341c68a8d185e366c66341b3845a0b3409980550eca06cc46d816111d506ce3268643045a0b3400487650d222254137826904a604142fe85ff047e1c5c37a86f7293e135c60292ef196e2f546048c071802153c377413380aa1924321864d0012007c0d9868902661cf437987170e261bdc56b949f047609fc602899d0bfe1f7c3b7965b17a908ee324864d02661bc437a8713261a532400a94ca8267190c3b2864d0012007c11d81330d8e04145024133847619243218765003e06cc344864d00121c9c6e581332b6d08ee0d986890eca0024143827f045a041416688db02be23aa0d9c7650012072c0d941f5820a2c0a0e5c6910cda1a820d9c05503662c344c641b38eca002434891fd028719b47334133845a0b34392871711d62f7a058c1c50db101563268055072203542b89561262e255a02ac64d01aa15c432486430eca002400f80550d1219ac33686c7088206d40d581b103164c5c73386a115b62f3a02ac64d07c203542b886e51ec2192432187650012007c98b843f0b7e015446687170e4255842fe866515fe517c49b828080ab01543b2864d01aa15c421f931707c21b9432486430012007c0e088a702fa24b4b7f8043009a50ac0588d0f0e262552058c5711771015632694708013015405880090c9a4dd2004c0b100aa141466f861b0d0e1a343458253003e04cc3228661057200242838509268a1a1c057850501c61a2c0a0862d09ea17343468603003e050c39e88df070a0b1c4fd836f150e130c3df41438a0e142434380af0a0a038c34581410b9a007c3584009815e4d1428480e302820a9427a8507036606b4ad393d9019a1d0400f802b001232d473388108267015405880af0a0a337c28480e3268a186c2e686870d1a1a2c00f88b301aa22dc32c882b036606b42b686370dfe27c421e8cb50fca050c02188d92c0e05a2058c0550a1202c409980550a0a186c2e686870d1a1a2c00f84670c6a344c2df81410396385c392838b157215b41e141cb8d1604cc343801f0c36173405880550a0a1a3423386350b7e07d466f81410656344c0e5881904760b0c5ea8a5317a212fc43041cb854a119c31a85bf0cb20504392823b0b7502c602a8cdf0a0a173405881cb1366385c5bf41cb816204cc02a8cdf0a0a1a1c34581cb229607d40a0900f04a631a43db81f50282403c13990e50f36493c6b140b180aa337c12980b106bd072e02a8cdf0c361734346868b003e198410881cb069d0d7e283904520a2420c0f8c32101ed02c602a8cdf0a0a17343468253016207c44c2434f8b9a07c41a787250a0e305460b8bd70d7248da1a7c2c30a0e14b45eb423b8c823064991823b19e907c63748e170e9d02c6099805519be186c2e686870d1a1a2c129801f03e20a9445b8507016216fc1088635164e26fc99e87f10ff21fec3dc859d229e45046ca848500e64532058c2a50b6a050441584430e4a02c42dd834f06bd07c60998cdf0c361a1c3458253039607d40a081f1151a10a421b8a6d1dea3cdc70941f181f20cac68280b12af23f3a0e5c61b0b9a1a1c346868b003e19842df8a5b180218d44e695868267015466f89810a0a1a3428380e31d56094c099816703e238747558dd11f9104ce75580e30266072c0f8c4751d79072e6f081cb1c46052c72a41cba87e3b52099ceab1bda389c6d5943f1e3102c607b914d218245642cf914480ab0154011801b0026186c343868d003e02c47338425131502c600f868b0d0e) (ReplayFast.packedGroup 6 0x3a941b58c348187019c16680c71d3e0974301822d03be079c05780e30186267c14281cb1daa233c7889411037a0eaa061c15f018e3a7c06181cb1daa3c4474c80671d56170c6f082ff02120c9c2838ec883973aac01d80c71d3e019c2e182cd0b32565c42940c38186057c6f040c3818e3a7c16681cb1e223a6417f832501860f5461b807b018e3a7c53283ef01f9072e0638e9f00ce064602d8ed481c73aac0578067059a031c74f825d0c0608b41ea8e1d04fe2604071815f1bc20c54b308ec32ade3a641928b6281c73aac03382cd0396354a063c16701c60b340338603133e354c063805f03ee064470e82cb130202fc1f6419183be079c0c88da1017e02f46a788cf037a22fa0fbcd53018e019c1668eab006a180c4cf80e30b8608b41ea85270cf60d9c14081911b4211d426d8ebc8323019c30180af057603547dd8d410316312a071c2a5059a019c30183d3191a059c4cf8d53193a017c75282cb119e3872063c2cd00ce3aac2e18603133e354c02f827281870b341ea83d70321019e7678067059a0f4c1ea80c7015e0aec0e98d4101c6378473b8e9901860c141b58ce51d3d031e0638eab1b4211d47168ebc80cf019c75241d3815e0aecb7840c783a6019c1e983d71cee527c1eb83d31e9e3adc75582a503ee0aec6d0803b012e137c0c580c70f0e1edc7818eab073e086a0fbcea507a60e3c60680af2de1074e03383d303ee074c7678ea512e20afc28e41d383ee0a2403381df03ce038c4ca80af037a0b0c0e988be83ef0a240338eab057607dc1cf89951c3a368440680950f6e1e1ca5f818b09bd07de0338e0d059a0f4c1ea8ecf1d4a3a64061836b1d3e0c9417d8c3483a70d7c6f04191864a0bfc60f40fb811a023c015406783ee3b3c033837d1d5611d475e868d077d019e0fb8de11d9e0e34166822d07aa0df403380fb1d3206440618e9f1b0e0bfc1928d530136147c07c8a6483230df40578de101f63a647558e1d13020c2468240fb9d560f4cab78f111d863b5408585c7267a1fd442680fb03a654fc7f340fb86420c6470e8e9f018709dcac940679d56378401f83e5059a07b43a6873b03be0f5c14d8e7706fa064404a82fd0d1a3af407d80c30f061e243fc933d1daa3c4474c81092da6019c21f8eb086fb36841be80e285fb3784057819105fa233c4c042fd87ae077c0f6829b1cee1734755803f07ca0b3440987830f121e1c3fc87b7267a3b547888e9902125b4c033805f1d62354cb2f8ae104a6086e4068e1c83ef3b3c75581ed03be0f5c15d8da10076372c70e8981073e172c10d87b70f0e0a6c1c88e77077e1ecc40981f705f90efe755847908de3b2475b87250d590bf66e5839f0576260470e8eab1f920bf421b815f1aa50bf61eb81df03da0a6c73b82bb1b423aac6e58e1d0b960e7c01d898104361edc3c3881303160e447068e99071a0f4c1df82fd030232ea005c0e30576276c70e800b062e373a005c2cd0bd23aac6a089db1c3a038c020884505761ebc6e78da726220c9400542fd859a0c9417e851f87aa0f5c60f8c370d0630fa28ec38d181a0e3a28dd39d191a518227ec31f0e0e2bf2278c05f2da513b69a48ac28467042c11944e98d2e502a273c19d033242f2118c199006e042434b836b046204b226fc3d3071e3a921afc1991d4908e61af90cf00623f62005cedb001608e2048c09109be54f47da44df8122094c26f90f11fae4f7c9b840918bbe1744860809121e1137e0488fd721810246129826504b23ed486c80490121135e01e859d2aa21dfc3db449d8906134a244c5c32be112163a48c78835f0aec0d744118b5e104223ec7450e6903ce1fa89c680e301c4079447b8e8618ea22dc64b18b1112e1008a2288870ce45c0433f8e8a0cfa220c3d313b910fe1f89728887b007c33b44118b4e1d2a205c38d082110263b28db680e717cc03943f7863244fa1caca7b07290fc6004869087c7319463184b714d50a7e2bf829e8387005c10181c2869f0d3c5ea43e1818222fca238a3e874b5934143437598ca4f5c62942f586ea2e5c5bb83a515a9090e92285bf04860bd21cecb85163a423c0cc9108853718dc15b96d705350e6632680090d0e55a49f18a310bea1bdc46c863e872f17cc1c2c00927c50e0e67c855119e10dce2eb936086df274c859435f806600f47e14347868e1d6c3ae8cca868f34243b18cce85570dccaf084c9068d01160b382ab0cea4c840f581dd03ca126c2f985ff101209fc02241a5899254e40d242e397ee30045e583ef182501162d685a30bfe16cc1a481e9008a32643e285b30b5e16b42d1865915ea50dc17194ca869f29ac05d8aee855719d499081eb03ba079424d85ff101216cc2d685a302ce0d2415581e90f8a010c2f985ff054a4634233807719750b8e6878a18855717fc2f9827e84e7097c1f1426f8cae06547b08d5901a90246036809084af010ca0f423b8d1a18820e5c5c50872095a0d9c4931ab9065e64392df08664b22099c68d2465043608685610ab62c82086cc711a1501d64d98ba708561bb202cc5e91415015611682cd2afa01c403a88a4801b00347eb86492a7a0024140864d00b204cc344899d0c8608b41668895050e4c3c00a80130022100402a87650d82065c08684d2832f08b416687650c9a53cc633897f2b0216ec37a81c50c5a22fc6528bd517b2)) (q (ReplayFast.packedGroup 6 0x338c1d181e918821b7435e458390c60acc06a8ed707663a9c34793e5103e05d21d9c0d5036a378c9a28ecb0d1a3b4498b8ead0766558470f43b3864202dc6aa86d104ae094c6228eb885673b5c20a88630572028442588dd0d1a164c1598ead1aaa387c768804b0766378a20ac4db10c50ece19080b6823f15f42bd8061085a1052053c0a70765040e4fa88fb1b8e37bc58289fd010a037c0818be3023e2fea2bfc15505a64b722aac6dd0c2a23122a8c43f08d107a60fe9674835b010c0d681e8829b007c09a814d04b1152600f808f011a0962299c01f092e01bc12c41df83fa077a293c33106bd002e39080170015148648686c08a3f41840cd91a484bb467c0cd90d084ab3fe4901843323f1011602295792e71073647381cd04aa098c83441cda0be0974827400b8016073228ec00b13310ece00583b28a2b002c2bf4511801619e227fc00b1461137e0058c7c86ff002c1bf44d7801632d2267c00b1959131600589288133002c04c44918016319a240c00b13c111f600589aa88bf002c506444780161b5a221c00b121d10fe0058a94886f002c4d8442f80161b4a20bc00b13d11026005840887db002c6bb43e7801632ba1ebc00b15cd0f56005865287a7002c22143bf801623321dac00b12350eae005892a867f002c19f43a98016222a1cfc00b0fad0e46005880e8717002c3a84387801625621bec00b122d0d7e00588fe8493002c124434580161f82198c00b0c210c9e00588b2863f002c2884307801613fa180c00b099d0bf6005849085db002c20b42e780160e1a169c00b066107ce00581f283d3002c0f442cd8016323a0f0c00b03c1076600581d88283002c0a0411b8016046a03ec00b00f9019600580648597002c3b286f503b10aee1da82ba8593136451342bb917e2804501429f857e0a14118829f036a2a2c09e429f803e296214dc29b23e60c7c87b8fb7087243f214dc305060e43ca14bcc9d19b90a56b1f8ba51732156c5cf40818c8a192c337801f051e51cc9a081e5047e16fc04086a90715097e004828684b3002c10187bc801f285400741b7868a3362087c20f016724341b340558462094c059922d04be4874b13846d247e01549a2921104b20ae44b580630302323422d864506520b9c08790f1036e288212cd23f268a48448ab82531ae2035487881ad06360a5412c8062852b002c91f9345242208c402a8253069a14bc26d86d10d12402422f966d010a29a212fc0b32aae48b498b8b0b08e2141491f40b384be4874211922507ce555c2eb80632012018498b8b0b0802024414a885b223a049498b91570066175c102823104a64c3c0088013002a5b944a791f11706042474180b32b4a28ba14ac25f0a0a487212fc23104a60a54005806d041e152c64c8d9d126e1254840847904be48fa14ac63507ea08c40318295021e0584878410f87ea018c43a8231024a043c6458919280617dc91d410fa2ae08c414b810f23e10a5e2ea820f0d4a585c2df87130e32041214ad6fb25dd09660218294846308c412c8902852b002c0b181e88513002c3f242738646071a12fcd030fad096e101893284b3094c74a8231a27209641189561210108c612c823104a644e412d9643273a46bc057825f134a176477994610a360ad4114842f054a475c009819904e611d4b1384c52e565b94977881f193909ce04a80352aba0b4c3c185950f824ea41b4839484bf094c6ee913884b3094c89c82591de610ba12cc2312272097c12c956120c5096613982590462094c89c939d235e0a246ee89a4851310e42e1831f03320b22139c23104a644e49ce91af0872170c12f85dd18ba4f545a284f92366042c15e89a503321e1212dc26704b646d2118c00b201244e41298fe304ba590c118900b2a6a01345a28c5d054a5044217939d1ffa170c28d8ddd03020ad44d28fed03320254169847520061a3c344892a8463002c804913904e610bc144804d168a005400982531fc60974b21939d1ffa170ca308ddd054a060415a89a51fda0c7c0cc8231012a3fdc169847d08ea11bc23c90032002401c34786890c790a2612991390bb208a2139cfe3201209740b0964284b3402c61c91b6846b09a411a822883970bb412081ca81bb53fc22380dc843702f456241f793fe2f5462983a915dd07b6005829e83cf02f42ae84810b1501ce33680732e71077e30988c683a7059ca8741cb852e0a545c54191811a023c3154169a46a47f491b805b21d504a691a85e72441038eac884da818f1724061c32109ad019e0cd81288017030c467806700161d0c1e9873b1d4a031c7f582c6818f002c0ef81e70a1a2052061c0c300ce3b52061c0c71d8655bc16680e301863a7c116874902ce0a0454d40c7859a38740718ecf04b2031c6f08321007a21143db879b0f5e206c005869510de24fc99c85590a0a3b22071ce1d018e378419085c901c605a474c956f025e3b0a0b4ce1d018e378407183210b920424aa840e3801655ac45a40c381863b3c063834d001607b40ef956b02d1031e286800a81870f4c1ea80c31d32558c0618e991c1a3784ab78ec300163b542e086dd06321afc43587b90ce23f5c70e40c38016030c28a8ed50dba0c02061cde10322019e285800b859a0f4c1ea8067018e3a7c12e80c31a8236840058e990576074c1928de11cee0bfc1b68ed52706) (q (ReplayFast.packedGroup 6 0x14a46448cd50d2e4bbc5f593010646502a001c00325b902763728b408077066c876403980121872000c03b000200e4026c5cf0be618740049440800300ec0008457080d00ee00083b10072013401d95251e6500ee01c84f9000201347b1803b023e02dc71a404d813a013404f803b0072028c0978f171f1624ec2878e14825f028c04e804d007602de1328439006a15e42bd8ec511021fc43fc881b0f0235cc27240a3813a013401d811f0072394c72380b70a1e3752026c0390566013427c8f42809b0acc7a4803b023e38bc13285c5013e3c04051803905660132051c315025d027e1d1803b0072027c3c9816110fe02dc215409f8072028c0b0809f1f2638540d984f91f1506ce08f8e5307625a7c41087f50c3211b40d98f72813f058401d809d1d8a02dc04f403b823e00e401d81d502ce352421681611a8618643f8881b2d3e13e46bf41d580020ec40ea8d5f0b72028478241d580760c2c2e1811f083635240ea823b0f6e1fdc30c842d8f4a00046b780a31b0a0ec423681b31ae908ee01c88490475106e185811f0072106c298815f10fe19c43d7881b2d3e10ae27c848e8837000420d8dfd0616047c000841b1c6a00e433887af10365a7c27c8f58883702841d8430b8076047c00083b11ec6362c729806f0086172cb33815f003e000c1298e1502ce00ac78b8145820e227201dc11f000200e40a2850b1e6638bc01d815f02ce201c6fb8f010f7219c47a44145876200e4a928d688143000c050411faac20ec205bd4231101028600f8043014100ee3e483b1003e010c01d80a1828a583429984d2813f00e42bc857b11021fc4988881b09ca0c2c0838de916320c8c19a80a080030004762809d89f200e2001c09d013e0e7a000c3b10002013c2ed80388003000c01c8001009b143c6fb400180065a7c412881d0f3a1ff40268e610afa15ec05b8f491a72179c6b4841b02ce57e40008f01062a38ba05bc4570f9102866108dd88007000c3f8876910365a7c0504003807215e42bd80b72d3e139427180030b2e0ff4215842d023e08ee2878d42823f057c43f84571c2902de40e87fd0476028605b804d00720284b568e6502be3762050c11f08b6362c21580a088b7115c3d2423b903a1ff408f823b08b61e9422b8d8a88b708ec40e87fd009a00e422d870f1cca1e4a22dc23b103a1ff402688250f720ec422b8e712bf2059c0368e531e2e25ac2e582531091115e01c868d082b002c65443b1814610542bd857716720ec46d18ecb0336378a20ac8630762028c01c81c50e42104e26d830729cd0ec62878038874700e42858eac843f0ab418d821e8143104c0508d8a86171a7408984ea8567142c01c423b88560acc36d40a38a0e00e2050c57d0af65a7201dc0a3014200ea026c57d0af6534a01dce852d6a3ce201cc03b1d5a00e476b85c7074601346d141938d1256aa01cc0391d7100ee01c803b009a3b5c185841503263b5c026803b061600e41d88fd704760ecc729423b88ae1674129823b1da1115e22b868d1da1115e3d787fb0bae1dd46e296df1ee65ad47494415897237341d9c68d2dbe28b21d8c3b10a1a364a1d8c5d70afa15e47eb840110fe38547018dd50d1a28b411d80970b92371431482531bbe115c15489b5100d0c2e2868de31dae013401c9555002600447eb85d72a7a00ec2bc85770a0a0c2c20a83b11c760ecc72644158af215dc6ba8d85076711c42b243b18af25abc3d7881b26660ec42bc87af10364ccc3fd96a308e213dc7c3430b8afa36ec6cb8d3d2d5e1ebc3b487fb1a725ad46da8d9f0c6e371415086590dee0e1a0c9c4af032614143b941938af215dc23896a3100a208441a81932d4221fa0c9c5012d56123a01cc8630c6a00ec0268ed7145a0ecc2ec85d70326368c7688e1f1d5a3acc01c830a876718d451686591da21c141d98d55082a3ab42868fd709ee378c70f864f1d89105631a8a2d1da215ec2bb84391a010ece2bd85772aae029c75684d51d6610ac68043b189ee3db21d1c46f2d46200481741e98b8e16a49af87f30b3621420c7c00909fd00ee0268ed7031e0ad46d18e791fae3ab401d85c710c607a475c8f3109b63acc3468ed1061710ac2d482b3a686104a0f4d6bb205d063e0268ed7003e0a942be85790aee368c4318e1f031e07a4765847108f23ae475686352aae108c2eb84011aaa3acc6f1886703361ebc3db8769106e34e42b38ed10e0a5bca0f4c01f1b46063c2828ead08de3ae431a82b3064207a46f142b38af615dc64041e990c60c7418b830b1d4e3a8474d845b0302045c23d83a2831f172401c8863054a07a476585051d5a50fc6f182b31136063c753831706163a8474d845b0302045c23d864507471a24347852085671edc3fb83fe83d307a475685d70802378c43383210ec107a643185790aee221c3f887f51156341440d8835062e0c2cb5585631d423a6c76287051dd617dc11841d583aa35241338e5283ab098c1308d8a809b10541598ed710c61a3473c8ed1009a0afc98b82c11c3e3ab4753804110be1ebc3b487fb2d6a3ae40d98eb3016f10ac209404d90c61a34768868f05663b5c06a83b31d4e4c5c75681d51d724d94a0f825727ca207c0268d55076202dc70f41d590c60acc76b83b31d4e1a347688e79015e2ab42bc81d50e5615dcb5a8805109a160c68b8aaf1836) (ReplayFast.packedGroup 6 0x2442010c021015e15c403e80050ce60fcc05c8d4f035204c409a83cf03c20e9205cc5710042324403e80050172038e10181bf155607942a493d2817355843d184b12b5a13640b440af840615c403e8005003e236416d823d03ca07ac0748371044606fc04782888043080c2b8807d000a18dcb7f8021276625b40df81e11a9e0e92052c6f70c0d01f608a817107760ef403e80b902c200140c5871d0e2e038c3658745099e02941958a75015e12941a68cd50cfe129c62d81fd14e502be071874502c201f40b8872515560ef410181bf015e3042052c7170e3a1d142678725065602942c089ba814b1c94129801f0e0a175c04183910b02029446b805c81c705c41df80e3022a05c403e83bf0cba0ef4392838d237a0acc586823a82e301f40b08571038901f608a80b902c2001412982710ae201f438e93cd05e6080c0e082d302fe212c9b2817080fb045413880b902c20014129807d02e64f9417e936505e61dd40b8c4db0b021ea40dd407d822a09c40b0870503161c5c0d881d500fa05c42eb884b05a60cf422341d5822a09c48de811504e20584382818b02e106ee91b90eb243207c48a8417189b609bc235814da3da48dc87581d7243102e605c8115801a0012067c05f1b7102e6002827704ea05840c582710bb24c94b4c801508d606546e284db295a0bdca878bce814b0c2c91a923722a243ac0e385c1007a0c8441891ec80d7002437d405d990a1ba491b915120f6489c2e48ae2804302941054005826e0014035871d0e2e07649cc800500d61c5c27f400580d61c7402e9461000a02e403583bb00ba080c0a3814c800b008400280b903b627045d38b27019e016c4dc40cf80d6076c59389c106460eec01781150656033c1908a67266e41448a08fcf040e17a48a9809500be0f24a72411580d60eec1c6870503162d9c5b98b6529e21f8c3ee811509d205c2010c00501720c8c0ed806b077601740c58231019e008492a89c1174e2c9c0dd802f09d2018c19a8c888377270c307402183b602e411880cf000a01ac02e802106760d0453a820303aa02be1dd814c80430efc03540058172076c03583bb00ba06c40dd81ab00420014198962f05aa18ba002c00500ba01ac1dd81db017206c40dd802103564e5400f87172dfe110c1df83ed090a324497982c8800b076c05c805d272a01ac1dd81b10376008406780af06460e34382818b16ce2dcc5b282010ec653c43f187dd022a05c411290f3218243c410b886510d61f3c3dc8005108908960848225248623448ac422589d200f41574171a3e6437c8a285c90b3a03243da81710ee104561dd8b65071a0b8499b93591ce62dc2067c32b066a1e8a010c231015e0e3400f80cf16ce2dcc5208b650042080446c844316b6328ca468b74819f4e5419587a3266e0cdc169884b0a2d02e6035838d00ba089439f9461017202bc0d881ab0a4e08c401083670f45008632e8b6716e62904a7887eb0fd21e4442e811500422db43368b7481730174a30806b0e4a089439f81db07761c140c5824b019e0d7c92a802f003a27045d38b2705e2170419588310171092e0ed806b077601741188203037e05fc1bc93c9049d08960ed806b0776017418082250495093e1958b6716e62d945b8944d16b5092e18094610e2e0efc195824b046223645b98a4116ea2d941458b5a8497092c2fe824f0ea60b62112c691094a518438b832b00ee0d9c66b890100c5076e03583bb071a01741a581db14c2295c52a83db05261f8c17093370fba39cc9ac8a5c83b701ac1dd838d00ba076c5fd8bef183a07f43ae92ff05261f8c17093370fba39cc9ac8c1a83b701741a581db00d60eec1128bfd169a15c414f836705260cd41188bf90c0629f45fa429380ba0a840ed422580d60e34a7887e30fba01741a581db077615c414f836705f20894b4c832b05c24cdc73983390526198c605433996a62d2a17cc33905435184195429380ba01ac1dd81db069615c414f836703fe0894b4c832b066a08c4301866313ee231a112c05d00d60eec0ed834b0ae20a7c28b93370cc613841958a9b180612941498224853f1e8c65e969905f1076e035838d00ba2f4c5298bdb29e21fac4218bdb17a62f5c261949c80d70174035834b00d60174a3082f317a6294c5ed82010ec64d6c3f5884303b62f74266954283b72f6c3b293e517ae2f64261858e80d70174a30820300d6076c2dd93fb029b18dc28a82a080d715c402e86e504065184179801f114e4f3412c8487009e5bfc03587650e4e1bc45dc406b8b02136c4c9405d874601ac02e80c58c9a136a035c0cb10b201ac0628c8d053d01761d1813502620ef4065864d10b2007c02e840710460534235950f246e48341d89234829b05340f096bd0f55101e979920d02be48d491b950f0763400c0b091fd04ce0c4c5b443a38196193442c8c8d08d6136c0b4430ba2a243ac24f923685671c8438e8725077a0eec0ca846b0566372c2ec95612d324c944dd95ab002a0b9a159c47f22a252ec649423b8b0229b463a967718a907567e88ba70dba26fcb0f41b38c6a007c32481b30cda19a422e84612b6106ce32683f107161a42097d30f0135009635a84b5128e33445418fb1004a20f40e78c7e823f043405bccf3021a2aa40868b1e8147342c5498b21199630243ab8953039e259a04fc32b0462))))) (q (q (q (ReplayFast.packedGroup 6 0x175c9878fd70d1e45448ab9051012e35ea048c5d7261e004474884248077142c286809121e6022c01d85d7261e004c7eb9557005e25143e180c901da5c3a064c51302160fac4e0908300a6490c22687af23b213c48db4091811600ec2eb930f0022555c4a28fd7012204541298063046214bc2fc8329077e379a048c50d208a00ec2eb930f0a1a142c02980c90122108c875809788ee0782048c03b0116172404880c90a16175c987805300263f5c2869557005e04b42698483012e11c48744097a1d2025c2928451100e1ee410e844d06560a947228b26825b04b40f090ea825b11dc23891248193251428690f081231434048408b8076175c98780131fae1434aab802f128a13dc2858199033e032409685c9063a5afc383808b10d621bc3dc889b1f2e0994826412da1e6139c085831b025a1e643da8201042e16dc10f85232dca4b4a10bcfad04ca42fa100c31b2a52211415690be8193142c7eb850d128a555c01d84f70332067c0e290e30216080484e92ab204a066c2e282650036032423b84710a5a108c94e4201928a3f5c08a87c31fa9067e0e28201033e4154361801b08e227642119176840343cc28f9061003611dc238919d084646520cfc02f0402435482185c1033e006c23b8471042e108c8664201811606742e0801b20be11dc238919b0846464a0ccc1c507d6175c98780131fae00bc643822320ba45ec86991a5234637d40cc810b0d2a17043ca801b10364ccc29196e50f86464489e809708920802111c2230d761e7a111c22321c6279caa392a88447088c87992e5217a042c46a4223805e1724877810b1ada36b43cc90bb0f6a182201dc4f7247200ec27b907c807713dc01d847708e248c427b8423245100ee4a284f7247613dc285923d044613dc28682250076006a112c2250a1a13dc0c581c521da001419096af11de1edc8ea82a90e71089627b8fd722a5088e2eb930f2aae13dc2858d7a842f08e4867808b22f1080610393aa83e32a7467784c91a29078621d841883b736f46ab41a38be600e2054c1a30151075e2e696ea83ab227c92d40398072188a0e4c38f241d069e0d3849a83874c443e78d7d29c9070641982868377007c2d185ad06c506c615e88c2835f18c4286809a8353131caa140a9873a006e598801b158e2ca43668a371626077c58f401b80362c4c59680a90d4e2cba054cb1316622ca43668b2d08962bc449c800d1665006e5898b3106ba2bc2007c00f0c6e53cc0548d110751003e0d781a9000a18dc14e86f7094a53cc00d80131ebe4c940d8800f046206ec0e0854d11320c3c5b98abd168e251c5b341c1800a1e3445f8abd15862b4c1ae898e837706bca79801b0c6e0a7437b81b1001e08c40099325035200140548d111ebe1c843d18abd14822d1caaa839f16d202ec46541b1a9e6004c99281af035218dc0548d11073e0a1a0d7c637145906a631b94f30152344417640c38b8209940614173a46a099c801417180120a020aed1fd200643ac90c893b2461054e2ad8bb6829f2da45d283a7171d05363ad81a4819b193406641498086599a034c0690945051e39080f4826b4b54b309128819b001406a4057819a015a08ac03d022904c60e483811562154c55b411988fa0b9a08ac59d0f6e1e6c3d7881b064221bc9998559267103f692090ef22aa21e491c40e98992130c1c140e3947628f4b018ab681971dac53c84c901f902e618a8c96816f091c1f140af8012002e2e796ef00161b2204ed1711a0a49ba041c0b7197101f65298bdb178e07fc6b3958c80d7171c1ff405d833643aa007c105049900160578203000a175439087190e3e020c02e800f003e04dc36293cd114e2bdc04e82d3109601ac368813d00fa08c41a28930815f0014390871f026e071204ec7130e32144421b408380ba003c62e800480bb003c002871f0e42017411595610389017602e80050e421c7c0e285d50e261c6400f80cb0105017600287210e3e003c02e8365028e06bc04e405d800a1c8438f805d026e02769e793cd114e152202ec0af000a175439087130e321c7c007801f0172027402e80cb8a22046204ec7130e32027205cd4ad000a1c8438f800f003e02e411e80cb114e50ac4ad82da8197053c1b840b98f7652540f58371114d02be00285d50e421c6438f800f003e3d7cb7f863729de1a94108837f047e017413f400180021eb2020c04112fa452a020c041007a4392041c161004101f623584db0ade3792035c94d08162794860405d8502054c0ae88a70a920a02007c64d08d6032c26d8859191a47f4002801f141e1c7c1de807704421dac666950f00de05540af88a704b1001603e8005077a032c326846b09b647f491b92351dc24832002c571000a0034057806b00fa003c3d180b9293e0014129818b01c6020c98b858109b60172071c06b001e02e407193370cc9038e03580af269e01f43d1800504a61c140c5888f0996136c0a640b9a95a0eec7af81c4815f01ac03e80052ac2038a052c7b1029101ae03e800500d6353c010c15f050d003e03e80050ae2003c01080a501c604c409a8d8f047a02bc0e140a5801e0084002866f00fa5584777800925ba0a1a007c2030ae201f400283bd019608841f994a3001d00860528020815f06a40988135079e0ea2052c2030ae2007c0be94ad07760a6405281c1205a) (ReplayFast.packedGroup 6 0x1acc286850521d6324c67d923280bf00f4801923514c6220490c850d0a0a017a035d2372432171c5868af3268e01aa04bc16121d617749ea81d9036100f60b3803c80b74544875805b0f960c24a3791ec80b748cc90c80f72b322c343d4819d185a483201ec03d2ad6016a02fc0972465016e01e850b246e016c8a885c902be43ac8fe8319246a19c436e87b5109a1afc27b923080b72c6c01ed1fd02be43ac90c814b00be48d4023805b23da00f491b836d0bca46c201ed1fd02be43ac02d814b2432017c2ee80470452044401e405b82be43ac0a5921900be016c91b81692a6d016e0af90eb0296016c91a405f87ea02940af83f5014a289c8a885cb23fa400ca878287019e017c08b907b161a03040dc874f193d0306060821b2699045e51383f5014a543c143804b0a3a00140da814f2419017e801805f00c204a2067d1510a060c5c10040a5944e47f4875877d037d024e2e681a280a3361c0d64027a006083490c860311021fc43e0802721d601440b791ed022e033c8fe8173081e46c40d79237045650442ee86a525fa533c15281cb067e10f412080a506d2090c8e980930c520a320d7c8810fe61db43fa884d087206ba067c0512432220421c8603006a08d48d88231019d05be01390eb02de07a60b091fc82df009c8759219200610e4301803502e605bc0f482018a1e48da0b7c2fb1b964832013c125043a486480188810ff21e0401391fd081e161c094c16f2361009e90c8201024a22043f8881b0ed210e43018035246e085c910812900c2554c436821f24624ccc34a8027040e08244b491b123a62c941348332804f042c241881b2b1e009c049844f08ca489a10fc603038e17dc19191b104620baa100c5070401087610e923721d647b408492190c06543c2e18bf10f0a0c140c5920d270641ec15e88bc843b43ac8f692190c06543c1bb421791021fe43c080350c062cdc8d882311f190806100920d270607640f34201a4660674ab081b0835f014436e92e7035e1424919405b80b647f201ec03d236107a636e81e883cf06c491b907b006e049491981e7164a48340e2870709fa176428d94a904a609dc1349003246a46c42e093f9246213dc90c950f019e221a0f3c51924322c346ee8d2f04a609d413b91b12006543ca8f41b1a0f600dc28381e70a162c3490c97111bba34bc0d8825304ee46c433d92352a1e5c1a0f3c507024a07142858b0d00350766092805d0a0e48ca0dbc14b1ffe05742e7921922a207648a881250f960c248f68721058905762e6814b02ba068c7ff415da46e48c40a5921902ba06dc8a8832103b339fc12993df044d06de085814b2006486401f83e52d1a174c13b864727aa3ffc910907b0b0a01843f887f92da61e748e98df5056248320aed2192462042c09291fd02ba0fdc8a881ad9ffe174c0d1414b82ce47f40db9231038648dc18c9219021600fc0a981d90a96058c119814b0a46118c3d48467035a2baa0ecd219246e47f418c923104a609e4b309150838702bc20a41b789f2361c0b381b7136e17d401c41b7a2a2486491b816723fa0c6479b9221124200e43d785f5262246c40db85ed04e647b20dfcde5037e454490c8e7f2af233320dfd23523fa454490c89210f6a21342e5803f0bc206fc91b86dd0aaa1af433d87051bf506fe8a892192cc213e4918416f8f86488201ed1ed05fe04241298325007a400c01881c30f2a04aa01ed1ed064a08b41a6810904a605bc13f9151007a3b6c91b850b036f0c9417f921912421ebc98885ed1e6e48820b7c279246a47b40db8603069a08b4142827f0a0e09d48fe8279246a09ac8d891ed036e48cc8d891fd23da0c9417f850b243200fc27c92310d3a0ba4172940b0fa2155c0b741b786da48da0b4c279246a09d409281b702d248cc8fe85dd01ea00140068721241a0c440ce8a7516122bba0dbc27904ea04942838168835f1c1c90682bd264904fe54c8a35152629ac5418a970d721c4201cc5cd0071003e007800501aa08da007c71b0e2a003c2e6813e801f003c38d87150a0a49d441480c5863e55e2007c0c5035e003c55191fc835f003c38a81af0a0a49d44148387083a55e20d7ce6723f9003e26d86890c921c5439280170e36190c48680cd09a612942b5800d189a003c6ed810283331e8c670405d80ba41ea0a9c5ad0b4a00e209fc1d90071038e733846b0a0a143427b850b007619b4a7f84a103ca03bc09f9363019207942a3873d2656547498b81dd037e00ec301956b26260024a328015035e27e41a682ab02a62cfc0718199010606dc4de81f103c31b340ef4199897e04320a9cc8702a6076c0cc819f097610c411791c4833f2a5c54c8a93150634cc51a4199810a130c4c341538106309c04289bc827f11ac01d812dae7219b444140fda11e4234849811520a5032647485430a8e07949c288ae812f48c491b9151022a43aa048c13f1752054c5dd408ba2524a0496a903925b20f3496d403ba62e14142858fd70a1a175c9878011011600ec04884f7084a3a4415280fc8077175c9878011011600ec048c71d0e2e131201dc5d7261e00440459557128a13dc7eb83f5012200ec06487c3179208c414084a50846025ca8e85451712290c4e78ad5178223f40f3409787ce0edc3e3403b8bae4c3c008803b2aae251427b850b012e03266fd8424812f)) (q (ReplayFast.packedGroup 6 0x29c2d1804302be55e40148731027900a626981850f4600a2074c64b00061754118804302be029c0bf95a5288615341c687a3187902b6118854b01c2367401585d50c96095c31a854b08c6057c053856d2b49029e05d83e100bb587c83840439ab6076c1ac402b8c6a029c32c84630056026c27b8505080200ec02193d326c62cf42a340438cda1a3431884a0805718d405384632aae00ac0c780af02be1a62015d5570c6a029c2318659003e035c0af816302aa00ac0218493092a105c1cf823102fe062429f85170d6615d4056953700b902b65d0965a8087029c31a865908c6555c00f80d702be058c0aa802b0cda19ecb348047008608c407480ad18761ddc17a8077031903a633680a70c6a19642319557003e035c0af816302aa00acb3480470462010c16180e903125c941cf807709322412074c38d0462057c00f80d701d256942a6832e81d308c45c481db004d00ae00f867b04a609fc047808d057e0af415a802b085e207c12d82cd058e12640c688c10ed5038632480a71b3a03a400680e081d3193457640a78026029c09740e18c9a007c31a864901ae19b416f9705094a03340818077001d017613f807b0cb2007c06b823100ba2e245218a1f0eb61a040ed835509d9037e02d851680d701ac733854d094a11ac06f86f50cda50a40708459003e1b1436382cb130503863b281b30e4d037e06f84c9098625e206fc0df0ab612ec54c40df954e2a1453681f101c22a92035c06b01d20682035c0df097613240358a9e81bf037c678806b8aa601aa06fc4c30a9e2a4205dcbbf0176017602e8ad301be2e340b6814b178a0e843aa8101149d037e5d6814f16c2052c5e2805d15a6293c06f94ec829f052c5e2805d097a2b4c1478b95075a293c6488bb3096e31da0a5c05d15a6052c5e1814f02ba2d5c1dc8ce9172a05a477b8b9b2dda31da0b4c14b1786293c02e82d115a5057602e8ad302ba15745d6415d82961d645e1805d15a607ec0ae8847282d05763f690271729053e5c68b9500ba2b4c0b68393149e052c3ac805d02022b4a0a5c64d01750406a1c8bac817701745698b570296293c5d684c316ae0174569855d017607ec0a794b10201053e02e8ad3039e524a0a5c3af14e901765278b95000a2f1402e85ab175901765ca805d178904ae3aa92f082532fdc6098a1309c104961718a5a8233275c1cf411797562ebc048855f1cde006a088c4330659033e06795571c5a14347eb85d7261e142c08884f7262e35ec3478689002a00ec25281171602228412a8367024a0cac08c82f2824b335c0428a6c822f033c71681112aae3f5c12f834d0bae0034987850b0d1e1a2400a803b06ca25e4360969714da31cc3318c548223136c06740f7800a1c843c6801a80b3016483340e394922eac5d78091175207fc37389ec819f038c01340c18dee243422040ab83f207f451740a59cce009a04bc4db004d0196411802b00ca4c8201bcc3120ae00dc86440959a160394668407d8c6a196432a871d036501ceaab8cb680cb02ac0324069894a11acb9c8e66801f003c83882a51fa248042ec94c921c2066c0348fd723ee11e432b806b800a006a034cddb00d20c1c9c84069a0e23f440079201054a1764a6490e1033601ac627806880d7001400d8fd708f247da034c6890d1e0a947e885d92992003c748882b1fae21cc04d88a91161003e83882a5001e5b449018fd12396176404a86590c5218d48fd850523ee2b642e1902f0fe21fec24e845280bb0e9c53a405b894a038a028c06f00d100f603e8a74804f00d427a803509ee016c0268253007a400c90c802700a248d202dc035012e016c02e90eb22a20c840268253007a48646f28e7f01263ffa02fc3170dba3a22026c04d21d6017627d8034809b00f4092803500ba45440268c9300be13dc6f2405f814a00d401e90030062017c3cc805d22a204940268c93025604248f686af0426041c0399151006a00f427b806a80e717ccb2f85bf09e6107c22c8072814b00f402e9151024a0134649803509ee17346f2406ba4323ffc73f81c7044e0cd46b2405d807a049402d8027246a174c01a84f5125e366402e405f80be00d4035809789f248da035d1510fea1ed401e900300621674531822719a648642d487c31ffd017e3fa803d200600c401a804d246e13dc01e9219004e16a491a8fff0ba61f0c323809b2cbd016e27b8034809b13e401ac03d006a48dc285804d0bba009c91a805b125e00f48018035246e142c0268027246a4864283825300a309b48d880512a3e5584586405b807a00d491b850b009a009c91a8277012d013601e8035246e143c28592190a0e48c48a885cb009a298c02d404d806a48dc287850b21d601340db4035807a017c01a915100d61434875859d04a6298c669822680d700d48a8805f0d6600f403590eb192605746f2406b807a400c8a888c903d100d691886950d6600f48018fd72432009c01a923502ba43ac28484ad23fa1acc6e5920d06265584035405f80be3f5c052405da46643ac02e81e6814b017c3db87f70d6600f48019219004e00d42e383ff246a0574875850912ba0afc586405f8f6a21343db87f70d6648c401e900322a200cc2e4805f014a48640ae83ff21d614249198b0d0f525afca1d920c814b172401e900300661ed442687b70f361ebc40d92310d2a) (q (ReplayFast.packedGroup 6 0x9a48a4401587e200241a68015003a015433382c701021e8404a852b1e620704ab0890907bd025600481612aaa3f5c008817105e6070424887010a0a13444e540559ff648444d384330076482200ec009078e0f0c15e8081038214ac28284f72a3a1f1c4e54015894a00241b2825302c219ec1a6801f144202ac18086c102820054083801d2aaa031c04089251e56178402a837b057a12440b8405597d2484c839921121c6481c2e083fb08f22fc402a8094818f0f1c99292131ff6438c06391488157288405583c701aa0c341a790728157288425280c914ea314c5358aef18c20a44055860d2bd1032618682bd065502f683989a307b902de22183c6815305c415e894a80e716ec03940a78b4a16d431a8d0c807f0ecc013815702ca029c0c780930dea10fc034401b838602dc283850b247e487400d847908e642040138307019a539a00dc161007e484400d91f10a164874283923f016e43c4084819d060a02a413d971125de543c347868908120eaa01fc01b23e2142c90e8507247e02dc39094e70d260c1c351923b02260584878803f017a1fc43fc881b0f3a15a49168c2d223a049a05ed21d0c320fe48ab97112a1d006e285921d0a0e48fc05b85d5017a006c0a39210817b11e484080cd2c2d006e28585d50036323407a401b8a0e48fc2ea801b000a03d200dc01b01aa28a205bc5070a1617540c083d5197e105432a8dc50ebe065438c8721247e4874916846d016e19445ae40b78a16060428385d5242202dc115930d1f76004c0e2878d21020b744cd88be816f48448f8850b0a0e455c1818161015348fc90e921123e243c4611827c812f28740e44091838a02a203ec38917ca23ca02ec28304c609847d5404fa8c61f642c64001809e001402e855b172629340fe8b7300021cb403e400180ba156c0488b3b17261d5c1e58a4d03fa02ec5a4887b0fc600043668bb481231cbc02e855b16e62e4c52681fd00fb24e405d405d809e02445288bc10986228c1c689a8809f258406480b70a9a274452680bd01a658ec06a809720e6035437a89070c92017406c807d1496013c491942881b3009c02ec6490e42064c346844301760d9c02e40d38c9a025e0ed809681932b3c05bc55d145607fc05d875b01922b4456281a92a1a210432f885d016e2b22064c55d158a19341f0854d13c6157451584c301761d6c0ff81a50b2203240e8883f09ba209ca888aca819337c452f951d27da193406683e1117e1bf46488ac120d502de5628a2b02ee2b4426d952301fe2aea058c13701a502be0b3834d0a560ecc7ff40ad94ea32cc53a8cc519d5029e0a9896e813b37bc5aa84c9147d022609c848080ef136c03b407f8f860a1203bc46b004d015648f86b926923422028c061011100de0798036809f16f4208404b86ca06ea024c04f032d01160248c86806b38b4a5b4017841e0912007c04b0a39002eaab8003006a152c0af8167002e4d54005804500a2596c547814901da0134a79800f020501468fb920521c222143d183772806479c0e391fe808b00d403b40038b9a17bc0af801726aa18940a993e30d1617c4001896f07160c9c1cc80b0806b059c2018167002e4d54005815f0f46152c0aa8163006a00147488045046251a402884d3016e0132028cc9101e2281a01ad55702ce005c9aa800b02be1e8c53a800302ce01741f088bd0c26480c90e836110ee4894666842900aa22b409440179d2a057c0b38035002e555c00587a314ea136c3d182a50d1a19349018b2b0c26011201ac017006a192c26d40359b02512c58080170016059c0af87a314ea136c014c68d0c9a01143098054802f555c74a815f02ce002c3d180290c9a01140b38029006a005c0aa864b0c8a007c1ad807706924f7c666404596ce29045b4807f16ee2dac0fe875705ea2af425f92ff0ac2183201ac01702ce21dc03b402988d6013200bce9502be059c152800b2aae005c0a48a091655005eaab815f02ce43842a582a5001600d401487a30086005c04e806b154233cc66c8d1503c2348200bc16702be153400b4035938a49a457d88390c6a14d443c927f24da11d48464029a50a49aca1f916e802f1e8c4d7400b801600a401a8017046245a40264029802e02bc0b380290e3e193407080d909f237c4053402980a213e4a9b8167003e02bc01a8017015a00a428384110a86011439e887d0d5501460b380af006a005c2ea850b01b2141c0018659015a08c4319863708d2010c27c811706de2d4201ac0170baa002c01a84db0d12059c269805101c200aa01ac96b0016059c00b850b00f608c426d8507015a134c1ef94af173229245af8b9107de2eaa00bc5d5002e1f0c27c85071cca03a4064803513865802064c0c92d7257ba01ac88300d200d2074c0170825035e7bc8a250d9a1b3c65340178e2601b438c835f0e42005caab80d7191a283a06bc06d02be1154afc87130e320d7c0828721002e1c7c2ea816701ae084405840d78b6a1a944b940a781ae143c28382312aae0014390854b008658340b1815501c6029c07b40e38dc2154400d40d784620244287850709f21accaab804301c6029c8cc928122520c5407440a78a965b94aab84db0052000c1ef4029846200a4021801f0c9a191404880d70a0e029ca7340e9a56e04d48cc40a7860e01dc9404029846203a42ea864b0006) (ReplayFast.packedGroup 6 0x16c01f850d01720f64382804125b244bc01a95508083141402d85d7026622ea01fc0332aae1434067803b262e005430182650b8a013c27b850500865554020803f0d2a015405c88c92a82351a02ac21521c203f405a8896809f099430182152aae0136067801500930a1c0004043a5164b2c08890f2807f010401f90e1223e10cc02f403f840a167401f87ae80830124943805f259100fe1f5810b079a1d9c03092768073017468f40318f460dd2014c07b07dd006e82a80592135005600a801a804b18dc0f6401b89b6006c013401d8d1e009a00dc01508d500462528010803301ac679401780164bba00ac16700290046008801502ce0046005864b00223f5c20080cf00c6016c28580010a0a13dc0454011802e026c00f89250bfe192c008801f014a382c25040178c96026c322864d003e16bc8b08019199a4dec9808329002e25ec17782b7058e58aa00ccb9d003e018c15f82bd0162067c1ad8d608023026c336866f0bf258bc6668011003208a40314019973212a40134015802a134c01880150d1a029200ac165004a192c00a81610cda0064301868d031e0e5c0d3801b004e135c29b853d01bd006633680250c9a007400a8161005200c41a6803904621a3c1b383ab066a02ac02a82c71466249c44996c7010a00643098573208100e625282f500aa2aca018c029004a193400e8015069a009c02183e9134648447fd9561262a10ec07c813e80530094326801d002a0adc01487370d1e009c7338043192208c49bd888d0942220c0f281dd04920cd45874029802a3774012838d0c961914326801d02c2007c014866d0d2212941e180b30e020dec2b987c723de216c8aa90ef061230f2014c0290d120292014c4d30d21009601f8029004a1d9401381430d2100a600e802501aa0054a30801f0d121a3401880390052134a01cc1f7017900c605b836680531a3434486430c921d9402a87330dee03040878aed09bd009600e834d005212943468025078e199c02a4029806207940b5801d002a0d3402696c1008200a4282803f2a1e00e2026c031002a518400e834d06e601340c485390a820f1415d818f2c56035404188bd004a076c0868bb0809b5af4018404180620794b608041005300fc01881870312082c00e82bb078a0054a30804d06ae2d0c0ac8028809b007415d83c5002a51844d14041807e0054026834d002a0074018816b03ca5b0401c815919922ad40208131096613240ef86cd1a4d010600a946110b500e60128357180622441a38cc9033e03944b38b2080633a44020801d002a0d340b282ed01b600e40128031137a07541f080bb148a02744d4814d185100c61a6801d002a0104748816505da00e40128e91046200c422f80f109a500e602180392d9e08c2012c48d023e028cb20802511122c42018d46114c608c40e996cf262e0dccb9c8ab5181e01c43098ba680530a9c98b962a803b00740028e91070a005400e802900620014748946104060d3401c804f0d1e1a2426980572cda0a544d182310782121422f93530309015e10180af0a0a477a027c015040600740148031000a3a440138039894a010c73394ff08be08c2018c00502c205f40bc8015003a518441583c102ea0bdc748803917da18b44d1813c80530054018802880833a441c24031802a0074a308203031605841a684a50d1e1a2434684d3092e001404c83ab065600ec09e8041013d007600a86450c960074014868f0d12134c24b8203003e1f0c2024029804e010c04987c304610076322820302c200740138e670286135c0188088803b191400a81610d12134c01880810d121a3c3268eeb094a0d341b383ab07a60cac53a8cd50052033c295401582c20054101801d009e015c0138e67028602040b887c309ae02262b695a505821e3a040d561057a510a02bc04f003a00541018365003e00140138e911cce0ed474880a729fe19640f985d902e1013e00e80150406078c0f2817f087e5b04052401d803a0054101818b00120d940b084a50d12134c0028081012a078c0f2817b02f205f40bf843f0112128c01d804f02ea015414b404f800a062c004834d00ae558415a81c50a9a0a5c4d380ad07360a6c1ca96652c4e28e461b8c57188627ac1b5804e80af05c402b8a10812b020400a800509a6129400e820300120d940b0834d037a1e3cab093170a9a05c417980950faa0ae416b852a8103005400284d304060d9404082c12ac206ac04a81708103005400284d304060d940b080812e4a05f4415809502e217649928de71312275204ace9103e603c41764081800a134c344868f040600241e08645056e0af46488171038200c40f9837d06a21c0a018c1e52981007600a8203000a339c70094e72b4e0c1c0138e670286135cb3992fb07690056006800904a6058433d834d002a1a3c01383e90062020409f801d078e0a9416082bd00b625e45e684751645020601880150d1e009c0048161069a543c7eb8095010212fc0674095991610ec2604081902e29c453b957f145d00c600a868f0e6e00241b2834d19ce0204018813e8103009c1f480a501fe2c0c0b89561129602a41e3401580120d941a680150d660eac3368689004e00c4510813f19922ad40fe93a10e5a035a018c50b2a1d005600a86890286009a00ec25324263fec90890e30062170430b80c3235a)))) (q (q (ReplayFast.packedGroup 5 0xae0168027000200fc24a86350d1a120c00e801f0cf60054152864b0056001c24580418442023408c400784a647dc90191f90912213c42a87690f7234e4003844d1ff209ac8a3403f8016009c346801d0002005c013868d007e18d422280150cb217640318b4f148e2e945cc8b9f017e07fc2ad9619025500fe000803f1b0200b4013868d0906007400a8ff923ee480c8fc8d3f0b8634e43b487f107f900fe32582a5004e1a3400e867b002a00fc7fc920323f207bc9bf9146807f192c0168027092a18d4347866d003e056c0a883a9194210fc2a0890c80770074a7f801f014e19b432486f5121a07d201ccbd518d629ac6208c52806b00740008ccc805f000400e840d004d00b62698026804700540258b16803b005400e80230c96109c0174023802a00742138039003a00d4417401d8f8600ec005806f006a007c00e868f1e62125c0509557018a023c0aa839f04b214ec0c881830f8e0f0c1638096803b00ec0058009002a09fc336803b00160024037815f006a007c0238b1b295e1a440b1815500ca008cb4d803f008655e408d85af093213d4277801d0f52011415e802d16b20102022c0351d21010e01f803b008e005400f85d902be00d4091802b2d8101069079207242210d4448403f8076011c0058009002a01bc0aa866d003e058c03285fb11d22c6c0af8035024204741eb84992d8a285cab08081057a32c407180cb012100ee00a803b001201fa01dc01501da4dec01cc001013500d600a8649007600d404d80791a9a0e1a01ac00d001500ceb5392dc805f21f42108d3b013500b61ca891d0f41004e00a86450c960d0c16783488003142c28280012aae4c5c00a805b002638b47eb955509ee0114016803900a640fc7ed8263202d00b6716804c80270004aab93170bae4c3c27b894880033f5c01680012aae1434067803b262e005427b85052aaa004c017917111720122017c02f002a00fc01991a5006a469a01fc01521aa434c01ac267009100ce18c803320b646848c4825d04ce10cc028403386320f3411991a30a461494b729192805b000428680cf262e005427b850526263f5c716805b002600b48ce919720b2433c8cc873108e208cc8c785232dc90006aab8015042a00040198e2d00b63592019c0150002085445c400189ee0854aab80cf002a00d40008287019e00d4000805b006608542869317002a38b400487310df60a9410c87b70f3600fc02090e1022a49fa020c0412096449c23883d9224a1c143e94041822a019c858403fa1e6019c85b40358a0a016c01f80150082010c01a92e51c5a4b6a021d2df1c5a4b52020d2891c5a4a0201ac5c90a0a) (ReplayFast.packedGroup 4 0x18c4007850907bd001e00b8023005a000400a866d003a008425181dd01b6002c0af8025000e15fc01c8ad910060c546364007804e1a3400a827f005a0004347866d003a008425181eb0906007c33d82a500261dac00340258016023c00b8023005a000400a866d003a008425180eb2bf2313cab08ae50ed62b6200bc023005a009c000866d003a008425181e50d1a4bbc0af80250c96005c15e82b5057e57e4040807d058e0a8a00bc02d0cda007c013868d003a000400b8021094603ac97780fb02be039c12980152cb6265c6118144804b009c346802d00020074977815f01ce01ec00a965b0cda008425181eb03ba4ba4012857f189e265c03a83150079008e0168027000219b400e8021094607740f592e90d1a00a4977802300f600942bf8c4f00ea0492014ccf3198e04eca354023803a009c346802d00424ba434780150cda128c000802303d6079400f965b002e4bbc009815f01ce0c544cb808106a5008e6308c55184a29b4639802925dd00860168027005600fc0208021003e18d432580010d1e1a34336801d00464bbc3b54041802a009c346802d003e18d424a803f008200ae0168027007e125431a868d003e005432c85d903ae09fc036808f0231008601f8253004e18d4346801d002a000401586590bb21754010965b0331)) (q (ReplayFast.packedGroup 3 0x129400e867b002a097c15e9207241248444a580871ff5003600380110009002e00284a5003a04b2003c007003a00142528e6700d219b425081eb11060054255803306a1001e00f801d000a129473380a7000e19642ec896f006a20ac0348e912d6e19b425080ef01ba53fc00080d5117a002c128848d07a207740f2845f04a6007c00a85b1016e01ca005c67b002a026c0e6815f006e12341e3830f0035001e00284a5003a399c3368069110600543b286f50076063c0704005800e00340138007000a0334326868d002a002c01789ad117a3e74840826720e1001e011802d000219b400e8021094607ac00a80070956) (q (ReplayFast.packedGroup 2 0x3ac0008ccd054a005411080d1001e00440af8017161a00644af40178a9a141c018400b800a001c733866d094a007425081e5001604dc0444013803a00140038e67094a19340058001199a0e344518a20802300740038001000a1294666815f17d219ec15e95f9262a481c90891ad08ea5c1a007c253000a) (ReplayFast.packedGroup 1 0xee0054003864b000200140048003125d00160058005000e399c33684a500260034129801d0942)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32393 : (runProg 6 (evenMask 217) (s32393,get4 s32393 0) p32393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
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
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h72 h76 h88 h90 h96 h100 h102 h106 h108 h118
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u76 Z2272 76) 106) 108)
  have u112 := (R u108 (R u106 (R u76 Z2281 76) 106) 108)
  have u124 := (R u108 (R u106 (R u76 Z2284 76) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s32393 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3661,(R (R Z6798 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z768 15),(R Z4644 u124 124),(R (R Z7508 u24 24) u88 88),(R u15 Z768 15)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5373 u100 100) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2645,Z6138,Z2645,Z2645⟩⟩,⟨⟨Z151,Z3875,(R (R Z6956 u24 24) u88 88),Z151⟩,⟨(R Z1019 u88 88),(R Z4848 u72 72),Z7669,(R Z1019 u88 88)⟩,⟨(R Z1950 u54 54),(R (R (R Z5573 u90 90) u107 107) u112 112),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R Z2883 u24 24) u54 54),Z6308,(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4214 u100 100),Z7107,(R Z377 u24 24)⟩,⟨Z1292,(R Z5118 u102 102),Z1292,Z1292⟩,⟨(R u106 Z2171 106),(R (R (R Z5775 u100 100) u107 107) u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u127 Z3166 127),Z6455,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4414 u90 90) u124 124),Z7249,(R u79 Z656 79)⟩,⟨Z1492,(R Z5243 u112 112),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6008,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,Z6639,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3703,Z6835,(R u65 Z27 65)⟩,⟨Z902,(R Z4720 u112 112),(R (R Z7532 u24 24) u88 88),Z902⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5419 u90 90),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2696 u100 100),(R (R Z6180 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z3994 u72 72) u90 90),Z6993,(R u65 Z226 65)⟩,⟨Z1074,(R (R (R Z4872 u72 72) u102 102) u112 112),Z7714,Z1074⟩,⟨Z2028,(R (R Z5615 u100 100) u124 124),Z2028,Z2028⟩,⟨(R u113 Z2943 113),(R (R Z6355 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4272 u96 96),Z7142,(R u65 Z452 65)⟩,⟨Z1308,(R (R Z5153 u100 100) u112 112),Z1308,Z1308⟩,⟨(R Z2214 u44 44),(R (R (R Z5812 u102 102) u112 112) u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u118 Z3221 118),Z6498,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩,⟨⟨Z692,Z4482,Z7280,Z692⟩,⟨Z1510,(R Z5274 u100 100),Z1510,Z1510⟩,⟨(R u49 Z2524 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3455,Z6720,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,Z6878,(R u1 Z45 1)⟩,⟨Z951,(R (R Z4770 u72 72) u90 90),(R (R Z7563 u24 24) u88 88),Z951⟩,⟨(R Z1843 u44 44),(R (R Z5519 u90 90) u124 124),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2745 113),Z6207,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z267,(R (R Z4042 u72 72) u124 124),(R (R Z7039 u24 24) u88 88),Z267⟩,⟨(R u118 Z1122 118),Z5061,Z7767,(R u118 Z1122 118)⟩,⟨Z2044,(R Z5704 u112 112),Z2044,Z2044⟩,⟨(R Z2990 u42 42),(R (R Z6376 u24 24) u88 88),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R u15 Z531 15),Z4322,(R (R Z7188 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1387,(R Z5189 u112 112),Z1387,Z1387⟩,⟨Z2341,Z5958,Z2341,Z2341⟩,⟨(R u127 Z3255 127),Z6546,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z720,(R (R Z4540 u96 96) u112 112),Z7350,Z720⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5309 u112 112),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u49 Z2543 49),Z6075,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3517,Z6740,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,Z6916,(R u1 Z92 1)⟩,⟨Z984,(R (R Z4797 u72 72) u124 124),Z7639,Z984⟩,⟨(R Z1920 u102 102),(R (R (R Z5542 u90 90) u100 100) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2815 63),Z6255,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4170,(R (R Z7083 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1235,(R Z5084 u112 112),Z7839,Z1235⟩,⟨Z2096,(R (R Z5728 u96 96) u112 112),Z2096,Z2096⟩,⟨(R Z3094 u44 44),Z6410,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R Z4374 u90 90),Z7218,(R u108 (R u76 Z607 76) 108)⟩,⟨Z1412,(R Z5220 u124 124),Z1412,Z1412⟩,⟨Z2368,Z5984,Z2368,Z2368⟩,⟨(R u63 Z3273 63),Z6590,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4582 u100 100) u124 124),Z7450,(R u79 Z746 79)⟩,⟨(R Z1631 u24 24),(R Z5339 u90 90),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2594,(R (R Z6114 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3613,Z6763,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3671,(R (R Z6803 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4688 u107 107) u124 124),(R (R Z7513 u24 24) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1773,(R (R Z5378 u100 100) u112 112),Z1773,Z1773⟩,⟨Z2657,Z6143,Z2657,Z2657⟩⟩,⟨⟨(R Z165 u12 12),Z3881,Z6974,(R Z165 u12 12)⟩,⟨Z1023,(R (R (R Z4857 u72 72) u96 96) u124 124),Z7682,Z1023⟩,⟨Z1990,(R (R Z5581 u90 90) u112 112),Z1990,Z1990⟩,⟨(R u118 Z2888 118),Z6318,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u1 Z414 1),Z4242,Z7114,(R u1 Z414 1)⟩,⟨Z1296,(R Z5134 u112 112),Z1296,Z1296⟩,⟨(R u108 (R u106 Z2175 106) 108),(R (R (R Z5784 u100 100) u112 112) u124 124),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R Z3198 u54 54),Z6464,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4426 u96 96),Z7259,(R u79 Z660 79)⟩,⟨Z1497,(R Z5249 u102 102),Z1497,Z1497⟩,⟨(R Z2475 u44 44),Z6018,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3380,Z6662,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3722,Z6841,(R u65 Z32 65)⟩,⟨(R Z914 u90 90),(R Z4732 u124 124),(R (R Z7540 u24 24) u88 88),(R Z914 u90 90)⟩,⟨Z1819,(R (R Z5429 u90 90) u124 124),Z1819,Z1819⟩,⟨Z2700,Z6188,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4006 u72 72) u96 96),Z7005,(R u65 Z237 65)⟩,⟨Z1082,(R (R Z4879 u72 72) u112 112),Z7729,Z1082⟩,⟨Z2032,(R (R Z5648 u112 112) u124 124),Z2032,Z2032⟩,⟨(R u113 Z2953 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R Z4290 u107 107),Z7154,(R (R Z482 u12 12) u42 42)⟩,⟨Z1356,(R (R Z5159 u102 102) u107 107),Z1356,Z1356⟩,⟨Z2303,(R Z5832 u112 112),Z2303,Z2303⟩,⟨(R u63 Z3234 63),Z6512,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z703,(R Z4506 u124 124),(R (R Z7307 u24 24) u88 88),Z703⟩,⟨Z1514,(R Z5280 u102 102),Z1514,Z1514⟩,⟨(R u113 Z2528 113),Z6052,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,Z6727,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3765,Z6891,(R u65 Z65 65)⟩,⟨Z964,(R (R Z4775 u72 72) u102 102),Z7577,Z964⟩,⟨Z1879,(R (R Z5526 u90 90) u107 107),Z1879,Z1879⟩,⟨(R u118 Z2790 118),Z6212,(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z273,Z4126,Z7043,Z273⟩,⟨Z1142,Z5065,Z7783,Z1142⟩,⟨Z2048,(R (R Z5709 u96 96) u100 100),Z2048,Z2048⟩,⟨(R (R Z3013 u90 90) u124 124),(R (R Z6386 u24 24) u88 88),(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4334 u102 102),(R (R Z7204 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1392,Z5195,Z1392,Z1392⟩,⟨Z2345,Z5963,Z2345,Z2345⟩,⟨(R u127 Z3259 127),Z6559,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4548 u96 96) u124 124),(R (R Z7398 u24 24) u88 88),(R u15 Z727 15)⟩,⟨Z1553,(R Z5316 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2550 49),Z6086,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3536,Z6747,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3848,Z6929,(R u65 Z115 65)⟩,⟨Z998,(R (R (R Z4815 u72 72) u90 90) u96 96),Z7644,Z998⟩,⟨Z1926,(R (R (R Z5549 u90 90) u100 100) u124 124),Z1926,Z1926⟩,⟨(R u127 Z2834 127),Z6267,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4180,(R (R Z7087 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1259,(R Z5102 u90 90),Z1259,Z1259⟩,⟨(R Z2108 u42 42),(R (R Z5749 u96 96) u112 112),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3128 63),Z6420,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u76 Z612 76),(R (R Z4381 u90 90) u100 100),Z7226,(R u76 Z612 76)⟩,⟨Z1447,(R (R Z5225 u90 90) u100 100),Z1447,Z1447⟩,⟨(R Z2373 u42 42),Z5991,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3318,Z6603,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z750 79),(R Z4590 u102 102),(R (R Z7490 u24 24) u88 88),(R u79 Z750 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5350 u124 124),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2598 49),Z6119,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3617,Z6772,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3683,Z6819,(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4698,(R (R Z7519 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1785,(R Z5385 u102 102),Z1785,Z1785⟩,⟨Z2666,Z6156,Z2666,Z2666⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R Z3918 u90 90),Z6979,(R (R Z190 u72 72) u100 100)⟩,⟨Z1052,(R (R Z4863 u72 72) u100 100),Z7690,Z1052⟩,⟨Z2003,(R (R Z5586 u90 90) u124 124),Z2003,Z2003⟩,⟨(R Z2910 u88 88),Z6338,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u1 Z424 1),Z4252,Z7127,(R u1 Z424 1)⟩,⟨Z1300,(R (R Z5138 u96 96) u100 100),Z1300,Z1300⟩,⟨(R u106 Z2179 106),(R Z5795 u102 102),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z3203 u54 54),Z6470,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z682,Z4458,Z7268,Z682⟩,⟨Z1502,(R (R Z5259 u96 96) u102 102),Z1502,Z1502⟩,⟨(R Z2479 u44 44),Z6030,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3397,Z6690,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3738,Z6852,(R u1 Z37 1)⟩,⟨Z927,(R Z4756 u72 72),(R (R Z7546 u24 24) u88 88),Z927⟩,⟨Z1825,(R Z5476 u102 102),Z1825,Z1825⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6196,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z250,(R (R Z4016 u72 72) u102 102),Z7016,Z250⟩,⟨Z1107,(R Z4897 u72 72),Z7740,Z1107⟩,⟨Z2036,(R Z5660 u96 96),Z2036,Z2036⟩,⟨Z2961,(R (R Z6366 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u76 Z486 76),(R Z4300 u112 112),Z7169,(R u76 Z486 76)⟩,⟨Z1366,(R (R Z5163 u102 102) u124 124),Z1366,Z1366⟩,⟨Z2318,Z5886,Z2318,Z2318⟩,⟨(R u63 Z3247 63),Z6534,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z711,(R (R Z4518 u96 96) u102 102),(R (R Z7313 u24 24) u88 88),Z711⟩,⟨Z1518,(R Z5288 u112 112),Z1518,Z1518⟩,⟨(R u113 Z2532 113),Z6062,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,Z6732,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3794,(R (R Z6903 u24 24) u88 88),(R u65 Z69 65)⟩,⟨Z969,(R Z4783 u72 72),Z7593,Z969⟩,⟨Z1893,(R Z5531 u90 90),Z1893,Z1893⟩,⟨(R u118 (R Z2800 u102 102) 118),Z6222,(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4134 u90 90),Z7047,(R (R Z295 u72 72) u102 102)⟩,⟨Z1168,Z5070,Z7800,Z1168⟩,⟨(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R Z5716 u96 96) u100 100),(R (R (R Z2077 u100 100) u102 102) u112 112),(R (R (R Z2077 u100 100) u102 102) u112 112)⟩,⟨(R u63 Z3037 63),(R (R Z6391 u24 24) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),Z4352,(R (R Z7208 u24 24) u88 88),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1396,(R Z5199 u102 102),Z1396,Z1396⟩,⟨Z2351,Z5972,Z2351,Z2351⟩,⟨(R u127 Z3263 127),Z6572,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4556 u100 100) u102 102),(R (R Z7402 u24 24) u88 88),(R u15 Z735 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5328 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),Z6100,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3560,Z6751,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R (R Z6947 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z1005,(R (R (R Z4822 u72 72) u90 90) u112 112),Z7649,Z1005⟩,⟨Z1933,(R (R Z5554 u90 90) u102 102),Z1933,Z1933⟩,⟨(R u127 Z2846 127),Z6283,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4188,(R (R Z7092 u24 24) u88 88),(R u79 Z346 79)⟩,⟨(R Z1282 u90 90),(R (R Z5106 u90 90) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 Z2119 106),(R (R Z5756 u100 100) u102 102),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R u127 Z3151 127),Z6428,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4392 u90 90),Z7234,(R u15 Z630 15)⟩,⟨Z1465,(R Z5230 u90 90),Z1465,Z1465⟩,⟨(R u106 Z2393 106),Z5996,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3324,Z6614,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z4608 u102 102) u112 112),(R (R Z7498 u24 24) u88 88),(R u79 Z754 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5361 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2622 113),Z6126,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3632,Z6784,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,Z6826,(R u65 Z23 65)⟩,⟨Z885,(R Z4712 u112 112),(R (R Z7524 u24 24) u88 88),Z885⟩,⟨Z1789,(R Z5393 u112 112),Z1789,Z1789⟩,⟨Z2671,Z6168,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z207 1),(R Z3982 u72 72),Z6988,(R u1 Z207 1)⟩,⟨Z1063,(R (R Z4867 u72 72) u100 100),Z7702,Z1063⟩,⟨Z2016,(R (R Z5606 u96 96) u124 124),Z2016,Z2016⟩,⟨(R u49 Z2926 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4262,Z7134,(R u65 Z446 65)⟩,⟨Z1304,(R Z5145 u96 96),Z1304,Z1304⟩,⟨Z2203,(R Z5808 u102 102),Z2203,Z2203⟩,⟨(R u118 Z3214 118),Z6490,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨Z688,Z4468,Z7274,Z688⟩,⟨Z1506,(R (R Z5268 u100 100) u102 102),Z1506,Z1506⟩,⟨(R u49 Z2514 49),Z6036,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,Z6714,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,Z6865,(R u1 Z41 1)⟩,⟨Z941,(R Z4763 u72 72),(R (R Z7553 u24 24) u88 88),Z941⟩,⟨Z1834,(R (R Z5511 u90 90) u100 100),Z1834,Z1834⟩,⟨(R u113 Z2738 113),Z6202,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z260,(R Z4032 u72 72),Z7023,Z260⟩,⟨(R u118 Z1112 118),Z5057,Z7751,(R u118 Z1112 118)⟩,⟨Z2040,(R Z5671 u100 100),Z2040,Z2040⟩,⟨Z2978,(R (R Z6371 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨(R u106 (R u76 Z500 76) 106),Z4310,Z7177,(R u106 (R u76 Z500 76) 106)⟩,⟨Z1371,(R (R Z5179 u107 107) u112 112),Z1371,Z1371⟩,⟨Z2330,Z5951,Z2330,Z2330⟩,⟨(R u127 Z3251 127),Z6539,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z716,(R (R Z4530 u96 96) u107 107),Z7332,Z716⟩,⟨Z1535,(R Z5305 u124 124),Z1535,Z1535⟩,⟨(R u113 Z2536 113),Z6070,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3496,Z6736,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z88,Z3826,Z6910,Z88⟩,⟨Z974,(R (R Z4789 u72 72) u100 100),Z7629,Z974⟩,⟨Z1911,(R (R (R Z5538 u90 90) u96 96) u112 112),Z1911,Z1911⟩,⟨(R u118 (R Z2804 u102 102) 118),(R (R Z6238 u24 24) u88 88),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4146 u96 96),(R (R Z7054 u24 24) u88 88),(R (R Z299 u72 72) u102 102)⟩,⟨(R Z1177 u88 88),Z5076,Z7827,(R Z1177 u88 88)⟩,⟨(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z5721 u96 96) u102 102) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112),(R (R (R Z2081 u72 72) u100 100) u112 112)⟩,⟨Z3073,(R (R Z6400 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨(R u76 Z602 76),(R Z4362 u124 124),(R (R Z7214 u24 24) u88 88),(R u76 Z602 76)⟩,⟨Z1403,Z5207,Z1403,Z1403⟩,⟨Z2358,Z5978,Z2358,Z2358⟩,⟨(R u63 Z3269 63),Z6579,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4572 u100 100),(R (R Z7410 u24 24) u88 88),(R u79 Z742 79)⟩,⟨(R Z1627 u24 24),(R Z5335 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u118 (R u113 Z2574 113) 118),Z6107,(R u118 (R u113 Z2574 113) 118),(R u118 (R u113 Z2574 113) 118)⟩,⟨Z3579,Z6757,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R (R Z6951 u24 24) u88 88),(R u65 Z130 65)⟩,⟨Z1012,(R (R Z4827 u72 72) u96 96),Z7657,Z1012⟩,⟨Z1942,(R (R Z5558 u90 90) u102 102),Z1942,Z1942⟩,⟨(R u127 Z2852 127),(R (R Z6295 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z366,(R Z4199 u90 90),Z7098,Z366⟩,⟨Z1287,(R Z5112 u90 90),Z1287,Z1287⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R Z5760 u100 100) u102 102),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u127 Z3162 127),Z6448,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4406 u90 90) u112 112),Z7241,(R u79 Z645 79)⟩,⟨Z1479,Z5235,Z1479,Z1479⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6003,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3351,Z6630,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z761 15),(R Z4620 u102 102),(R (R Z7503 u24 24) u88 88),(R u15 Z761 15)⟩,⟨(R Z1734 u42 42),(R (R Z5367 u96 96) u107 107),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2633 113),Z6132,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3641,(R (R Z6794 u24 24) u88 88),Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3665,(R (R Z6799 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u79 (R u76 Z785 76) 79),Z4648,(R (R Z7509 u24 24) u88 88),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1765,(R Z5374 u100 100),Z1765,Z1765⟩,⟨Z2647,Z6139,Z2647,Z2647⟩⟩,⟨⟨Z154,Z3878,(R (R Z6958 u24 24) u88 88),Z154⟩,⟨Z1020,(R (R (R Z4849 u72 72) u96 96) u100 100),Z7670,Z1020⟩,⟨Z1977,(R (R Z5577 u90 90) u112 112),Z1977,Z1977⟩,⟨(R Z2884 u24 24),Z6310,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4218 u102 102),Z7108,(R Z378 u24 24)⟩,⟨Z1293,(R Z5125 u124 124),Z1293,Z1293⟩,⟨(R u106 Z2172 106),(R (R Z5779 u100 100) u112 112),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3175,Z6458,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4416 u90 90) u124 124),Z7253,(R u79 Z657 79)⟩,⟨Z1494,(R Z5245 u124 124),Z1494,Z1494⟩,⟨Z2468,Z6014,Z2468,Z2468⟩,⟨Z3372,Z6643,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3704,Z6836,(R u65 Z28 65)⟩,⟨(R Z911 u90 90),(R Z4724 u124 124),(R (R Z7535 u24 24) u88 88),(R Z911 u90 90)⟩,⟨(R Z1814 u100 100),(R (R Z5420 u90 90) u96 96),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2697 u100 100) u124 124),Z6182,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z3996 u72 72) u90 90),Z6994,(R u65 Z227 65)⟩,⟨Z1075,(R (R Z4873 u72 72) u102 102),Z7715,Z1075⟩,⟨Z2029,(R (R Z5621 u102 102) u112 112),Z2029,Z2029⟩,⟨(R u113 Z2946 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z455,(R Z4278 u102 102),Z7144,Z455⟩,⟨Z1341,(R (R Z5155 u100 100) u124 124),Z1341,Z1341⟩,⟨Z2295,(R (R Z5813 u102 102) u112 112),Z2295,Z2295⟩,⟨Z3222,Z6500,Z3222,Z3222⟩⟩,⟨⟨Z694,(R Z4498 u112 112),Z7287,Z694⟩,⟨Z1511,(R (R Z5275 u100 100) u124 124),Z1511,Z1511⟩,⟨(R u113 Z2525 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,Z6721,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3762,Z6884,(R u65 Z62 65)⟩,⟨Z952,(R Z4772 u72 72),(R (R Z7565 u24 24) u88 88),Z952⟩,⟨(R Z1844 u44 44),(R (R Z5521 u90 90) u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u118 Z2781 118),Z6208,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨Z269,(R (R Z4044 u72 72) u124 124),Z7040,Z269⟩,⟨(R Z1123 u88 88),(R Z5062 u96 96),Z7769,(R Z1123 u88 88)⟩,⟨Z2045,Z5706,Z2045,Z2045⟩,⟨(R Z2991 u42 42),(R (R Z6378 u24 24) u88 88),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4326 u96 96),Z7195,(R u79 (R u76 Z539 76) 79)⟩,⟨Z1388,(R Z5190 u124 124),Z1388,Z1388⟩,⟨Z2342,Z5959,Z2342,Z2342⟩,⟨(R u127 Z3256 127),Z6547,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z721,(R Z4542 u96 96),Z7358,Z721⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5310 u124 124),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2544 49),Z6076,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3524,Z6741,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3832,(R (R Z6918 u24 24) u88 88),(R u1 Z101 1)⟩,⟨Z985,(R (R Z4809 u72 72) u112 112),Z7640,Z985⟩,⟨(R Z1922 u102 102),(R (R Z5543 u90 90) u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2820 63),Z6256,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4174 u112 112),(R (R Z7084 u24 24) u88 88),(R u15 Z314 15)⟩,⟨Z1236,(R Z5086 u124 124),Z7841,Z1236⟩,⟨(R Z2104 u42 42),(R (R Z5743 u96 96) u112 112),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z3096 u44 44),Z6414,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z609 76) 108),(R Z4376 u90 90),Z7220,(R u108 (R u76 Z609 76) 108)⟩,⟨(R Z1415 u12 12),(R Z5222 u90 90),(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨(R Z2369 u42 42),Z5986,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3274 63),Z6591,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4584 u100 100) u124 124),Z7458,(R u79 Z747 79)⟩,⟨Z1659,(R Z5341 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2595 49),(R (R Z6115 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3614,(R (R Z6765 u24 24) u88 88),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3672,(R (R Z6805 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4692 u107 107),(R (R Z7514 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1774,(R (R Z5380 u100 100) u124 124),Z1774,Z1774⟩,⟨Z2661,Z6144,Z2661,Z2661⟩⟩,⟨⟨(R Z167 u12 12),Z3882,Z6975,(R Z167 u12 12)⟩,⟨Z1025,(R (R Z4858 u72 72) u96 96),Z7684,Z1025⟩,⟨Z1999,(R (R (R Z5582 u90 90) u112 112) u124 124),Z1999,Z1999⟩,⟨(R u118 Z2896 118),Z6320,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4246 u124 124),Z7117,(R u1 Z415 1)⟩,⟨Z1297,Z5135,Z1297,Z1297⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R Z5785 u100 100) u112 112),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R Z3199 u54 54),Z6466,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z671,(R Z4446 u107 107),Z7261,Z671⟩,⟨Z1499,(R Z5254 u112 112),Z1499,Z1499⟩,⟨(R Z2476 u44 44),Z6019,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3392,Z6663,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3724,Z6845,(R u65 Z34 65)⟩,⟨(R Z915 u90 90),(R Z4751 u72 72),(R (R Z7542 u24 24) u88 88),(R Z915 u90 90)⟩,⟨Z1821,Z5453,Z1821,Z1821⟩,⟨(R u49 Z2712 49),Z6192,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4008 u72 72) u96 96),Z7006,(R u65 Z238 65)⟩,⟨Z1084,(R Z4880 u72 72),Z7731,Z1084⟩,⟨Z2033,(R (R Z5653 u96 96) u100 100),Z2033,Z2033⟩,⟨(R u113 Z2955 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),Z4294,Z7155,(R (R Z483 u12 12) u42 42)⟩,⟨Z1361,(R Z5160 u102 102),Z1361,Z1361⟩,⟨Z2304,(R Z5865 u112 112),Z2304,Z2304⟩,⟨(R u63 Z3235 63),Z6522,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z705,(R Z4508 u124 124),(R (R Z7308 u24 24) u88 88),Z705⟩,⟨Z1515,(R (R Z5281 u102 102) u112 112),Z1515,Z1515⟩,⟨(R u113 Z2529 113),Z6054,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,Z6728,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3773,Z6894,(R u65 Z66 65)⟩,⟨Z965,(R Z4776 u72 72),Z7581,Z965⟩,⟨Z1880,(R (R Z5528 u90 90) u112 112),Z1880,Z1880⟩,⟨(R u118 Z2792 118),Z6218,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨Z281,Z4128,Z7044,Z281⟩,⟨(R Z1153 u24 24),(R Z5067 u107 107),Z7793,(R Z1153 u24 24)⟩,⟨Z2049,(R (R (R Z5713 u96 96) u100 100) u112 112),Z2049,Z2049⟩,⟨Z3018,(R (R Z6387 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R Z4336 u102 102),(R (R Z7205 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1393,Z5196,Z1393,Z1393⟩,⟨Z2347,Z5964,Z2347,Z2347⟩,⟨(R u127 Z3260 127),Z6566,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4550 u96 96),(R (R Z7399 u24 24) u88 88),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5318 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2551 49),Z6090,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3538,Z6748,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3849,(R (R Z6932 u24 24) u88 88),(R u65 Z116 65)⟩,⟨Z999,(R (R (R Z4816 u72 72) u90 90) u100 100),Z7645,Z999⟩,⟨Z1928,(R (R Z5550 u90 90) u100 100),Z1928,Z1928⟩,⟨(R u127 Z2837 127),Z6268,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4182 u124 124),(R (R Z7088 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1260,(R Z5103 u90 90),Z1260,Z1260⟩,⟨Z2109,(R (R Z5752 u96 96) u124 124),Z2109,Z2109⟩,⟨(R u63 Z3137 63),Z6422,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z618,(R (R Z4384 u90 90) u100 100),Z7227,Z618⟩,⟨Z1452,(R (R Z5226 u90 90) u102 102),Z1452,Z1452⟩,⟨(R u106 Z2380 106),Z5992,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3319,Z6604,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z751 79),(R Z4592 u102 102),(R (R Z7491 u24 24) u88 88),(R u79 Z751 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5352 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2606 49),Z6120,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3618,Z6776,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3684,Z6820,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4704 u124 124),(R (R Z7521 u24 24) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1786,(R (R Z5386 u102 102) u112 112),Z1786,Z1786⟩,⟨Z2667,Z6158,Z2667,Z2667⟩⟩,⟨⟨Z194,(R Z3930 u96 96),Z6981,Z194⟩,⟨Z1053,(R (R (R Z4864 u72 72) u100 100) u112 112),Z7693,Z1053⟩,⟨Z2004,(R (R Z5598 u96 96) u100 100),Z2004,Z2004⟩,⟨Z2912,Z6339,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),Z4254,Z7128,(R u1 Z426 1)⟩,⟨Z1301,(R (R Z5139 u96 96) u102 102),Z1301,Z1301⟩,⟨(R u106 Z2181 106),(R (R Z5802 u102 102) u107 107),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u118 Z3208 118),Z6478,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z683,(R Z4462 u124 124),Z7269,Z683⟩,⟨Z1503,(R (R Z5264 u96 96) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2509 49),Z6031,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3399,Z6691,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3739,Z6853,(R u1 Z38 1)⟩,⟨Z934,(R (R Z4757 u72 72) u96 96),(R (R Z7548 u24 24) u88 88),Z934⟩,⟨Z1828,(R (R Z5477 u102 102) u112 112),Z1828,Z1828⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6198,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z251,(R Z4018 u72 72),Z7018,Z251⟩,⟨Z1108,(R (R Z4898 u72 72) u112 112),Z7741,Z1108⟩,⟨Z2037,(R (R Z5661 u96 96) u124 124),Z2037,Z2037⟩,⟨Z2965,(R (R Z6367 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u106 (R u76 Z489 76) 106),Z4302,Z7171,(R u106 (R u76 Z489 76) 106)⟩,⟨Z1367,(R Z5164 u102 102),Z1367,Z1367⟩,⟨Z2319,Z5890,Z2319,Z2319⟩,⟨(R u127 Z3248 127),Z6535,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z712,(R (R Z4520 u96 96) u102 102),(R (R Z7314 u24 24) u88 88),Z712⟩,⟨Z1519,(R Z5290 u124 124),Z1519,Z1519⟩,⟨(R u113 Z2533 113),Z6066,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3491,Z6733,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3799,Z6905,(R u65 Z70 65)⟩,⟨Z970,(R (R Z4785 u72 72) u90 90),Z7596,Z970⟩,⟨Z1894,(R (R (R Z5532 u90 90) u96 96) u100 100),Z1894,Z1894⟩,⟨(R u118 Z2801 118),Z6223,(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4136 u90 90),Z7049,(R (R Z296 u72 72) u102 102)⟩,⟨Z1171,(R Z5071 u124 124),Z7816,Z1171⟩,⟨(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R Z5717 u96 96) u102 102),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2078 u72 72) u100 100) u102 102) u112 112)⟩,⟨(R u127 Z3057 127),(R (R Z6392 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4354 u112 112),(R (R Z7209 u24 24) u88 88),(R u76 Z599 76)⟩,⟨Z1398,Z5203,Z1398,Z1398⟩,⟨Z2352,(R (R Z5974 u24 24) u88 88),Z2352,Z2352⟩,⟨(R u63 Z3265 63),Z6575,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4558 u100 100),(R (R Z7404 u24 24) u88 88),(R u15 Z736 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5329 u90 90) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2571 113),Z6102,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3572,Z6752,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,(R (R Z6948 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z1006,(R (R Z4823 u72 72) u90 90),Z7651,Z1006⟩,⟨Z1935,(R (R (R Z5555 u90 90) u102 102) u112 112),Z1935,Z1935⟩,⟨(R u127 Z2847 127),Z6284,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z349 u72 72),Z4190,(R (R Z7094 u24 24) u88 88),(R Z349 u72 72)⟩,⟨(R Z1283 u90 90),(R (R Z5109 u90 90) u107 107),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2135 u107 107),(R (R (R Z5757 u100 100) u102 102) u112 112),(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u127 Z3152 127),Z6434,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4400 u90 90) u107 107),Z7235,(R u15 Z631 15)⟩,⟨Z1470,(R (R Z5231 u90 90) u112 112),Z1470,Z1470⟩,⟨(R (R Z2398 u102 102) u112 112),Z5998,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3325,Z6619,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z755 79),(R Z4610 u102 102),(R (R Z7500 u24 24) u88 88),(R u79 Z755 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5362,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2623 113),Z6128,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3633,Z6789,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3697,Z6829,(R u65 Z24 65)⟩,⟨Z887,(R (R Z4714 u112 112) u124 124),(R (R Z7527 u24 24) u88 88),Z887⟩,⟨Z1791,(R Z5408 u112 112),Z1791,Z1791⟩,⟨Z2680,Z6172,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z213 1),(R Z3986 u72 72),Z6989,(R u1 Z213 1)⟩,⟨Z1070,(R (R Z4868 u72 72) u102 102),Z7708,Z1070⟩,⟨Z2024,(R Z5607 u96 96),Z2024,Z2024⟩,⟨(R u49 Z2929 49),(R (R Z6351 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4266,Z7136,(R u65 Z447 65)⟩,⟨Z1305,(R (R Z5146 u96 96) u124 124),Z1305,Z1305⟩,⟨Z2204,(R (R Z5809 u102 102) u124 124),Z2204,Z2204⟩,⟨(R u118 Z3217 118),Z6492,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨Z689,(R Z4470 u96 96),Z7275,Z689⟩,⟨Z1507,(R Z5269 u100 100),Z1507,Z1507⟩,⟨(R u49 Z2515 49),Z6040,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,Z6715,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,Z6866,(R u1 Z42 1)⟩,⟨Z948,(R (R Z4764 u72 72) u112 112),(R (R Z7554 u24 24) u88 88),Z948⟩,⟨Z1837,(R (R Z5512 u90 90) u102 102),Z1837,Z1837⟩,⟨(R u113 Z2739 113),Z6203,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z261,(R (R Z4034 u72 72) u112 112),Z7031,Z261⟩,⟨Z1119,Z5058,Z7753,Z1119⟩,⟨Z2041,(R Z5675 u102 102),Z2041,Z2041⟩,⟨(R Z2986 u42 42),(R (R Z6372 u24 24) u88 88),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z512,(R Z4314 u90 90),Z7181,Z512⟩,⟨Z1376,(R Z5183 u112 112),Z1376,Z1376⟩,⟨Z2331,Z5954,Z2331,Z2331⟩,⟨(R u127 Z3252 127),Z6540,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z717,(R Z4534 u96 96),Z7336,Z717⟩,⟨Z1536,Z5306,Z1536,Z1536⟩,⟨(R u113 Z2537 113),Z6071,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3498,Z6737,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3828,Z6911,(R u1 Z89 1)⟩,⟨Z978,(R (R Z4790 u72 72) u102 102),Z7631,Z978⟩,⟨Z1913,(R (R Z5539 u90 90) u96 96),Z1913,Z1913⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6244,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨Z300,(R Z4148 u96 96),Z7064,Z300⟩,⟨(R Z1179 u88 88),(R Z5077 u96 96),Z7829,(R Z1179 u88 88)⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R Z5722 u96 96) u102 102),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112),(R (R (R (R Z2082 u72 72) u100 100) u102 102) u112 112)⟩,⟨Z3082,Z6402,Z3082,Z3082⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R Z4364 u124 124),Z7215,(R u108 (R u76 Z604 76) 108)⟩,⟨Z1405,(R Z5208 u90 90),Z1405,Z1405⟩,⟨Z2362,Z5980,Z2362,Z2362⟩,⟨(R u63 Z3270 63),Z6580,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4574 u100 100) u112 112),Z7425,(R u79 Z743 79)⟩,⟨(R Z1628 u24 24),(R (R Z5336 u90 90) u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2575 113),Z6108,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3582,Z6758,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z141,Z3868,(R (R Z6952 u24 24) u88 88),Z141⟩,⟨Z1016,(R (R Z4834 u72 72) u112 112),Z7660,Z1016⟩,⟨(R Z1945 u54 54),(R (R Z5562 u90 90) u112 112),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨Z2859,(R (R Z6296 u24 24) u88 88),Z2859,Z2859⟩⟩,⟨⟨Z368,(R Z4200 u90 90),Z7100,Z368⟩,⟨Z1289,(R (R Z5113 u90 90) u124 124),Z1289,Z1289⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5764 u100 100) u112 112),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u127 Z3163 127),Z6450,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4408 u90 90) u112 112),Z7244,(R u79 Z646 79)⟩,⟨Z1480,(R Z5236 u96 96),Z1480,Z1480⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6004,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3352,Z6631,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z762 15),(R Z4634 u112 112),(R (R Z7504 u24 24) u88 88),(R u15 Z762 15)⟩,⟨Z1735,(R (R Z5369 u96 96) u112 112),Z1735,Z1735⟩,⟨(R u113 Z2634 113),Z6134,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3642,(R (R Z6795 u24 24) u88 88),Z3642,Z3642⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3666,(R (R Z6800 u24 24) u88 88),(R u1 Z6 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4678 u107 107) u112 112),(R (R Z7511 u24 24) u88 88),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1770,(R (R Z5376 u100 100) u107 107),Z1770,Z1770⟩,⟨Z2655,Z6140,Z2655,Z2655⟩⟩,⟨⟨Z160,Z3879,Z6971,Z160⟩,⟨(R Z1021 u88 88),(R (R (R Z4850 u72 72) u96 96) u102 102),Z7672,(R Z1021 u88 88)⟩,⟨Z1978,(R (R Z5579 u90 90) u124 124),Z1978,Z1978⟩,⟨(R (R Z2885 u24 24) u54 54),Z6311,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩⟩,⟨⟨(R Z379 u24 24),Z4234,Z7109,(R Z379 u24 24)⟩,⟨Z1294,(R Z5127 u96 96),Z1294,Z1294⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5781 u100 100) u124 124),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨Z3177,Z6459,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z658 79),(R Z4418 u90 90),Z7254,(R u79 Z658 79)⟩,⟨Z1495,(R Z5247 u96 96),Z1495,Z1495⟩,⟨Z2469,Z6015,Z2469,Z2469⟩,⟨Z3375,Z6652,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3706,Z6838,(R u65 Z29 65)⟩,⟨(R Z912 u90 90),Z4726,(R (R Z7536 u24 24) u88 88),(R Z912 u90 90)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5422 u90 90) u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2698 u100 100) u124 124),Z6184,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3998 u72 72),Z6997,(R u65 Z232 65)⟩,⟨Z1076,(R (R (R Z4874 u72 72) u102 102) u124 124),Z7717,Z1076⟩,⟨Z2030,(R (R Z5623 u102 102) u124 124),Z2030,Z2030⟩,⟨(R u113 Z2947 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,(R Z4280 u102 102),Z7145,Z459⟩,⟨Z1343,(R Z5156 u100 100),Z1343,Z1343⟩,⟨Z2300,(R (R Z5816 u102 102) u124 124),Z2300,Z2300⟩,⟨(R u118 Z3223 118),Z6504,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩,⟨⟨Z695,(R Z4500 u112 112),Z7289,Z695⟩,⟨Z1512,(R Z5276 u100 100),Z1512,Z1512⟩,⟨(R u113 Z2526 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,Z6722,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R (R Z6887 u24 24) u88 88),(R u65 Z63 65)⟩,⟨Z960,(R (R Z4773 u72 72) u96 96),Z7567,Z960⟩,⟨Z1871,(R (R Z5522 u90 90) u100 100),Z1871,Z1871⟩,⟨(R u118 Z2783 118),Z6210,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z270,(R Z4046 u72 72),Z7041,Z270⟩,⟨Z1129,(R Z5063 u100 100),Z7779,Z1129⟩,⟨Z2046,(R Z5707 u124 124),Z2046,Z2046⟩,⟨(R u106 Z2997 106),(R (R Z6379 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4328 u96 96),(R (R Z7202 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1389,(R Z5192 u124 124),Z1389,Z1389⟩,⟨Z2343,Z5960,Z2343,Z2343⟩,⟨(R u127 Z3257 127),Z6548,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z722,(R Z4544 u96 96),Z7366,Z722⟩,⟨(R Z1550 u96 96),(R Z5312 u124 124),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2545 49),Z6078,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3525,Z6744,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3842,Z6920,(R u1 Z103 1)⟩,⟨Z986,(R (R Z4813 u72 72) u90 90),Z7642,Z986⟩,⟨Z1923,(R (R (R Z5547 u90 90) u100 100) u112 112),Z1923,Z1923⟩,⟨(R u63 Z2823 63),Z6260,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4176 u112 112),(R (R Z7085 u24 24) u88 88),(R u15 Z315 15)⟩,⟨Z1248,Z5087,Z7850,Z1248⟩,⟨(R Z2105 u42 42),(R (R Z5747 u96 96) u112 112),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3124,Z6416,Z3124,Z3124⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z4378 u90 90) u96 96),Z7223,(R u108 (R u76 Z610 76) 108)⟩,⟨(R u76 Z1428 76),(R Z5223 u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2370 u42 42),Z5988,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u127 Z3292 127),Z6598,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4586 u100 100),Z7470,(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5342 u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2596 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3615,Z6767,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3675,Z6814,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4694 u112 112),(R (R Z7515 u24 24) u88 88),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1782,(R Z5381 u100 100),Z1782,Z1782⟩,⟨Z2664,Z6146,Z2664,Z2664⟩⟩,⟨⟨(R u76 Z175 76),Z3883,Z6976,(R u76 Z175 76)⟩,⟨Z1048,(R (R (R Z4859 u72 72) u100 100) u102 102),Z7688,Z1048⟩,⟨Z2001,(R (R Z5583 u90 90) u112 112),Z2001,Z2001⟩,⟨(R u118 Z2897 118),Z6326,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4248 u124 124),Z7121,(R u1 Z421 1)⟩,⟨Z1298,(R Z5136 u124 124),Z1298,Z1298⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5791 u102 102),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3200,Z6467,Z3200,Z3200⟩⟩,⟨⟨Z676,Z4450,Z7264,Z676⟩,⟨Z1500,(R Z5256 u124 124),Z1500,Z1500⟩,⟨(R Z2477 u44 44),Z6026,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3393,Z6670,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3733,Z6848,Z35⟩,⟨Z917,(R Z4752 u72 72),(R (R Z7543 u24 24) u88 88),Z917⟩,⟨Z1822,(R Z5463 u96 96),Z1822,Z1822⟩,⟨(R u49 Z2717 49),Z6194,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4010 u72 72) u100 100),Z7009,(R u65 Z239 65)⟩,⟨Z1093,(R (R (R Z4890 u72 72) u107 107) u112 112),Z7734,Z1093⟩,⟨Z2034,(R (R Z5654 u96 96) u102 102),Z2034,Z2034⟩,⟨(R u113 Z2956 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z484 u42 42),Z4296,Z7157,(R Z484 u42 42)⟩,⟨Z1363,(R (R Z5161 u102 102) u112 112),Z1363,Z1363⟩,⟨Z2312,(R (R Z5871 u112 112) u124 124),Z2312,Z2312⟩,⟨(R u63 Z3237 63),Z6530,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z706,Z4510,(R (R Z7309 u24 24) u88 88),Z706⟩,⟨Z1516,(R (R Z5283 u102 102) u124 124),Z1516,Z1516⟩,⟨(R u113 Z2530 113),Z6058,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,Z6730,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3774,Z6898,(R u65 Z67 65)⟩,⟨Z966,(R (R Z4780 u72 72) u112 112),Z7587,Z966⟩,⟨Z1885,(R Z5529 u90 90),Z1885,Z1885⟩,⟨(R u118 Z2794 118),Z6219,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨Z290,Z4130,Z7045,Z290⟩,⟨(R Z1154 u24 24),Z5068,Z7795,(R Z1154 u24 24)⟩,⟨Z2050,(R (R Z5714 u96 96) u100 100),Z2050,Z2050⟩,⟨(R u63 Z3024 63),(R (R Z6388 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u76 Z593 76),(R Z4348 u107 107),(R (R Z7206 u24 24) u88 88),(R u76 Z593 76)⟩,⟨Z1394,(R Z5197 u96 96),Z1394,Z1394⟩,⟨Z2348,Z5968,Z2348,Z2348⟩,⟨(R u127 Z3261 127),Z6568,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4552 u96 96),(R (R Z7400 u24 24) u88 88),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5323 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6091,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩,⟨Z3542,Z6749,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3854,Z6939,(R u65 Z117 65)⟩,⟨Z1000,(R (R (R Z4817 u72 72) u90 90) u102 102),Z7646,Z1000⟩,⟨Z1929,(R (R Z5551 u90 90) u102 102),Z1929,Z1929⟩,⟨(R u127 Z2840 127),Z6272,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4184 u124 124),(R (R Z7089 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1273,(R (R Z5104 u90 90) u96 96),Z1273,Z1273⟩,⟨(R u106 Z2115 106),(R (R Z5753 u100 100) u102 102),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u63 Z3138 63),Z6424,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4386 u90 90) u102 102),Z7228,(R u15 Z621 15)⟩,⟨Z1456,(R Z5227 u90 90),Z1456,Z1456⟩,⟨(R u106 Z2381 106),Z5994,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3320,Z6607,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z752 79),(R Z4602 u102 102),(R (R Z7494 u24 24) u88 88),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5354 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2610 49),Z6122,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3619,(R (R Z6779 u24 24) u88 88),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,Z6822,(R u65 Z21 65)⟩,⟨Z864,Z4706,(R (R Z7522 u24 24) u88 88),Z864⟩,⟨Z1787,(R (R Z5388 u102 102) u124 124),Z1787,Z1787⟩,⟨Z2669,Z6159,Z2669,Z2669⟩⟩,⟨⟨(R u1 Z200 1),(R Z3978 u72 72),Z6982,(R u1 Z200 1)⟩,⟨Z1057,(R (R Z4865 u72 72) u100 100),Z7694,Z1057⟩,⟨Z2007,(R (R Z5599 u96 96) u102 102),Z2007,Z2007⟩,⟨(R u49 Z2920 49),Z6346,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4256,Z7130,(R u65 Z434 65)⟩,⟨Z1302,(R Z5143 u96 96),Z1302,Z1302⟩,⟨(R u106 Z2182 106),(R (R (R Z5803 u102 102) u107 107) u112 112),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u118 Z3211 118),Z6482,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨Z684,(R Z4464 u124 124),Z7271,Z684⟩,⟨Z1504,(R (R Z5266 u96 96) u124 124),Z1504,Z1504⟩,⟨(R u49 Z2510 49),Z6034,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3412,Z6706,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3746,Z6860,(R u1 Z39 1)⟩,⟨Z935,(R (R Z4758 u72 72) u100 100),(R (R Z7549 u24 24) u88 88),Z935⟩,⟨Z1830,(R Z5509 u90 90),Z1830,Z1830⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6199,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z256,(R (R Z4028 u72 72) u107 107),Z7019,Z256⟩,⟨(R u118 Z1109 118),(R (R (R Z4899 u72 72) u112 112) u124 124),Z7744,(R u118 Z1109 118)⟩,⟨Z2038,(R Z5662 u96 96),Z2038,Z2038⟩,⟨Z2966,(R (R Z6368 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u76 Z496 76),(R Z4306 u124 124),(R (R Z7174 u24 24) u88 88),(R u76 Z496 76)⟩,⟨Z1369,(R Z5166 u107 107),Z1369,Z1369⟩,⟨Z2326,Z5918,Z2326,Z2326⟩,⟨(R u127 Z3249 127),Z6536,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z714,(R Z4522 u96 96),(R (R Z7317 u24 24) u88 88),Z714⟩,⟨Z1520,(R (R Z5299 u107 107) u112 112),Z1520,Z1520⟩,⟨(R u113 Z2534 113),Z6067,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3493,(R (R Z6734 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3800,Z6906,(R u65 Z71 65)⟩,⟨Z972,(R Z4787 u72 72),Z7604,Z972⟩,⟨Z1896,(R (R (R Z5533 u90 90) u96 96) u102 102),Z1896,Z1896⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6230,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z4138,Z7050,(R (R Z297 u72 72) u102 102)⟩,⟨Z1174,Z5072,Z7819,Z1174⟩,⟨(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z5719 u96 96) u102 102) u107 107),(R (R (R Z2079 u72 72) u100 100) u102 102),(R (R (R Z2079 u72 72) u100 100) u102 102)⟩,⟨(R u127 Z3062 127),(R (R Z6398 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R Z4356 u112 112),(R (R Z7211 u24 24) u88 88),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1399,(R Z5204 u112 112),Z1399,Z1399⟩,⟨Z2356,(R (R Z5975 u24 24) u88 88),Z2356,Z2356⟩,⟨(R u63 Z3267 63),Z6576,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4560 u100 100),(R (R Z7405 u24 24) u88 88),(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5330 u90 90) u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6103,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩,⟨Z3575,Z6753,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R (R Z6949 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z1010,(R (R (R Z4824 u72 72) u90 90) u124 124),Z7653,Z1010⟩,⟨Z1937,(R (R Z5556 u90 90) u102 102),Z1937,Z1937⟩,⟨(R u127 Z2849 127),Z6292,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z354,(R Z4197 u90 90),Z7096,Z354⟩,⟨(R Z1285 u90 90),(R Z5110 u90 90),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R (R Z5758 u100 100) u102 102),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u127 Z3153 127),Z6438,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z633 15),(R Z4402 u90 90),Z7237,(R u15 Z633 15)⟩,⟨Z1471,(R Z5232 u90 90),Z1471,Z1471⟩,⟨Z2401,Z5999,Z2401,Z2401⟩,⟨Z3328,Z6626,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z4616 u102 102) u124 124),(R (R Z7501 u24 24) u88 88),(R u79 Z757 79)⟩,⟨Z1712,(R (R Z5363 u96 96) u100 100),Z1712,Z1712⟩,⟨(R u113 Z2624 113),Z6130,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3637,Z6790,Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3699,Z6830,(R u65 Z25 65)⟩,⟨Z888,(R (R Z4716 u112 112) u124 124),(R (R Z7528 u24 24) u88 88),Z888⟩,⟨Z1810,(R (R Z5413 u112 112) u124 124),Z1810,Z1810⟩,⟨(R (R Z2694 u100 100) u124 124),(R (R Z6178 u24 24) u88 88),(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z221 65),(R Z3988 u72 72),Z6991,(R u65 Z221 65)⟩,⟨Z1071,(R (R (R Z4870 u72 72) u102 102) u107 107),Z7711,Z1071⟩,⟨Z2025,(R (R Z5608 u100 100) u102 102),Z2025,Z2025⟩,⟨(R u49 Z2932 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4268,Z7138,(R u65 Z449 65)⟩,⟨Z1306,(R Z5147 u96 96),Z1306,Z1306⟩,⟨(R Z2210 u44 44),(R Z5810 u102 102),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u118 Z3218 118),Z6494,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩,⟨⟨Z690,(R Z4472 u96 96),Z7277,Z690⟩,⟨Z1508,(R (R Z5271 u100 100) u107 107),Z1508,Z1508⟩,⟨(R u49 Z2518 49),Z6042,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3420,(R (R Z6717 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,Z6870,(R u1 Z43 1)⟩,⟨Z949,(R Z4767 u72 72),(R (R Z7556 u24 24) u88 88),Z949⟩,⟨(R Z1839 u44 44),(R (R Z5517 u90 90) u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2743 113),Z6204,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z262,(R (R Z4036 u72 72) u112 112),Z7033,Z262⟩,⟨(R u118 Z1120 118),(R Z5059 u90 90),Z7755,(R u118 Z1120 118)⟩,⟨Z2042,(R (R Z5676 u102 102) u112 112),Z2042,Z2042⟩,⟨(R Z2988 u42 42),(R (R Z6374 u24 24) u88 88),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4316 u90 90),Z7184,(R u15 Z525 15)⟩,⟨Z1377,Z5186,Z1377,Z1377⟩,⟨Z2338,Z5955,Z2338,Z2338⟩,⟨(R u127 Z3253 127),Z6543,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z718,(R Z4536 u96 96),Z7340,Z718⟩,⟨Z1546,(R Z5307 u112 112),Z1546,Z1546⟩,⟨(R u113 Z2538 113),Z6072,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3500,Z6738,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,Z6913,(R u1 Z90 1)⟩,⟨Z979,(R Z4794 u72 72),Z7633,Z979⟩,⟨(R Z1918 u102 102),(R (R (R Z5540 u90 90) u96 96) u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2806,Z6248,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z302 15),(R Z4154 u102 102),(R (R Z7068 u24 24) u88 88),(R u15 Z302 15)⟩,⟨(R Z1180 u88 88),(R Z5078 u100 100),Z7831,(R Z1180 u88 88)⟩,⟨Z2083,(R (R (R Z5723 u96 96) u102 102) u124 124),Z2083,Z2083⟩,⟨Z3086,Z6406,Z3086,Z3086⟩⟩,⟨⟨(R u76 Z605 76),Z4366,Z7216,(R u76 Z605 76)⟩,⟨Z1407,(R Z5212 u100 100),Z1407,Z1407⟩,⟨Z2363,Z5982,Z2363,Z2363⟩,⟨(R u63 Z3271 63),Z6586,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4576 u100 100) u112 112),Z7437,(R u79 Z744 79)⟩,⟨Z1629,(R Z5337 u90 90),Z1629,Z1629⟩,⟨(R u113 Z2576 113),Z6110,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3589,Z6760,Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z147,Z3873,(R (R Z6953 u24 24) u88 88),Z147⟩,⟨(R Z1017 u88 88),(R (R Z4836 u72 72) u124 124),Z7663,(R Z1017 u88 88)⟩,⟨Z1946,(R Z5563 u90 90),Z1946,Z1946⟩,⟨(R Z2880 u54 54),Z6298,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R Z374 u24 24),Z4202,Z7104,(R Z374 u24 24)⟩,⟨Z1290,(R Z5114 u90 90),Z1290,Z1290⟩,⟨(R u106 Z2167 106),(R Z5767 u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u127 Z3164 127),Z6452,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4410 u90 90),Z7245,(R u79 Z647 79)⟩,⟨Z1481,(R Z5237 u100 100),Z1481,Z1481⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6006,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3353,Z6632,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z766 15),(R Z4636 u112 112),(R (R Z7505 u24 24) u88 88),(R u15 Z766 15)⟩,⟨(R Z1736 u42 42),(R (R Z5371 u96 96) u124 124),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2635 113),Z6135,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3644,(R (R Z6796 u24 24) u88 88),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3670,(R (R Z6802 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4680 u107 107) u112 112),(R (R Z7512 u24 24) u88 88),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1772,(R Z5377 u100 100),Z1772,Z1772⟩,⟨Z2656,Z6142,Z2656,Z2656⟩⟩,⟨⟨Z164,Z3880,Z6972,Z164⟩,⟨(R Z1022 u88 88),(R (R (R Z4855 u72 72) u96 96) u112 112),Z7674,(R Z1022 u88 88)⟩,⟨Z1983,(R Z5580 u90 90),Z1983,Z1983⟩,⟨(R u118 Z2886 118),Z6314,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z406,(R Z4238 u112 112),Z7111,Z406⟩,⟨Z1295,(R Z5129 u102 102),Z1295,Z1295⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5783 u100 100) u112 112),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨Z3196,Z6460,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z659 79),(R Z4420 u90 90),Z7256,(R u79 Z659 79)⟩,⟨Z1496,(R Z5248 u100 100),Z1496,Z1496⟩,⟨Z2470,Z6016,Z2470,Z2470⟩,⟨Z3378,Z6659,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z6839,(R u65 Z30 65)⟩,⟨Z913,Z4728,(R (R Z7539 u24 24) u88 88),Z913⟩,⟨(R Z1817 u107 107),(R (R Z5427 u90 90) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2699 u100 100) u124 124),Z6186,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4002 u72 72),Z6998,(R u65 Z233 65)⟩,⟨Z1081,(R (R Z4875 u72 72) u102 102),Z7727,Z1081⟩,⟨Z2031,(R Z5642 u107 107),Z2031,Z2031⟩,⟨(R u113 Z2952 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),Z4284,Z7152,(R (R Z481 u12 12) u42 42)⟩,⟨Z1355,(R Z5157 u102 102),Z1355,Z1355⟩,⟨Z2302,(R (R Z5824 u107 107) u112 112),Z2302,Z2302⟩,⟨Z3226,Z6508,Z3226,Z3226⟩⟩,⟨⟨Z702,Z4502,Z7291,Z702⟩,⟨Z1513,(R Z5277 u102 102),Z1513,Z1513⟩,⟨(R u113 Z2527 113),Z6050,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,Z6724,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3764,Z6889,(R u65 Z64 65)⟩,⟨Z962,(R (R Z4774 u72 72) u100 100),Z7571,Z962⟩,⟨Z1873,(R (R Z5523 u90 90) u102 102),Z1873,Z1873⟩,⟨(R u118 Z2788 118),Z6211,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z272,Z4122,Z7042,Z272⟩,⟨Z1141,(R Z5064 u102 102),Z7781,Z1141⟩,⟨Z2047,(R (R (R Z5708 u96 96) u100 100) u102 102),Z2047,Z2047⟩,⟨(R u106 Z3008 106),(R (R Z6380 u24 24) u88 88),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4330 u100 100),(R (R Z7203 u24 24) u88 88),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1390,(R Z5194 u90 90),Z1390,Z1390⟩,⟨Z2344,Z5962,Z2344,Z2344⟩,⟨(R u127 Z3258 127),Z6558,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z723,(R (R Z4546 u96 96) u124 124),Z7380,Z723⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5313 u90 90),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u49 Z2549 49),Z6080,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3531,Z6745,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3847,Z6921,(R u1 Z104 1)⟩,⟨Z990,(R (R Z4814 u72 72) u90 90),Z7643,Z990⟩,⟨Z1925,(R (R Z5548 u90 90) u100 100),Z1925,Z1925⟩,⟨(R u63 Z2826 63),Z6264,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4178,(R (R Z7086 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1254,(R Z5093 u102 102),Z1254,Z1254⟩,⟨(R Z2107 u42 42),(R (R (R Z5748 u96 96) u112 112) u124 124),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3127 63),Z6418,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),(R (R Z4380 u90 90) u96 96),Z7224,(R u108 (R u76 Z611 76) 108)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R Z5224 u90 90) u96 96),(R (R (R Z1442 u90 90) u96 96) u124 124),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨(R Z2371 u42 42),Z5990,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3317,Z6600,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z749 79),(R Z4588 u100 100),(R (R Z7489 u24 24) u88 88),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5343 u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2597 49),Z6118,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3616,Z6768,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3680,Z6817,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4696 u112 112),(R (R Z7518 u24 24) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1783,(R Z5382 u102 102),Z1783,Z1783⟩,⟨Z2665,Z6148,Z2665,Z2665⟩⟩,⟨⟨(R u76 Z181 76),Z3885,Z6978,(R u76 Z181 76)⟩,⟨Z1051,(R (R Z4860 u72 72) u100 100),Z7689,Z1051⟩,⟨Z2002,(R (R Z5584 u90 90) u124 124),Z2002,Z2002⟩,⟨(R u118 Z2899 118),Z6328,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u1 Z423 1),Z4250,Z7124,(R u1 Z423 1)⟩,⟨Z1299,Z5137,Z1299,Z1299⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R Z5792 u102 102) u112 112),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R Z3201 u54 54),Z6468,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z677,(R Z4454 u112 112),Z7265,Z677⟩,⟨Z1501,(R (R Z5258 u96 96) u100 100),Z1501,Z1501⟩,⟨Z2478,Z6028,Z2478,Z2478⟩,⟨Z3395,Z6672,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,Z6849,(R u1 Z36 1)⟩,⟨Z922,(R (R Z4754 u72 72) u90 90),(R (R Z7545 u24 24) u88 88),Z922⟩,⟨Z1824,(R (R Z5464 u100 100) u102 102),Z1824,Z1824⟩,⟨(R u49 Z2719 49),Z6195,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z247,(R (R Z4014 u72 72) u102 102),Z7012,Z247⟩,⟨(R (R Z1102 u24 24) u54 54),(R (R Z4894 u72 72) u112 112),Z7738,(R (R Z1102 u24 24) u54 54)⟩,⟨Z2035,(R (R Z5659 u96 96) u112 112),Z2035,Z2035⟩,⟨(R u113 Z2958 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z4298 u112 112),Z7167,(R (R Z485 u12 12) u42 42)⟩,⟨Z1364,(R Z5162 u102 102),Z1364,Z1364⟩,⟨Z2316,Z5882,Z2316,Z2316⟩,⟨(R u63 Z3241 63),Z6532,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z708,(R (R Z4514 u96 96) u100 100),(R (R Z7310 u24 24) u88 88),Z708⟩,⟨Z1517,(R Z5284 u102 102),Z1517,Z1517⟩,⟨(R u113 Z2531 113),Z6060,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,Z6731,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3793,Z6901,(R u65 Z68 65)⟩,⟨Z967,(R (R Z4782 u72 72) u124 124),Z7591,Z967⟩,⟨Z1886,(R (R Z5530 u90 90) u124 124),Z1886,Z1886⟩,⟨(R u118 Z2797 118),Z6220,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R Z294 u72 72),Z4132,Z7046,(R Z294 u72 72)⟩,⟨Z1167,(R Z5069 u112 112),Z7799,Z1167⟩,⟨Z2051,(R (R (R Z5715 u96 96) u100 100) u124 124),Z2051,Z2051⟩,⟨(R u63 Z3025 63),(R (R Z6390 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u76 Z594 76),Z4350,(R (R Z7207 u24 24) u88 88),(R u76 Z594 76)⟩,⟨Z1395,(R Z5198 u100 100),Z1395,Z1395⟩,⟨Z2350,Z5970,Z2350,Z2350⟩,⟨(R u127 Z3262 127),Z6570,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4554 u100 100) u102 102),(R (R Z7401 u24 24) u88 88),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5327 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2569 113),Z6098,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3553,(R (R Z6750 u24 24) u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3858,(R (R Z6946 u24 24) u88 88),(R u65 Z118 65)⟩,⟨Z1004,(R (R Z4818 u72 72) u90 90),Z7648,Z1004⟩,⟨Z1931,(R (R (R Z5553 u90 90) u102 102) u107 107),Z1931,Z1931⟩,⟨(R u127 Z2841 127),Z6280,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4186,(R (R Z7091 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1274,(R (R Z5105 u90 90) u100 100),Z1274,Z1274⟩,⟨(R u106 Z2116 106),(R (R (R Z5755 u100 100) u102 102) u107 107),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u63 Z3140 63),Z6426,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4388 u90 90) u102 102),Z7231,(R u15 Z622 15)⟩,⟨Z1464,(R (R Z5229 u90 90) u107 107),Z1464,Z1464⟩,⟨Z2384,Z5995,Z2384,Z2384⟩,⟨Z3323,Z6608,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4606 u102 102) u112 112),(R (R Z7497 u24 24) u88 88),(R u79 Z753 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5359 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2621 113),Z6124,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3620,Z6783,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,Z6823,(R u65 Z22 65)⟩,⟨Z875,(R Z4710 u112 112),(R (R Z7523 u24 24) u88 88),Z875⟩,⟨Z1788,(R Z5389 u102 102),Z1788,Z1788⟩,⟨Z2670,Z6166,Z2670,Z2670⟩⟩,⟨⟨(R u1 Z201 1),(R Z3980 u72 72),Z6985,(R u1 Z201 1)⟩,⟨Z1058,(R (R (R Z4866 u72 72) u100 100) u124 124),Z7698,Z1058⟩,⟨Z2010,(R (R Z5604 u96 96) u112 112),Z2010,Z2010⟩,⟨(R u49 Z2921 49),Z6348,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4258 u90 90),Z7133,(R u65 Z440 65)⟩,⟨Z1303,(R (R Z5144 u96 96) u112 112),Z1303,Z1303⟩,⟨(R u106 Z2187 106),(R (R Z5807 u102 102) u112 112),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u118 Z3212 118),Z6483,(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨Z686,Z4466,Z7272,Z686⟩,⟨Z1505,(R Z5267 u96 96),Z1505,Z1505⟩,⟨(R u49 Z2511 49),Z6035,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3413,Z6713,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3747,Z6863,(R u1 Z40 1)⟩,⟨Z940,(R (R Z4759 u72 72) u102 102),(R (R Z7551 u24 24) u88 88),Z940⟩,⟨Z1831,(R (R Z5510 u90 90) u96 96),Z1831,Z1831⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6200,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨Z257,(R Z4030 u72 72),Z7021,Z257⟩,⟨(R u118 Z1111 118),(R (R Z4900 u72 72) u112 112),Z7750,(R u118 Z1111 118)⟩,⟨Z2039,(R (R Z5663 u100 100) u102 102),Z2039,Z2039⟩,⟨Z2976,(R (R Z6370 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R Z4308 u124 124),Z7176,(R u106 (R u76 Z498 76) 106)⟩,⟨Z1370,(R Z5178 u107 107),Z1370,Z1370⟩,⟨Z2329,Z5922,Z2329,Z2329⟩,⟨(R u127 Z3250 127),Z6538,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z715,(R Z4524 u96 96),(R (R Z7319 u24 24) u88 88),Z715⟩,⟨Z1534,(R Z5303 u112 112),Z1534,Z1534⟩,⟨(R u113 Z2535 113),Z6068,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3495,Z6735,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z87,Z3823,Z6907,Z87⟩,⟨Z973,(R (R Z4788 u72 72) u96 96),Z7617,Z973⟩,⟨Z1897,(R (R (R Z5536 u90 90) u96 96) u107 107),Z1897,Z1897⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6232,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨(R Z298 u102 102),Z4142,Z7052,(R Z298 u102 102)⟩,⟨(R Z1176 u88 88),(R Z5074 u90 90),Z7820,(R Z1176 u88 88)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R Z5720 u96 96) u102 102),(R (R (R Z2080 u72 72) u102 102) u112 112),(R (R (R Z2080 u72 72) u102 102) u112 112)⟩,⟨(R (R Z3068 u107 107) u124 124),(R (R Z6399 u24 24) u88 88),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),Z4358,(R (R Z7212 u24 24) u88 88),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1401,(R Z5206 u124 124),Z1401,Z1401⟩,⟨Z2357,(R (R Z5976 u24 24) u88 88),Z2357,Z2357⟩,⟨(R u63 Z3268 63),Z6578,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4568 u100 100) u107 107),(R (R Z7408 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5331 u90 90) u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6104,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩,⟨Z3578,Z6756,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R (R Z6950 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z1011,(R (R Z4825 u72 72) u90 90),Z7656,Z1011⟩,⟨Z1939,(R (R (R Z5557 u90 90) u102 102) u124 124),Z1939,Z1939⟩,⟨(R u127 Z2850 127),(R (R Z6294 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z364,(R Z4198 u90 90),Z7097,Z364⟩,⟨(R Z1286 u90 90),(R (R Z5111 u90 90) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R (R Z5759 u100 100) u102 102) u124 124),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u127 Z3154 127),Z6446,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4404 u90 90),Z7240,(R u15 Z634 15)⟩,⟨Z1478,(R Z5234 u90 90),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6000,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3335,Z6628,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z760 15),(R Z4618 u102 102),(R (R Z7502 u24 24) u88 88),(R u15 Z760 15)⟩,⟨Z1725,(R (R Z5364 u96 96) u102 102),Z1725,Z1725⟩,⟨(R u113 Z2632 113),Z6131,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3639,(R (R Z6793 u24 24) u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3701,Z6832,(R u65 Z26 65)⟩,⟨Z889,(R Z4718 u112 112),(R (R Z7530 u24 24) u88 88),Z889⟩,⟨(R (R Z1812 u100 100) u107 107),(R Z5418 u90 90),(R (R Z1812 u100 100) u107 107),(R (R Z1812 u100 100) u107 107)⟩,⟨(R Z2695 u124 124),(R (R Z6179 u24 24) u88 88),(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3990 u72 72),Z6992,(R u65 Z225 65)⟩,⟨Z1072,(R (R Z4871 u72 72) u102 102),Z7712,Z1072⟩,⟨Z2027,(R (R Z5613 u100 100) u112 112),Z2027,Z2027⟩,⟨(R u113 Z2940 113),(R (R Z6354 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4270 u96 96),Z7141,(R u65 Z450 65)⟩,⟨Z1307,(R (R Z5148 u100 100) u102 102),Z1307,Z1307⟩,⟨(R Z2212 u44 44),(R (R Z5811 u102 102) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u118 Z3220 118),Z6496,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩,⟨⟨Z691,(R Z4478 u102 102),Z7279,Z691⟩,⟨Z1509,(R (R Z5273 u100 100) u112 112),Z1509,Z1509⟩,⟨(R u49 Z2520 49),Z6043,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3452,Z6719,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,Z6871,(R u1 Z44 1)⟩,⟨Z950,(R Z4768 u72 72),(R (R Z7561 u24 24) u88 88),Z950⟩,⟨(R Z1840 u44 44),(R Z5518 u90 90),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u113 Z2744 113),Z6206,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z263,(R Z4038 u72 72),Z7035,Z263⟩,⟨(R u118 Z1121 118),Z5060,Z7765,(R u118 Z1121 118)⟩,⟨Z2043,(R Z5679 u102 102),Z2043,Z2043⟩,⟨(R Z2989 u42 42),(R (R Z6375 u24 24) u88 88),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u15 Z530 15),Z4318,Z7185,(R u15 Z530 15)⟩,⟨Z1382,(R (R Z5188 u112 112) u124 124),Z1382,Z1382⟩,⟨Z2339,Z5956,Z2339,Z2339⟩,⟨(R u127 Z3254 127),Z6544,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,(R (R Z4538 u96 96) u112 112),Z7349,Z719⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5308 u112 112) u124 124),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2540 113),Z6074,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,Z6739,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,Z6914,(R u1 Z91 1)⟩,⟨Z980,(R (R Z4795 u72 72) u112 112),Z7636,Z980⟩,⟨(R Z1919 u102 102),(R (R Z5541 u90 90) u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2814 63),Z6252,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4156 u102 102),(R (R Z7082 u24 24) u88 88),(R u15 Z308 15)⟩,⟨Z1181,(R Z5079 u102 102),Z7837,Z1181⟩,⟨Z2095,(R (R Z5724 u96 96) u102 102),Z2095,Z2095⟩,⟨(R Z3092 u44 44),Z6408,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),(R Z4372 u90 90),Z7217,(R u108 (R u76 Z606 76) 108)⟩,⟨Z1409,(R Z5213 u102 102),Z1409,Z1409⟩,⟨Z2364,Z5983,Z2364,Z2364⟩,⟨(R u63 Z3272 63),Z6588,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4580 u100 100),Z7444,(R u79 Z745 79)⟩,⟨(R Z1630 u24 24),(R (R Z5338 u90 90) u124 124),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2577 113),Z6111,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3591,Z6761,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z148,Z3874,(R (R Z6955 u24 24) u88 88),Z148⟩,⟨(R Z1018 u88 88),(R (R Z4838 u72 72) u96 96),Z7667,(R Z1018 u88 88)⟩,⟨(R Z1948 u54 54),(R (R Z5564 u90 90) u124 124),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R Z2882 u24 24) u54 54),Z6302,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩⟩,⟨⟨Z375,(R Z4210 u96 96),Z7106,Z375⟩,⟨Z1291,(R Z5116 u96 96),Z1291,Z1291⟩,⟨(R u106 Z2168 106),(R (R Z5774 u100 100) u107 107),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u127 Z3165 127),Z6454,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4412 u90 90),Z7247,(R u79 Z648 79)⟩,⟨Z1491,(R Z5238 u102 102),Z1491,Z1491⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6007,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3357,Z6638,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z767 15),Z4638,(R (R Z7506 u24 24) u88 88),(R u15 Z767 15)⟩,⟨(R Z1737 u42 42),(R Z5372 u96 96),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2636 113),Z6136,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3654,(R (R Z6797 u24 24) u88 88),Z3654,Z3654⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32393 ok32393)
