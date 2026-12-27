import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1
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
private def s31437 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 7969876238833885413418) (lf 57349)) (node (lf 855771900466610318) (lf 864776894657298456) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 98531217821732469624815622) (lf 8855365006862502707272) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040943787) (lf 909820588183601160) (lf 16040943787) (lf 16040943787))) (node (node (lf 5033517067) (lf 3506557) (lf 9003074065242245660740) (lf 5033517067)) (node (lf 11142328850567594819598) (lf 1080981565829988376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 59929625468997) (lf 129749620613128) (lf 59929625468997) (lf 59929625468997)) (node (lf 13724918087124272316468) (lf 765688905285795852) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 5570207763) (lf 837768497676632116) (lf 5570207763) (lf 5570207763)) (node (lf 134702859460757) (lf 900822184887795756) (lf 134702859460757) (lf 134702859460757)) (node (lf 103367511432038939215052822) (lf 12818251814) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 14020102020550485573692) (lf 81367618863124) (lf 14020102020550485573692) (lf 14020102020550485573692))) (node (node (lf 10537361555) (lf 900799095143333904) (lf 10537361555) (lf 10537361555)) (node (lf 35738221977645) (lf 109963242962996) (lf 35738221977645) (lf 35738221977645)) (node (lf 942181) (lf 1062960569982378058) (lf 942181) (lf 942181)) (node (lf 3326229) (lf 1098976173398310948) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3195219) (lf 9002902918560800620594) (lf 1204363)) (node (lf 417827) (lf 136347495268376) (lf 417827) (lf 417827)) (node (lf 5973286983) (lf 8043744298613848326220) (lf 5973286983) (lf 5973286983)) (node (lf 131957302051020) (lf 107756703383560) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 42334217805837) (lf 819744752043212816) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 7379508363183486566428) (lf 1466419) (lf 1466419)) (node (lf 1062962225558880396) (lf 945832893937762316) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16712130775) (lf 765688906225369100) (lf 16712130775) (lf 16712130775))) (node (node (lf 29138736029715) (lf 13087752250) (lf 29138736029715) (lf 29138736029715)) (node (lf 104465887019158) (lf 1080973869248479276) (lf 104465887019158) (lf 104465887019158)) (node (lf 48934106505241) (lf 972882534281707562) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056431) (lf 882786895388934164) (lf 2056431) (lf 2056431))) (node (node (lf 51131384569869) (lf 783705503087034384) (lf 51131384569869) (lf 51131384569869)) (node (lf 864795044787683484) (lf 105565330604086) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1925283) (lf 765688905285599240) (lf 1925283) (lf 1925283)) (node (lf 3178789) (lf 1062952873400696868) (lf 3178789) (lf 3178789)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 945863679390810168) (lf 10000375941)) (node (lf 32438747504683) (lf 927841584031383576) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233316286277107722) (lf 105012756471820) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8855513644349823500462) (lf 891820483057057800) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918820095354028164) (lf 105564055535640) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 133603213631667) (lf 7600959364060951412764) (lf 133603213631667) (lf 133603213631667)) (node (lf 5302231057) (lf 909832138022010900) (lf 5302231057) (lf 5302231057)) (node (lf 13872528070710259286072) (lf 972854491232010252) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1237015) (lf 13423108168) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750364184) (lf 98967723868206) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 138003542139083) (lf 120959097602104) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105537) (lf 7305793440084505690132) (lf 2105537) (lf 2105537))) (node (node (lf 121508719763613) (lf 7600878292670588829712) (lf 121508719763613) (lf 121508719763613)) (node (lf 11806492703664705601592) (lf 109963645616186) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16443547845) (lf 81367618715656) (lf 16443547845) (lf 16443547845)) (node (lf 3457327) (lf 882798990016725030) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13745036271621) (lf 3277173) (lf 1099008059235991608) (lf 13745036271621)) (node (lf 24741897609229) (lf 13422362648) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996997) (lf 105015306240008) (lf 5167996997) (lf 5167996997)) (node (lf 16577896691) (lf 1062968266563715080) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892706439) (lf 100066497314860) (lf 13892706439) (lf 13892706439)) (node (lf 64324987412501) (lf 819750793317302316) (lf 64324987412501) (lf 64324987412501)) (node (lf 12470512451469747699730) (lf 107764957872164) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315707) (lf 8707773006888699510796) (lf 16846315707) (lf 16846315707))) (node (node (lf 31338296188949) (lf 16107044899) (lf 31338296188949) (lf 31338296188949)) (node (lf 7010609527555859234970) (lf 9150666020136072118318) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 121510733389981) (lf 945863680263340100) (lf 121510733389981) (lf 121510733389981)) (node (lf 3293449) (lf 129749620146212) (lf 3293449) (lf 3293449))) (node (node (lf 778267) (lf 9150485859658302554128) (lf 778267) (lf 778267)) (node (lf 11953940561512800755778) (lf 8855355995265201438784) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16712081609) (lf 108856349065224) (lf 16712081609) (lf 16712081609)) (node (lf 3522875) (lf 1099008059235991590) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 155655) (lf 3342663) (lf 8707836073776157229098) (lf 155655)) (node (lf 2214797329) (lf 1080949679992307736) (lf 2214797329) (lf 2214797329)) (node (lf 127008023060679) (lf 131954818023496) (lf 127008023060679) (lf 127008023060679)) (node (lf 9224444023324234301610) (lf 1062942977795899400) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 13624254603) (lf 3408255) (lf 8707854103567829532742) (lf 13624254603)) (node (lf 131403384971407) (lf 810733698323677212) (lf 131403384971407) (lf 131403384971407)) (node (lf 121509793849541) (lf 666609717040283660) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117027414004498612) (lf 882782497342259212) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 10134659219) (lf 12080021539) (lf 10134659219) (lf 10134659219)) (node (lf 1098981675319574676) (lf 1116994970222805036) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 135804250415303) (lf 115461539381286) (lf 135804250415303) (lf 135804250415303)) (node (lf 1007735) (lf 6567806583544469602324) (lf 1007735) (lf 1007735))) (node (node (lf 12550627475) (lf 981863889643962384) (lf 12550627475) (lf 12550627475)) (node (lf 4362575917) (lf 113261777895476) (lf 4362575917) (lf 4362575917)) (node (lf 942187) (lf 1098993770618060882) (lf 942187) (lf 942187)) (node (lf 3244315) (lf 111055640920100) (lf 3244315) (lf 3244315)))) (node (node (node (lf 7158066364012550996100) (lf 3359063) (lf 9003001997752602951730) (lf 7158066364012550996100)) (node (lf 10773348927599370608674) (lf 819754091852234776) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 4899512329) (lf 131955220676686) (lf 4899512329) (lf 4899512329)) (node (lf 7584211051) (lf 118753161838600) (lf 7584211051) (lf 7584211051))) (node (node (lf 81000834017453136398098436) (lf 900809545336029200) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 32439284424723) (lf 7084369465202851627036) (lf 32439284424723) (lf 32439284424723)) (node (lf 1695823) (lf 1062954524816015372) (lf 1695823) (lf 1695823)) (node (lf 16577781975) (lf 7969759128750899150860) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931263069331474) (lf 918839888039215168) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35737953558581) (lf 963882476215304236) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384969) (lf 882810542271004722) (lf 14564384969) (lf 14564384969)) (node (lf 1958079) (lf 972858889278521364) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 900799095143497744) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564735) (lf 7896107283534492270646) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 882782497342062600) (lf 1876069) (lf 1876069)) (node (lf 3309861) (lf 972885277557686308) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3342691) (lf 1098986069003108408) (lf 2617319431)) (node (lf 90068884478223274941366282) (lf 1116992771199516696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 113813212455051) (lf 107764958093380) (lf 113813212455051) (lf 113813212455051)) (node (lf 1657395039200723052) (lf 1062957271447273480) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154255887) (lf 89620667007004) (lf 3154255887) (lf 3154255887)) (node (lf 8929061900174174208146) (lf 7600977378459460927516) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7583932489) (lf 972882532805312532) (lf 7583932489) (lf 7583932489)) (node (lf 16712130777) (lf 7231970430594467725324) (lf 16712130777) (lf 16712130777))) (node (node (lf 5838675991) (lf 927853684363739212) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 7379562416274619760686) (lf 32439015923739) (lf 32439015923739)) (node (lf 1126020867820241098) (lf 134153237332024) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3219847) (lf 9002902902068126203924) (lf 3219847) (lf 3219847))) (node (node (lf 121508719730829) (lf 7379535378184181071888) (lf 121508719730829) (lf 121508719730829)) (node (lf 12953559201) (lf 9150512904345811009594) (lf 12953559201) (lf 12953559201)) (node (lf 6912794663) (lf 909808493555515400) (lf 6912794663) (lf 6912794663)) (node (lf 3277107) (lf 107756703383590) (lf 3277107) (lf 3277107)))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 9002893916859104002108) (lf 79791760533807327459983364)) (node (lf 59926403964941) (lf 1117002666804314136) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132458688581) (lf 107764957872136) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577880275) (lf 666609713080860684) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973581) (lf 109962102112300) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 837768490630152236) (lf 31339638464533) (lf 31339638464533)) (node (lf 120410953375891) (lf 111057050353700) (lf 120410953375891) (lf 120410953375891)) (node (lf 1130536563082215610) (lf 81366410887188) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 48930482233353) (lf 16644333688) (lf 48930482233353) (lf 48930482233353)) (node (lf 9224227823600260169882) (lf 100067638165556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778327) (lf 1062957277017636932) (lf 778327) (lf 778327)) (node (lf 3244301) (lf 846770192460890148) (lf 3244301) (lf 3244301))) (node (node (lf 778255) (lf 113259361976336) (lf 778255) (lf 778255)) (node (lf 11953940561512599404548) (lf 9150512907644345892928) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664420122824) (lf 120952453365768) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3440961) (lf 9002812842170206535722) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1106053) (lf 3342667) (lf 972875381952938034) (lf 1106053)) (node (lf 12953329821) (lf 102258474057752) (lf 12953329821) (lf 12953329821)) (node (lf 7896134315035445444742) (lf 9150666034429723279432) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7584194605) (lf 882803388063301640) (lf 7584194605) (lf 7584194605))) (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (node (lf 1974447) (lf 10469343260) (lf 1974447) (lf 1974447)) (node (lf 121509793849485) (lf 860285394758287372) (lf 121509793849485) (lf 121509793849485)) (node (lf 136355885383860) (lf 1098955282677268492) (lf 136355885383860) (lf 136355885383860))) (node (node (lf 12013723795) (lf 837769597188259894) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796951) (lf 12885426220) (lf 31339772796951) (lf 31339772796951)) (node (lf 135804116066455) (lf 129749620613158) (lf 135804116066455) (lf 135804116066455)) (node (lf 974943) (lf 8707628896098669903892) (lf 974943) (lf 974943))) (node (node (lf 14698373275) (lf 6641530507245635469328) (lf 14698373275) (lf 14698373275)) (node (lf 4094074909) (lf 119858847760436) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 1062968266563772504) (lf 1990885) (lf 1990885)) (node (lf 3473693) (lf 129749620293668) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2483101701) (lf 3178841) (lf 909830483788398648) (lf 2483101701)) (node (lf 30239724199943) (lf 918833285130780696) (lf 30239724199943) (lf 30239724199943)) (node (lf 13490512069) (lf 131955757547606) (lf 13490512069) (lf 13490512069)) (node (lf 7449731119) (lf 882808885621522440) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720901) (lf 13087408144) (lf 86321394720901) (lf 86321394720901)) (node (lf 92487031301390908245950482) (lf 7084387479601361141788) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 113813078204559) (lf 105013292875796) (lf 113813078204559) (lf 113813078204559)) (node (lf 2039929) (lf 6936777489418304241676) (lf 2039929) (lf 2039929))) (node (node (lf 99516339626131) (lf 12886237248) (lf 99516339626131) (lf 99516339626131)) (node (lf 66524816023607) (lf 981897974504865836) (lf 66524816023607) (lf 66524816023607)) (node (lf 1794139) (lf 990896933328093234) (lf 1794139) (lf 1794139)) (node (lf 1056881) (lf 7231970434992514236436) (lf 1056881) (lf 1056881))) (node (node (lf 103914386186389) (lf 1080943082922672144) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 119858981978166) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 972854491231649800) (lf 7852564549) (lf 7852564549)) (node (lf 3309863) (lf 1062958370958917668) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3285391) (lf 972888576092618808) (lf 2617434119)) (node (lf 129205167055019) (lf 900825483422728216) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416439435) (lf 105012755791880) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974509) (lf 990900775847247880) (lf 1974509) (lf 1974509))) (node (node (lf 5301985295) (lf 918823944650850332) (lf 5301985295) (lf 5301985295)) (node (lf 31339638579237) (lf 8855364982673246896156) (lf 31339638579237) (lf 31339638579237)) (node (lf 1513271052682756168) (lf 1062930883168428052) (lf 1513271052682756168) (lf 1513271052682756168)) (node (lf 17249018073) (lf 7305793435686459179020) (lf 17249018073) (lf 17249018073))) (node (node (lf 14429642899) (lf 13825761358) (lf 14429642899) (lf 14429642899)) (node (lf 94905178124558541550665754) (lf 109962840309806) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126020317460381850) (lf 972882535489667132) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293443) (lf 9002983966861419020308) (lf 3293443) (lf 3293443))) (node (node (lf 8117414157133615939724) (lf 7379562399781945344016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 9150666026733141884986) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1062930883167813640) (lf 16040911047) (lf 16040911047)) (node (lf 3424567) (lf 882808885621522470) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205143287027277828) (lf 3539321) (lf 8707854098070271393852) (lf 9740205143287027277828)) (node (lf 59927477723149) (lf 1117004865827602456) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132458688525) (lf 111057050353672) (lf 51132458688525) (lf 51132458688525)) (node (lf 16309182643) (lf 6936642381429482881036) (lf 16309182643) (lf 16309182643))) (node (node (lf 2214731785) (lf 1597484) (lf 2214731785) (lf 2214731785)) (node (lf 64325524299813) (lf 837769590141796396) (lf 64325524299813) (lf 64325524299813)) (node (lf 1089988771729391762) (lf 120959097602084) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7852630077) (lf 846758097832935444) (lf 7852630077) (lf 7852630077))) (node (node (lf 84628054252200188107210760) (lf 1117012565295038554) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 35738222026781) (lf 102266661453876) (lf 35738222026781) (lf 35738222026781)) (node (lf 17248788641) (lf 909835989198389318) (lf 17248788641) (lf 17248788641)) (node (lf 3408145) (lf 972870983906312228) (lf 3408145) (lf 3408145))) (node (node (lf 1319055) (lf 117657408552976) (lf 1319055) (lf 1319055)) (node (lf 8412634141899923931268) (lf 136352327729216) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960523) (lf 107756703236104) (lf 7449960523) (lf 7449960523)) (node (lf 3547567) (lf 909820588183715882) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597573) (lf 3211601) (lf 9002857882564526833714) (lf 1597573)) (node (lf 1335331) (lf 360472) (lf 1335331) (lf 1335331)) (node (lf 1646665) (lf 117661435084876) (lf 1646665) (lf 1646665)) (node (lf 110016382146554406048989228) (lf 990889780730806280) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957921293) (lf 734172510832263184) (lf 24740957921293) (lf 24740957921293)) (node (lf 1974465) (lf 95667980976156) (lf 1974465) (lf 1974465)) (node (lf 130305886822541) (lf 891817738975625228) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986896951) (lf 882782497342275596) (lf 7986896951) (lf 7986896951))) (node (node (lf 14161436819) (lf 864793393975787578) (lf 14161436819) (lf 14161436819)) (node (lf 65424633258023) (lf 927851479636181036) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108004270018969750) (lf 105014769418282) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2105591) (lf 7231925398996240449556) (lf 2105591) (lf 2105591))) (node (node (lf 18143888187405) (lf 7600761199080276983824) (lf 18143888187405) (lf 18143888187405)) (node (lf 103916399665309) (lf 102266795671606) (lf 103916399665309) (lf 103916399665309)) (node (lf 1990887) (lf 1098999263142862940) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 909830483788398628) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630618117) (lf 3391835) (lf 1062952873400696888) (lf 4630618117)) (node (lf 10846928735012479320070) (lf 1116991671687872536) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1663051) (lf 136355548954736) (lf 1663051) (lf 1663051)) (node (lf 16040943791) (lf 972880879511109640) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 89620666875928) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 133602945179827) (lf 7379562406379015110684) (lf 133602945179827) (lf 133602945179827)) (node (lf 130855776862350) (lf 105013293023252) (lf 130855776862350) (lf 130855776862350)) (node (lf 66528305946681) (lf 9002812825677532119052) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 98966516703378) (lf 1080971125838446656) (lf 98966516703378) (lf 98966516703378)) (node (lf 66524279119897) (lf 16643981356) (lf 66524279119897) (lf 66524279119897)) (node (lf 67626072694811) (lf 107764957872184) (lf 67626072694811) (lf 67626072694811)) (node (lf 8657969217) (lf 7969840197942238478356) (lf 8657969217) (lf 8657969217))) (node (node (lf 88521223348365) (lf 7600869285471334072336) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 7379562422871689527354) (lf 1564847) (lf 1564847)) (node (lf 2007269) (lf 81366276538376) (lf 2007269) (lf 2007269)) (node (lf 3391789) (lf 1062968266563715108) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3457393) (lf 1062968266563715128) (lf 13355901063)) (node (lf 1053937981793255562) (lf 1080969471201902616) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8634004080183119200394) (lf 12818087944) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852679219) (lf 990902974870536200) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892722831) (lf 981874339434151964) (lf 13892722831) (lf 13892722831)) (node (lf 33538661834773) (lf 131951865233436) (lf 33538661834773) (lf 33538661834773)) (node (lf 1728595) (lf 105014769303588) (lf 1728595) (lf 1728595)) (node (lf 1007675) (lf 8117450174931155845132) (lf 1007675) (lf 1007675))) (node (node (lf 963870385950048390) (lf 14362632278) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001394393267) (lf 117659421818926) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241755165) (lf 891820484734795844) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 3758407716) (lf 3178761) (lf 3178761))) (node (node (lf 270351) (lf 9150449830861283524624) (lf 270351) (lf 270351)) (node (lf 1630403) (lf 8043681241621995257920) (lf 1630403) (lf 1630403)) (node (lf 1892553) (lf 97859890610184) (lf 1892553) (lf 1892553)) (node (lf 3391803) (lf 891820483057057830) (lf 3391803) (lf 3391803)))) (node (node (node (lf 2885787659) (lf 3391869) (lf 8707773037675025088580) (lf 2885787659)) (node (lf 1433647) (lf 14362001432) (lf 1433647) (lf 1433647)) (node (lf 5167947789) (lf 118753631862792) (lf 5167947789) (lf 5167947789)) (node (lf 7852679221) (lf 7969660049559096819724) (lf 7852679221) (lf 7852679221))) (node (node (lf 87970662170764) (lf 136352529055788) (lf 87970662170764) (lf 87970662170764)) (node (lf 93091568025198314593222676) (lf 12214255660) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 48934106587207) (lf 134153237332004) (lf 48934106587207) (lf 48934106587207)) (node (lf 14020102023849557459004) (lf 972858889278357524) (lf 14020102023849557459004) (lf 14020102023849557459004))) (node (node (lf 6107144219) (lf 783705503086870544) (lf 6107144219) (lf 6107144219)) (node (lf 4094124085) (lf 8855301945472603127860) (lf 4094124085) (lf 4094124085)) (node (lf 17181671584) (lf 1098987168514957382) (lf 17181671584) (lf 17181671584)) (node (lf 3178773) (lf 846774590507466788) (lf 3178773) (lf 3178773))) (node (node (lf 1564827) (lf 8043744265628499492880) (lf 1564827) (lf 1564827)) (node (lf 47834057990151) (lf 8855355999663247949896) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 93462246801416) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 7231970447087142141994) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 90117) (lf 3227975) (lf 8707746001783609655338) (lf 90117)) (node (lf 2214830105) (lf 900805692213133336) (lf 2214830105) (lf 2214830105)) (node (lf 118211393167559) (lf 9150512912042392404040) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846250187) (lf 945849385739436040) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 3539325) (lf 8707773038774536716358) (lf 9597722763)) (node (lf 11745452175) (lf 1117010363385823256) (lf 11745452175) (lf 11745452175)) (node (lf 51132458639373) (lf 134153237331976) (lf 51132458639373) (lf 51132458639373)) (node (lf 136905641320629) (lf 801717702841630732) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422740499) (lf 864790088998453300) (lf 3422740499) (lf 3422740499)) (node (lf 103366241173652) (lf 918836583665713196) (lf 103366241173652) (lf 103366241173652)) (node (lf 119311441748167) (lf 105015977410598) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056891) (lf 846758097832951828) (lf 1056891) (lf 1056891))) (node (node (lf 10537361547) (lf 918813493921251344) (lf 10537361547) (lf 10537361547)) (node (lf 35738221977629) (lf 8043681235024925491252) (lf 35738221977629) (lf 35738221977629)) (node (lf 827459) (lf 1098989367538212938) (lf 827459) (lf 827459)) (node (lf 3408153) (lf 103358120001572) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335435) (lf 3227987) (lf 9002920932959310135346) (lf 1335435)) (node (lf 1400995) (lf 810743593928343576) (lf 1400995) (lf 1400995)) (node (lf 4899528713) (lf 9150666036628746534988) (lf 4899528713) (lf 4899528713)) (node (lf 130307833233612) (lf 108856349229064) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 81000834017446539126980612) (lf 837759150552727568) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 32439284441139) (lf 7600869292068403839004) (lf 32439284441139) (lf 32439284441139)) (node (lf 1062970472097464460) (lf 972882532268441612) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16712130743) (lf 6936741460621285212172) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944596496389) (lf 981886984287633466) (lf 15944596496389) (lf 15944596496389)) (node (lf 135252682399922) (lf 1117002666804314156) (lf 135252682399922) (lf 135252682399922)) (node (lf 66526426882073) (lf 1062954526829281322) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056383) (lf 891794094777892884) (lf 2056383) (lf 2056383))) (node (node (lf 85835946946058649289785356) (lf 810727101253910544) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 105565801365660) (lf 8855301946572114755638) (lf 105565801365660) (lf 105565801365660)) (node (lf 1990851) (lf 801717702841434120) (lf 1990851) (lf 1990851)) (node (lf 3195173) (lf 1098981670956531748) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 972885277557686328) (lf 13221601413)) (node (lf 32438747488267) (lf 12214255640) (lf 32438747488267) (lf 32438747488267)) (node (lf 99740291233317385788735498) (lf 105013293342740) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 909834881834975240) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379332) (lf 1335320) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 6863008549520194945170) (lf 109961632350236) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 7583948873) (lf 909808494965243924) (lf 7583948873) (lf 7583948873)) (node (lf 13872528070710125068344) (lf 990868890009927692) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1677910035) (lf 13423370312) (lf 1677910035) (lf 1677910035)) (node (lf 11511308769138242387992) (lf 7527091332868290822190) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 121510733373595) (lf 120952655151160) (lf 121510733373595) (lf 121510733373595)) (node (lf 3162371) (lf 7969876226739257507860) (lf 3162371) (lf 3162371))) (node (node (lf 103914386137229) (lf 100065222246416) (lf 103914386137229) (lf 103914386137229)) (node (lf 96718788228421268288241696) (lf 9150485882748046737466) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 846758097832804360) (lf 1892455) (lf 1892455)) (node (lf 3162419) (lf 1062942977795899430) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852209157) (lf 3309941) (lf 7305793462074738245692) (lf 40133852209157)) (node (lf 59926403964965) (lf 963880277192015896) (lf 59926403964965) (lf 59926403964965)) (node (lf 6241755211) (lf 12818251784) (lf 6241755211) (lf 6241755211)) (node (lf 16846332147) (lf 1062970465587003400) (lf 16846332147) (lf 16846332147))) (node (node (lf 13892968591) (lf 100060054863916) (lf 13892968591) (lf 13892968591)) (node (lf 33538930286629) (lf 864786790262095916) (lf 33538930286629) (lf 33538930286629)) (node (lf 12470512453668770955282) (lf 107758515421220) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250203) (lf 8707836057283482812428) (lf 16846250203) (lf 16846250203))) (node (node (lf 31337759285257) (lf 16107462768) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 6863008549512073887796) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832738461) (lf 972885284470063172) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 134148203528228) (lf 3326217) (lf 3326217))) (node (node (lf 188431) (lf 7600977371862391160848) (lf 188431) (lf 188431)) (node (lf 11953832472922519257092) (lf 9150503900445091135552) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 2040049) (lf 111055640756232) (lf 2040049) (lf 2040049)) (node (lf 3350935) (lf 801734195918815274) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3162443) (lf 9003074050948594499626) (lf 548871)) (node (lf 4362346521) (lf 1116978477548142616) (lf 4362346521) (lf 4362346521)) (node (lf 118210990497927) (lf 136352864600136) (lf 118210990497927) (lf 118210990497927)) (node (lf 1941613) (lf 1098971775351734280) (lf 1941613) (lf 1941613))) (node (node (lf 11476787339) (lf 3441023) (lf 9003074066341757288518) (lf 11476787339)) (node (lf 1071961176664260750) (lf 819740897712635932) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 105012755988492) (lf 130305886871749) (lf 130305886871749)) (node (lf 136355885498548) (lf 891789696731217932) (lf 136355885498548) (lf 136355885498548))) (node (node (lf 10403094675) (lf 12080144436) (lf 10403094675) (lf 10403094675)) (node (lf 134153036538004) (lf 900825483422728236) (lf 134153036538004) (lf 134153036538004)) (node (lf 119311441649815) (lf 118760074313766) (lf 119311441649815) (lf 119311441649815)) (node (lf 1007727) (lf 765693304271880212) (lf 1007727) (lf 1007727))) (node (node (lf 14698111123) (lf 1080943082922508304) (lf 14698111123) (lf 14698111123)) (node (lf 4362575901) (lf 8043708256622689763380) (lf 4362575901) (lf 4362575901)) (node (lf 106994141370981130044981282) (lf 1098993765584724050) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375389) (lf 115454224302116) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1089541) (lf 3424599) (lf 9003074055346641010738) (lf 1089541)) (node (lf 10773348923200854310916) (lf 837768490630152216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 136353267253326) (lf 48933166948361) (lf 48933166948361)) (node (lf 7584211047) (lf 120952453529608) (lf 7584211047) (lf 7584211047))) (node (node (lf 86321394720907) (lf 918823943845543952) (lf 86321394720907) (lf 86321394720907)) (node (lf 63225878470707) (lf 7527091322972686172188) (lf 63225878470707) (lf 63225878470707)) (node (lf 5302214727) (lf 1062926485121916940) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 8707628891700623392780) (lf 16577781943) (lf 16577781943))) (node (node (lf 10182836929063844724740) (lf 918841539252813888) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 31339772813337) (lf 1080976068271767596) (lf 31339772813337) (lf 31339772813337)) (node (lf 16711885015) (lf 882803389875388466) (lf 16711885015) (lf 16711885015)) (node (lf 1153058960071049406) (lf 990873288056438804) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 85837127663780156267462668) (lf 918813493921415184) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 9150485880549023481910) (lf 532543) (lf 532543)) (node (lf 7852630117) (lf 891789696731021320) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 1062957271447273508) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3178861) (lf 972886377069330488) (lf 4764803079)) (node (lf 90068884532266470469812234) (lf 864793387331960856) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 129207314784459) (lf 115461539487826) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194349) (lf 1098986069003108360) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301739535) (lf 810737553593761820) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 112160655638556) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 5167980561) (lf 990896931314827284) (lf 5167980561) (lf 5167980561)) (node (lf 17249018101) (lf 7969840193544191967244) (lf 17249018101) (lf 17249018101))) (node (node (lf 5838659591) (lf 13691543628) (lf 5838659591) (lf 5838659591)) (node (lf 67623924949035) (lf 105564793733166) (lf 67623924949035) (lf 67623924949035)) (node (lf 990912328639266970) (lf 134148203995192) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227907) (lf 9002920916466635718676) (lf 3227907) (lf 3227907))) (node (node (lf 6936696433977169445004) (lf 102264245534736) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 17248559293) (lf 119859250413626) (lf 17248559293) (lf 17248559293)) (node (lf 1958119) (lf 945837291111350280) (lf 1958119) (lf 1958119)) (node (lf 3326259) (lf 118753161838630) (lf 3326259) (lf 3326259)))) (node (node (node (lf 9740205138888510980100) (lf 3424633) (lf 7969885255928744820796) (lf 9740205138888510980100)) (node (lf 33538124849165) (lf 927853678659469336) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928551710789) (lf 107758515421192) (lf 59928551710789) (lf 59928551710789)) (node (lf 16577880243) (lf 6272559594774731063308) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973577) (lf 112161125400620) (lf 1140973577) (lf 1140973577)) (node (lf 64325255864357) (lf 864790088797028396) (lf 64325255864357) (lf 64325255864357)) (node (lf 133605092909203) (lf 115461539381284) (lf 133605092909203) (lf 133605092909203)) (node (lf 8255348845) (lf 765693303332306964) (lf 8255348845) (lf 8255348845))) (node (node (lf 48932092846089) (lf 16644595832) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548349) (lf 8855256909476329340980) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 1062957271447494724) (lf 778319) (lf 778319)) (node (lf 3260685) (lf 882798990016725028) (lf 3260685) (lf 3260685))) (node (node (lf 86441664369572614215221262) (lf 7896134284241535614992) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 112713432342661) (lf 117660629778496) (lf 112713432342661) (lf 112713432342661)) (node (lf 1925227) (lf 129749620129800) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 846770192461004842) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138821) (lf 3490125) (lf 1062947375842525234) (lf 1138821)) (node (lf 1319069) (lf 105557411594264) (lf 1319069) (lf 1319069)) (node (lf 8486430125394151096454) (lf 113263388508236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722466349) (lf 891810587452260360) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 13624500363) (lf 89619861889040) (lf 13624500363) (lf 13624500363)) (node (lf 12953444497) (lf 1116978477548273692) (lf 12953444497) (lf 12953444497)) (node (lf 130305886871693) (lf 105012756152332) (lf 130305886871693) (lf 130305886871693)) (node (lf 2023543) (lf 765688905285812236) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 864791194952532022) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508531) (lf 1080969471201902636) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108004270019068102) (lf 134153237332006) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 909407) (lf 9002776801278559600660) (lf 909407) (lf 909407))) (node (node (lf 8043618171440365453450) (lf 6862891436130552741904) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 4094009373) (lf 131953475846196) (lf 4094009373) (lf 4094009373)) (node (lf 1876163) (lf 1098997069152944216) (lf 1876163) (lf 1876163)) (node (lf 3490077) (lf 134148203675684) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630585349) (lf 3211609) (lf 945859281344233528) (lf 4630585349)) (node (lf 56628540203047) (lf 12080021528) (lf 56628540203047) (lf 56628540203047)) (node (lf 14564270279) (lf 136353804124246) (lf 14564270279) (lf 14564270279)) (node (lf 16175194347) (lf 891816085010481160) (lf 16175194347) (lf 16175194347))) (node (node (lf 112709673787525) (lf 981874338628845584) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031319405306755432466) (lf 7379535384781250838556) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 130855776895174) (lf 860280997248581652) (lf 130855776895174) (lf 130855776895174)) (node (lf 66528440393817) (lf 7231925394598193938444) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 99516339626117) (lf 13087801408) (lf 99516339626117) (lf 99516339626117)) (node (lf 66524279136281) (lf 14362001452) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398278219) (lf 1062954527366152242) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056833) (lf 7305757411287486660628) (lf 1056833) (lf 1056833))) (node (node (lf 121506572230805) (lf 1116971880478507024) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 131953610063926) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 990868890009567240) (lf 7852564517) (lf 7852564517)) (node (lf 3326247) (lf 1098987168514752548) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 990902974870536248) (lf 4764917767)) (node (lf 129204361715851) (lf 918839882200645656) (lf 129204361715851) (lf 129204361715851)) (node (lf 129206509461643) (lf 76972189384712) (lf 129206509461643) (lf 129206509461643)) (node (lf 2105585) (lf 1062958370958917640) (lf 2105585) (lf 2105585))) (node (node (lf 9731956875) (lf 927831143905607708) (lf 9731956875) (lf 9731956875)) (node (lf 31339638579221) (lf 9150512887853136592924) (lf 31339638579221) (lf 31339638579221)) (node (lf 1513252360850833424) (lf 1098983322371915796) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 1153058410315284696) (lf 7453367388276404027404) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 12282159239) (lf 13826023502) (lf 12282159239) (lf 12282159239)) (node (lf 94905178124558541550600218) (lf 9150485876150976970798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1810525) (lf 990895278490615868) (lf 1810525) (lf 1810525)) (node (lf 3318163) (lf 9003001981259928535060) (lf 3318163) (lf 3318163))) (node (node (lf 8117414155484147122316) (lf 7600923328666862616592) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 614467) (lf 7527172407557188288576) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 1098959680723648520) (lf 16577781959) (lf 16577781959)) (node (lf 3211577) (lf 891816085010481190) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1138699) (lf 3187075) (lf 9003074060844199149628) (lf 1138699)) (node (lf 11068532865973856059428) (lf 13825064984) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928551710733) (lf 115461539381256) (lf 59928551710733) (lf 59928551710733)) (node (lf 9224480056519836713138) (lf 7231790286609372577804) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 119857706909740) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325524299797) (lf 864791188308672556) (lf 64325524299797) (lf 64325524299797)) (node (lf 1089990970752647314) (lf 120952655151140) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7852499005) (lf 882786895388770324) (lf 7852499005) (lf 7852499005))) (node (node (lf 1269787) (lf 1117024659922944112) (lf 1269787) (lf 1269787)) (node (lf 4362575931) (lf 7379562419573154644020) (lf 4362575931) (lf 4362575931)) (node (lf 17181671640) (lf 945864779774967878) (lf 17181671640) (lf 17181671640)) (node (lf 3440913) (lf 1062942977795899428) (lf 3440913) (lf 3440913))) (node (node (lf 1564833) (lf 119856431841296) (lf 1564833) (lf 1564833)) (node (lf 1026930679425286276) (lf 9150666030031676768320) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8255266891) (lf 115454224154632) (lf 8255266891) (lf 8255266891)) (node (lf 3178821) (lf 972870983906426922) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138823) (lf 3244369) (lf 8707746006181656166450) (lf 1138823)) (node (lf 303139) (lf 117653515894808) (lf 303139) (lf 303139)) (node (lf 4899528773) (lf 119860458373196) (lf 4899528773) (lf 4899528773)) (node (lf 1080994218402152652) (lf 1062947375842476040) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 42333143965709) (lf 702640711203520528) (lf 42333143965709) (lf 42333143965709)) (node (lf 1974417) (lf 6715425576528734748700) (lf 1974417) (lf 1974417)) (node (lf 130306960629901) (lf 891789698409218060) (lf 130306960629901) (lf 130306960629901)) (node (lf 7986667575) (lf 891789696731234316) (lf 7986667575) (lf 7986667575))) (node (node (lf 7748434236364146507923) (lf 918836589504331834) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 13422362668) (lf 65424633159703) (lf 65424633159703)) (node (lf 1108003719927611542) (lf 882810541734133802) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105583) (lf 7305712375291212873748) (lf 2105583) (lf 2105583))) (node (node (lf 33537050976269) (lf 85771570872336) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557138589) (lf 7379562420672666271798) (lf 106115557138589) (lf 106115557138589)) (node (lf 1892515) (lf 1099008059235991647) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 945859281344233508) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 1098981670956531768) (lf 2483200005)) (node (lf 10847144907794593103878) (lf 864791188308672536) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385855918146) (lf 8855419057754612645974) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040911055) (lf 990895278289027080) (lf 16040911055) (lf 16040911055))) (node (node (lf 7526974222789667537028) (lf 10939105304) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102816485367955) (lf 105563585773596) (lf 102816485367955) (lf 102816485367955)) (node (lf 1071970524325265550) (lf 860290892853379092) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13872528070710259515448) (lf 846753699786588172) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 98966046916740) (lf 1116998271643877440) (lf 98966046916740) (lf 98966046916740)) (node (lf 66524816023577) (lf 1117012562409111596) (lf 66524816023577) (lf 66524816023577)) (node (lf 104576584825608357357961242) (lf 107758515421240) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105593) (lf 8117414150532183326740) (lf 2105593) (lf 2105593))) (node (node (lf 103914654638229) (lf 98965710602256) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 7527136375461634375738) (lf 1581121) (lf 1581121)) (node (lf 1876165) (lf 81366410756104) (lf 1876165) (lf 1876165)) (node (lf 3457325) (lf 1098997064119549988) (lf 3457325) (lf 3457325)))) (node (node (node (lf 108861718642823) (lf 3482023) (lf 1098997064119550008) (lf 108861718642823)) (node (lf 1053944578863022218) (lf 1116998268757737496) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8634058123378647646346) (lf 6375637000) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7986896947) (lf 1098989367538040840) (lf 7986896947) (lf 7986896947))) (node (node (lf 11745222795) (lf 1080953531236483100) (lf 11745222795) (lf 11745222795)) (node (lf 64325524299827) (lf 136349911810076) (lf 64325524299827) (lf 64325524299827)) (node (lf 50033618214931) (lf 105015306240036) (lf 50033618214931) (lf 50033618214931)) (node (lf 8255332443) (lf 8707745985290935238668) (lf 8255332443) (lf 8255332443))) (node (node (lf 13745439023113) (lf 14362894422) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399583387) (lf 119858445107246) (lf 103916399583387) (lf 103916399583387)) (node (lf 1567303803656044572) (lf 909834889686761540) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3211529) (lf 103358119854116) (lf 3211529) (lf 3211529))) (node (node (lf 778273) (lf 7527172381168909221904) (lf 778273) (lf 778273)) (node (lf 1663171) (lf 8855337980866691924032) (lf 1663171) (lf 1663171)) (node (lf 1974501) (lf 3758391304) (lf 1974501) (lf 1974501)) (node (lf 3440955) (lf 1062957271447273510) (lf 3440955) (lf 3440955)))) (node (node (node (lf 5033271307) (lf 3416479) (lf 8707809066472044118084) (lf 5033271307)) (node (lf 25841409253391) (lf 14630469656) (lf 25841409253391) (lf 25841409253391)) (node (lf 7315628109) (lf 120952453586952) (lf 7315628109) (lf 7315628109)) (node (lf 8121131109) (lf 8707529812508821061644) (lf 8121131109) (lf 8121131109))) (node (node (lf 1204243) (lf 11677319203) (lf 1204243) (lf 1204243)) (node (lf 103915996995733) (lf 963870381587218476) (lf 103915996995733) (lf 103915996995733)) (node (lf 65426781003799) (lf 134148203995172) (lf 65426781003799) (lf 65426781003799)) (node (lf 14020102023849557327932) (lf 990873288056274964) (lf 14020102023849557327932) (lf 14020102023849557327932))) (node (node (lf 3959644179) (lf 819734300642705424) (lf 3959644179) (lf 3959644179)) (node (lf 33539064438813) (lf 9150449850652492824628) (lf 33539064438813) (lf 33539064438813)) (node (lf 17181638816) (lf 972888583004946506) (lf 17181638816) (lf 17181638816)) (node (lf 3195157) (lf 882803388063301668) (lf 3195157) (lf 3195157))) (node (node (lf 1237135) (lf 9150666003643397701648) (lf 1237135) (lf 1237135)) (node (lf 98531217821735768226848834) (lf 9150503904843137646664) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15906726091) (lf 846770192460890120) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 7969840210036866383914) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 9002893906963499352106) (lf 155653)) (node (lf 2214830097) (lf 927827290380009496) (lf 2214830097) (lf 2214830097)) (node (lf 127007486189767) (lf 117661166649416) (lf 127007486189767) (lf 127007486189767)) (node (lf 16846250155) (lf 972870983906312200) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 3359103) (lf 8707809067571555745862) (lf 10403029131)) (node (lf 16040452267) (lf 1080983764853276696) (lf 16040452267) (lf 16040452267)) (node (lf 59928551661581) (lf 134148203995144) (lf 59928551661581) (lf 59928551661581)) (node (lf 136905641205941) (lf 76969572335628) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 5570256915) (lf 918833290969448500) (lf 5570256915) (lf 5570256915)) (node (lf 134153036538034) (lf 12482723884) (lf 134153036538034) (lf 134153036538034)) (node (lf 135804250415315) (lf 107764957872166) (lf 135804250415315) (lf 135804250415315)) (node (lf 1056887) (lf 882786895388786708) (lf 1056887) (lf 1056887))) (node (node (lf 12550643867) (lf 927820693310210064) (lf 12550643867) (lf 12550643867)) (node (lf 4362575925) (lf 8855337974269622157364) (lf 4362575925) (lf 4362575925)) (node (lf 876647) (lf 972892981051457618) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 107756703383588) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597579) (lf 3277139) (lf 9002956961756329164850) (lf 1597579)) (node (lf 1466531) (lf 900815587817930776) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 117661569302606) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957302001868) (lf 111055640920072) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 81000834017453136398098442) (lf 864780748316999696) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 32439150206995) (lf 98966515908636) (lf 32439150206995) (lf 32439150206995)) (node (lf 8707854107422429315212) (lf 972854491702034444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16577880279) (lf 7231889365801174908940) (lf 16577880279) (lf 16577880279))) (node (node (lf 29139004497941) (lf 1080966176089964602) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107989974220161174) (lf 927853678659469356) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 66526426767385) (lf 105015306289202) (lf 66526426767385) (lf 66526426767385)) (node (lf 2023663) (lf 909808493555810324) (lf 2023663) (lf 2023663))) (node (node (lf 85837127537679366701088780) (lf 837748699420786704) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 103916332548252) (lf 9150449851752004452406) (lf 103916332548252) (lf 103916332548252)) (node (lf 1990819) (lf 76969572139016) (lf 1990819) (lf 1990819)) (node (lf 3227941) (lf 891820483057057828) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221666949) (lf 3162467) (lf 990899676335603768) (lf 13221666949)) (node (lf 58827831894059) (lf 963870381587218456) (lf 58827831894059) (lf 58827831894059)) (node (lf 120410416455883) (lf 12818571300) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211053) (lf 945863679390810120) (lf 7584211053) (lf 7584211053))) (node (node (lf 1171471) (lf 1597464) (lf 1171471) (lf 1171471)) (node (lf 8929061901273753084066) (lf 8855337961075482624028) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5302198289) (lf 945860935041040404) (lf 5302198289) (lf 5302198289)) (node (lf 16712130805) (lf 1062926485121597452) (lf 16712130805) (lf 16712130805))) (node (node (lf 1677910023) (lf 981894680869027912) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 100067235512366) (lf 1531963) (lf 1531963)) (node (lf 138003407855819) (lf 129755190755384) (lf 138003407855819) (lf 138003407855819)) (node (lf 3187075) (lf 8707745989688981749780) (lf 3187075) (lf 3187075))) (node (node (lf 121506572181645) (lf 9150404794865009737744) (lf 121506572181645) (lf 121506572181645)) (node (lf 11806492703664705601568) (lf 112162668904506) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449927719) (lf 882786895388639240) (lf 7449927719) (lf 7449927719)) (node (lf 3195187) (lf 97860293378086) (lf 3195187) (lf 3195187)))) (node (node (node (lf 40133852274697) (lf 3342709) (lf 7969876248729490063420) (lf 40133852274697)) (node (lf 33538124898317) (lf 981894675969933336) (lf 33538124898317) (lf 33538124898317)) (node (lf 7315497035) (lf 105015977410568) (lf 7315497035) (lf 7315497035)) (node (lf 16443662547) (lf 1098999263142838280) (lf 16443662547) (lf 16443662547))) (node (node (lf 7600842263877932630150) (lf 102265520603180) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538930286613) (lf 11677319212) (lf 33538930286613) (lf 33538930286613)) (node (lf 102158438020456222074355730) (lf 108864469516324) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846250171) (lf 8707854071681992327180) (lf 16846250171) (lf 16846250171))) (node (node (lf 48929945329673) (lf 16107044931) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150620029082) (lf 7084369478396991160372) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 121510666272924) (lf 972885278027612228) (lf 121510666272924) (lf 121510666272924)) (node (lf 3178765) (lf 801734195516096548) (lf 3178765) (lf 3178765))) (node (node (lf 778263) (lf 112159850332176) (lf 778263) (lf 778263)) (node (lf 97926681079912863791333380) (lf 113262583201856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974473) (lf 115454224138248) (lf 1974473) (lf 1974473)) (node (lf 3375425) (lf 6936777505910978658346) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3195211) (lf 846774590507515954) (lf 155659)) (node (lf 4362346513) (lf 98959536521240) (lf 4362346513) (lf 4362346513)) (node (lf 127008023109831) (lf 8043744296414825070664) (lf 127008023109831) (lf 127008023109831)) (node (lf 7584194667) (lf 97860293378056) (lf 7584194667) (lf 7584194667))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 1581231) (lf 864776894657429532) (lf 1581231) (lf 1581231)) (node (lf 112713566560397) (lf 76972189581324) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117027414004498612) (lf 972854491231846412) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 12013707411) (lf 981883685752750132) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 918839882200645676) (lf 1499191) (lf 1499191)) (node (lf 135804250415255) (lf 120959097602086) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007711) (lf 6936741465019331723284) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 1116971880478343184) (lf 12550627467) (lf 12550627467)) (node (lf 33538661785629) (lf 8855364995867386429492) (lf 33538661785629) (lf 33538661785629)) (node (lf 1892581) (lf 990910678095855704) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 118753161838628) (lf 3391773) (lf 3391773)))) (node (node (node (lf 872488965) (lf 3490135) (lf 882808885621522488) (lf 872488965)) (node (lf 10773348927598900822020) (lf 864790088797028376) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 5973286921) (lf 9150666037728258162766) (lf 5973286921) (lf 5973286921)) (node (lf 7584211023) (lf 129749620293640) (lf 7584211023) (lf 7584211023))) (node (node (lf 112709673787531) (lf 927831143100301328) (lf 112709673787531) (lf 112709673787531)) (node (lf 92484965266054652776169490) (lf 100066027552796) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644899552838074382) (lf 1098955282677751820) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577650871) (lf 9002776796880513089548) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182836931262867980292) (lf 927847087293972544) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524279136309) (lf 1117004865827602476) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885001) (lf 909832140035276850) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 1062930883168108564) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736230924) (lf 9664036880) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 9150503894947532996662) (lf 516155) (lf 516155)) (node (lf 7315693637) (lf 909804095508938760) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 1098986069003108388) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2617368583) (lf 3244397) (lf 1062958370958917688) (lf 2617368583)) (node (lf 90068884532267569981440010) (lf 900822184887795736) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410282221707) (lf 118760074371160) (lf 120410282221707) (lf 120410282221707)) (node (lf 1974511) (lf 945864778902454280) (lf 1974511) (lf 1974511))) (node (node (lf 3154239499) (lf 837759151358033948) (lf 3154239499) (lf 3154239499)) (node (lf 1482805) (lf 8855355975473992138780) (lf 1482805) (lf 1482805)) (node (lf 7583932433) (lf 990873288258060308) (lf 7583932433) (lf 7583932433)) (node (lf 141303956283609) (lf 8707709956493916209164) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 5838921751) (lf 13691805772) (lf 5838921751) (lf 5838921751)) (node (lf 67623924883483) (lf 7527172397661583638574) (lf 67623924883483) (lf 67623924883483)) (node (lf 1126020867820241050) (lf 882810542942093372) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3260675) (lf 9002956945263654748180) (lf 3260675) (lf 3260675))) (node (node (lf 8117288054694580748428) (lf 8043618164838932889616) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1153027620231151776) (lf 131953878499386) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 2023655) (lf 972858889278226440) (lf 2023655) (lf 2023655)) (node (lf 3424565) (lf 120952453529638) (lf 3424565) (lf 3424565)))) (node (node (node (lf 9740205143286557491204) (lf 3449251) (lf 8707836083671761879100) (lf 9740205143286557491204)) (node (lf 59927477723173) (lf 13690830872) (lf 59927477723173) (lf 59927477723173)) (node (lf 42336231399437) (lf 108858027065352) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315731) (lf 6567707499954620760076) (lf 16846315731) (lf 16846315731))) (node (node (lf 18143082815497) (lf 113260637044780) (lf 18143082815497) (lf 18143082815497)) (node (lf 64325255864341) (lf 900818886352863276) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089990970954113218) (lf 115455096930340) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8658002029) (lf 801722100888141844) (lf 8658002029) (lf 8658002029))) (node (node (lf 84628054144109948558278664) (lf 981902379597906006) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 35738222026805) (lf 9150404814656219037748) (lf 35738222026805) (lf 35738222026805)) (node (lf 17248788697) (lf 1098986074036666436) (lf 17248788697) (lf 17248788697)) (node (lf 3293453) (lf 891806189405683748) (lf 3293453) (lf 3293453))) (node (node (lf 1319067) (lf 8855364976076177129488) (lf 1319067) (lf 1319067)) (node (lf 1026932878649893058) (lf 119859653066816) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315742795) (lf 134148203511816) (lf 7315742795) (lf 7315742795)) (node (lf 3506497) (lf 882798990016839722) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204357) (lf 3490127) (lf 1098976173398360114) (lf 1204357)) (node (lf 1319057) (lf 109955994976280) (lf 1319057) (lf 1319057)) (node (lf 8486466154191170060422) (lf 7896134317226884448332) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315693613) (lf 909824986230177800) (lf 7315693613) (lf 7315693613))) (node (node (lf 1155085) (lf 10939293740) (lf 1155085) (lf 1155085)) (node (lf 16174669969) (lf 7527055294175667142684) (lf 16174669969) (lf 16174669969)) (node (lf 130306960629957) (lf 882810539720867852) (lf 130306960629957) (lf 130306960629957)) (node (lf 8121147479) (lf 76969572352012) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 13087719478) (lf 12013756563) (lf 12013756563)) (node (lf 65424767508503) (lf 1116998268757737516) (lf 65424767508503) (lf 65424767508503)) (node (lf 972895731106496662) (lf 134148203995174) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 115457138689183988937637950) (lf 801722101290909716) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1286173) (lf 7084252365015470014480) (lf 1286173) (lf 1286173)) (node (lf 106115557187765) (lf 136351522422836) (lf 106115557187765) (lf 106115557187765)) (node (lf 1876131) (lf 1098997064119607384) (lf 1876131) (lf 1876131)) (node (lf 3522845) (lf 882808885621522468) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 972880879511109688) (lf 1409392645)) (node (lf 56628003266567) (lf 981883680853491736) (lf 56628003266567) (lf 56628003266567)) (node (lf 14564270277) (lf 131956025983066) (lf 14564270277) (lf 14564270277)) (node (lf 16175194319) (lf 909830483788398600) (lf 16175194319) (lf 16175194319))) (node (node (lf 112710479126669) (lf 1080953530431176720) (lf 112710479126669) (lf 112710479126669)) (node (lf 102816619602099) (lf 102265050841116) (lf 102816619602099) (lf 102816619602099)) (node (lf 113813011087502) (lf 860285395295158292) (lf 113813011087502) (lf 113813011087502)) (node (lf 66528440393785) (lf 7969795157547918180364) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 810733704834072708) (lf 981890282822516800) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953542169) (lf 14630469676) (lf 35737953542169) (lf 35737953542169)) (node (lf 67626072694859) (lf 1098983324385181746) (lf 67626072694859) (lf 67626072694859)) (node (lf 8658034801) (lf 7453331363877431509012) (lf 8658034801) (lf 8658034801))) (node (node (lf 103914386186381) (lf 95667175669776) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564859) (lf 136351656640566) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 1062926485121237000) (lf 6778560549) (lf 6778560549)) (node (lf 3162411) (lf 1062960569982205988) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3408241) (lf 1062960569982206008) (lf 4765048839)) (node (lf 837765199679471754) (lf 927847081589604376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8634058124478226456770) (lf 105013292728328) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1990771) (lf 1098987168514752520) (lf 1990771) (lf 1990771))) (node (node (lf 9731956871) (lf 10940022812) (lf 9731956871) (lf 9731956871)) (node (lf 64325255864371) (lf 117658213859356) (lf 64325255864371) (lf 64325255864371)) (node (lf 12396716463577138528272) (lf 1098959680724262932) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 2056315) (lf 7748515293456293724172) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 981897979403911246) (lf 14429642887) (lf 14429642887)) (node (lf 103916399648939) (lf 112161863598126) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869901) (lf 1098981670956818492) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 9003074038853966594068) (lf 3326211) (lf 3326211))) (node (node (lf 8117414157133615890572) (lf 105562780467216) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 680003) (lf 7600959383852160712768) (lf 680003) (lf 680003)) (node (lf 1974503) (lf 2550431752) (lf 1974503) (lf 1974503)) (node (lf 3277113) (lf 1062952873400696870) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1006739467) (lf 3219847) (lf 7969885260326791331908) (lf 1006739467)) (node (lf 11068532865973856059404) (lf 1080977167783411736) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 6241755205) (lf 115455096930312) (lf 6241755205) (lf 6241755205)) (node (lf 2007157) (lf 7305577262904345001996) (lf 2007157) (lf 2007157))) (node (node (lf 9731956877) (lf 131952334995500) (lf 9731956877) (lf 9731956877)) (node (lf 64324987297813) (lf 900819985864507436) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929206034056095482002) (lf 129755190755364) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7315628093) (lf 891794094777729044) (lf 7315628093) (lf 7315628093))) (node (node (lf 1946378251) (lf 702640708586242064) (lf 1946378251) (lf 1946378251)) (node (lf 33539064504365) (lf 7527136372163099492404) (lf 33539064504365) (lf 33539064504365)) (node (lf 14765719712) (lf 1062958376529264710) (lf 14765719712) (lf 14765719712)) (node (lf 3457297) (lf 1098971775351734308) (lf 3457297) (lf 3457297))) (node (node (lf 1269911) (lf 131951059927056) (lf 1269911) (lf 1269911)) (node (lf 1026932878448541828) (lf 7600977402648716738632) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7181262891) (lf 120952453382152) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 1062942977796014122) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 9002893911361545863218) (lf 1204359)) (node (lf 319523) (lf 119852807585816) (lf 319523) (lf 319523)) (node (lf 48933166964805) (lf 131955086458956) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957302051044) (lf 1098976173398310920) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 42334217707533) (lf 89619861700624) (lf 42334217707533) (lf 42334217707533)) (node (lf 16174817425) (lf 6862999529118679597084) (lf 16174817425) (lf 16174817425)) (node (lf 1062970472097464516) (lf 909804096918732812) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16712130803) (lf 972854491231862796) (lf 16712130803) (lf 16712130803))) (node (node (lf 1220629) (lf 927843788759089210) (lf 1220629) (lf 1220629)) (node (lf 93694038668630720082395158) (lf 963880277192015916) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1777753) (lf 882798991828877354) (lf 1777753) (lf 1777753)) (node (lf 2105535) (lf 9002812830075578630164) (lf 2105535) (lf 2105535))) (node (node (lf 51129237020685) (lf 8855139796094808195088) (lf 51129237020685) (lf 51129237020685)) (node (lf 864795044787683484) (lf 7527136373262611120182) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 1990891) (lf 666609712007053320) (lf 1990891) (lf 1990891)) (node (lf 3490079) (lf 972880879511109668) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3277149) (lf 891820483057057848) (lf 4630683653)) (node (lf 10847144912192639614982) (lf 900819985864507416) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99739700883462732043010058) (lf 9150666044325327929434) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 1062952873400696840) (lf 16040911023) (lf 16040911023))) (node (node (lf 918813498284261508) (lf 100066497314840) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 133603213615283) (lf 9150449837458353291292) (lf 133603213615283) (lf 133603213615283)) (node (lf 5302231113) (lf 882810540257738772) (lf 5302231113) (lf 5302231113)) (node (lf 113643749955258445950812216) (lf 882782497342423052) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 810733704834072708) (lf 918844286085726280) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11511056563710617616408) (lf 1117024657037197356) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 104576584825608357357895706) (lf 115461539381304) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 17249018049) (lf 8707709960891962720276) (lf 17249018049) (lf 17249018049))) (node (node (lf 121506840682645) (lf 8855247882485865283600) (lf 121506840682645) (lf 121506840682645)) (node (lf 70922862534689) (lf 105565599039546) (lf 70922862534689) (lf 70922862534689)) (node (lf 16443613413) (lf 765693303332175880) (lf 16443613413) (lf 16443613413)) (node (lf 3359023) (lf 1099008059235991588) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 1062970465587003448) (lf 13745036271623)) (node (lf 8633913991695749628042) (lf 918844280247222296) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8634058124478159274122) (lf 12818104328) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255332435) (lf 990907372917112840) (lf 8255332435) (lf 8255332435))) (node (node (lf 13892706443) (lf 98966985670700) (lf 13892706443) (lf 13892706443)) (node (lf 29140480991253) (lf 9150666010240467468316) (lf 29140480991253) (lf 29140480991253)) (node (lf 12470512453668972421186) (lf 12818251812) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8255135803) (lf 9002893890470824935436) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759301653) (lf 14631067738) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001394393259) (lf 131953073193006) (lf 138001394393259) (lf 138001394393259)) (node (lf 14832853197) (lf 909834883244310596) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 107756703236132) (lf 3227913) (lf 3227913))) (node (node (lf 221207) (lf 7600959357463881646096) (lf 221207) (lf 221207)) (node (lf 1728707) (lf 9150485886046581620800) (lf 1728707) (lf 1728707)) (node (lf 2040037) (lf 103358119837704) (lf 2040037) (lf 2040037)) (node (lf 3473723) (lf 1062958370958917670) (lf 3473723) (lf 3473723)))) (node (node (node (lf 5033287691) (lf 3441021) (lf 8707836088069808390212) (lf 5033287691)) (node (lf 61026049810471) (lf 16107044888) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241755149) (lf 120952655151112) (lf 6241755149) (lf 6241755149)) (node (lf 8121131061) (lf 9002677717688710758412) (lf 8121131061) (lf 8121131061))) (node (node (lf 1812111379) (lf 11678277678) (lf 1812111379) (lf 1812111379)) (node (lf 134702859460787) (lf 1116992771199516716) (lf 134702859460787) (lf 134702859460787)) (node (lf 103366625961301253300994070) (lf 105014769303590) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 14020102023849020457020) (lf 1062930883167944724) (lf 14020102023849020457020) (lf 14020102023849020457020))) (node (node (lf 6107389979) (lf 837748699420622864) (lf 6107389979) (lf 6107389979)) (node (lf 4094124077) (lf 7527172400960118521908) (lf 4094124077) (lf 4094124077)) (node (lf 843877) (lf 990902975072010314) (lf 843877) (lf 843877)) (node (lf 3277077) (lf 891810587452260388) (lf 3277077) (lf 3277077))) (node (node (lf 1564823) (lf 810733698323546136) (lf 1564823) (lf 1564823)) (node (lf 98530627489893313900199942) (lf 113263120072776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906726059) (lf 882798990016725000) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 8117414162626811232298) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 8707755008982864412714) (lf 90119)) (node (lf 4362346525) (lf 10469212184) (lf 4362346525) (lf 4362346525)) (node (lf 113812943986823) (lf 119860189937736) (lf 113812943986823) (lf 113812943986823)) (node (lf 15772246187) (lf 990885382684229640) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 3383707) (lf 8707836089169320017990) (lf 11476770955)) (node (lf 16040452239) (lf 1117024657037197336) (lf 16040452239) (lf 16040452239)) (node (lf 100344827939107644646129676) (lf 860268902083624972) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136355885498596) (lf 846753699786424332) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5570453523) (lf 927840490224205876) (lf 5570453523) (lf 5570453523)) (node (lf 134152566751380) (lf 981886979388424236) (lf 134152566751380) (lf 134152566751380)) (node (lf 119311441748119) (lf 111063492804646) (lf 119311441748119) (lf 119311441748119)) (node (lf 1056863) (lf 1098959680723795988) (lf 1056863) (lf 1056863))) (node (node (lf 14698127515) (lf 9663873040) (lf 14698127515) (lf 14698127515)) (node (lf 35738221912093) (lf 112162266251316) (lf 35738221912093) (lf 35738221912093)) (node (lf 942183) (lf 1062964968028889170) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 108856349229092) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1335443) (lf 3342675) (lf 9002983983354093436978) (lf 1335443)) (node (lf 10773132750418740527108) (lf 11677319192) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973286981) (lf 119860592590926) (lf 5973286981) (lf 5973286981)) (node (lf 1957999) (lf 115454224302088) (lf 1957999) (lf 1957999))) (node (node (lf 81000834017453136196747268) (lf 878307490117713936) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 63225878454323) (lf 7896017197248293535772) (lf 63225878454323) (lf 63225878454323)) (node (lf 1062970472097415308) (lf 990868890211549196) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16577880247) (lf 7305676342096147333132) (lf 16577880247) (lf 16577880247))) (node (node (lf 83417800140907063963435012) (lf 1116994973108994106) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135252682399894) (lf 13690830892) (lf 135252682399894) (lf 135252682399894)) (node (lf 1549287205854838808) (lf 860290894866645042) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 2023615) (lf 945837291111645204) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280084) (lf 864770297587662864) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 105565801316508) (lf 7527172402059630149686) (lf 105565801316508) (lf 105565801316508)) (node (lf 8929278100447367282850) (lf 846753699786227720) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3260709) (lf 909834881834975268) (lf 3260709) (lf 3260709)))) (node (node (node (lf 107762072780933) (lf 3309923) (lf 1062957271447273528) (lf 107762072780933)) (node (lf 90068884532267570048622626) (lf 1080963973643681816) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 129206509478091) (lf 12818571302) (lf 129206509478091) (lf 129206509478091)) (node (lf 8657969261) (lf 972885277557686280) (lf 8657969261) (lf 8657969261))) (node (node (lf 1140973579) (lf 136350381572120) (lf 1140973579) (lf 1140973579)) (node (lf 8929043885775664726162) (lf 9150485866255372320796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 7583948817) (lf 945837291984273428) (lf 7583948817) (lf 7583948817)) (node (lf 136905775554777) (lf 1098955282677432332) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 3691192343) (lf 1080973872671359048) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 102266258800686) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855771) (lf 129749620613176) (lf 138003407855771) (lf 138003407855771)) (node (lf 3195139) (lf 9002893894868871446548) (lf 3195139) (lf 3195139))) (node (node (lf 121508719730837) (lf 7084387473004291375120) (lf 121508719730837) (lf 121508719730837)) (node (lf 11806492703664705568800) (lf 113262180548666) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986798631) (lf 891794094777597960) (lf 7986798631) (lf 7986798631)) (node (lf 3227955) (lf 1098976173398310950) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 8707746011679214305340) (lf 9739988966106397196292)) (node (lf 59927477723179) (lf 1080973869248479256) (lf 59927477723179) (lf 59927477723179)) (node (lf 5167996941) (lf 107756703440904) (lf 5167996941) (lf 5167996941)) (node (lf 16443662515) (lf 1099008059235991560) (lf 16443662515) (lf 16443662515))) (node (node (lf 1187857) (lf 105564055535660) (lf 1187857) (lf 1187857)) (node (lf 64325524332597) (lf 819754091852234796) (lf 64325524332597) (lf 64325524332597)) (node (lf 133605361377491) (lf 111063492804644) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846119099) (lf 9003074034455920082956) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846101) (lf 16107724912) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227824150619963546) (lf 7379517383576880857140) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778331) (lf 990899676537126980) (lf 778331) (lf 778331)) (node (lf 3195149) (lf 93462246801444) (lf 3195149) (lf 3195149))) (node (node (lf 516111) (lf 8855355968876922372112) (lf 516111) (lf 516111)) (node (lf 11953940559313576148996) (lf 8855365002464456196160) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2040009) (lf 118753161674760) (lf 2040009) (lf 2040009)) (node (lf 3408193) (lf 7231925411090868355114) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244363) (lf 882803388063350834) (lf 77978150488493595035746308)) (node (lf 10805813393) (lf 100059182366744) (lf 10805813393) (lf 10805813393)) (node (lf 8486466157489772093634) (lf 9150566955237920948296) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7584194637) (lf 846774590507466760) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 1433745) (lf 900805692213264412) (lf 1433745) (lf 1433745)) (node (lf 130306960629963) (lf 105012756004876) (lf 130306960629963) (lf 130306960629963)) (node (lf 134706416615604) (lf 1062926485121433612) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 14161191059) (lf 1080962877555081268) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 927847081589604396) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 129755190755366) (lf 118211661586583) (lf 118211661586583)) (node (lf 974959) (lf 7231889370199221420052) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 6420169578360718196752) (lf 14698111115) (lf 14698111115)) (node (lf 4094074925) (lf 117659824472116) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 1062968272133914712) (lf 1925349) (lf 1925349)) (node (lf 3440925) (lf 120952453529636) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1409359877) (lf 3539287) (lf 891816085010481208) (lf 1409359877)) (node (lf 88255274414894044026257412) (lf 900818886352863256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 119310502125765) (lf 119861129461846) (lf 119310502125765) (lf 119310502125765)) (node (lf 7584210991) (lf 134148203675656) (lf 7584210991) (lf 7584210991))) (node (node (lf 112710479093899) (lf 10939924496) (lf 112710479093899) (lf 112710479093899)) (node (lf 92487031319406406334308386) (lf 9150404801462079504412) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532717255) (lf 105013292859412) (lf 131405532717255) (lf 131405532717255)) (node (lf 9150697582724241866934) (lf 801717703244398604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10182836931263069331460) (lf 927848738507571264) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 35737953558553) (lf 13825065004) (lf 35737953558553) (lf 35737953558553)) (node (lf 136354006221000) (lf 972882534818578482) (lf 136354006221000) (lf 136354006221000)) (node (lf 1056889) (lf 1098959680723943444) (lf 1056889) (lf 1056889))) (node (node (lf 86322065875085) (lf 981863889644126224) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 9150512902146787754038) (lf 516151) (lf 516151)) (node (lf 7315693605) (lf 945832893064773640) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 972886377069330468) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4764852231) (lf 3342701) (lf 1098987168514752568) (lf 4764852231)) (node (lf 102816082649227) (lf 12482723864) (lf 102816082649227) (lf 102816082649227)) (node (lf 129207314800843) (lf 129755190755423) (lf 129207314800843) (lf 129207314800843)) (node (lf 17248952557) (lf 972886377069330440) (lf 17248952557) (lf 17248952557))) (node (node (lf 3154239495) (lf 864780749122306076) (lf 3154239495) (lf 3154239495)) (node (lf 33538930286643) (lf 113260167282716) (lf 33538930286643) (lf 33538930286643)) (node (lf 7583899665) (lf 1062954525352886292) (lf 7583899665) (lf 7583899665)) (node (lf 16712114393) (lf 9002857861673805905932) (lf 16712114393) (lf 16712114393))) (node (node (lf 12282159251) (lf 1080976071694614604) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550665770) (lf 7600959373956556062766) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126020867820175514) (lf 882808887433527356) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3285391) (lf 8707836061681529323540) (lf 3285391) (lf 3285391))) (node (node (lf 8117414157133615939732) (lf 9150422809263519252496) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 565315) (lf 136351925076026) (lf 565315) (lf 565315)) (node (lf 1892551) (lf 990873288056143880) (lf 1892551) (lf 1892551)) (node (lf 3359031) (lf 129749620293670) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205143287027277830) (lf 3506553) (lf 9002983988851651575868) (lf 9740205143287027277830)) (node (lf 59926403915789) (lf 1080976068271767576) (lf 59926403915789) (lf 59926403915789)) (node (lf 59929625469003) (lf 111063492804616) (lf 59929625469003) (lf 59929625469003)) (node (lf 16846315699) (lf 666609714423037964) (lf 16846315699) (lf 16846315699))) (node (node (lf 1140957193) (lf 1335340) (lf 1140957193) (lf 1140957193)) (node (lf 33538661720085) (lf 12080021548) (lf 33538661720085) (lf 33538661720085)) (node (lf 981902380672499858) (lf 118760074313764) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7852630109) (lf 81367618846740) (lf 7852630109) (lf 7852630109))) (node (node (lf 84628054252200188107210772) (lf 1080983768276009050) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 35738222026797) (lf 7084387492795500675124) (lf 35738222026797) (lf 35738222026797)) (node (lf 14832836769) (lf 1098986069003329604) (lf 14832836769) (lf 14832836769)) (node (lf 3326221) (lf 909820588183601188) (lf 3326221) (lf 3326221))) (node (node (lf 1319063) (lf 9150512881256066826256) (lf 1319063) (lf 1319063)) (node (lf 918844288368394372) (lf 131954281152576) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7315742763) (lf 3758407688) (lf 7315742763) (lf 7315742763)) (node (lf 3522881) (lf 891806189405798442) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335429) (lf 3178833) (lf 8707709977384637136946) (lf 1335429)) (node (lf 1581217) (lf 112155286667288) (lf 1581217) (lf 1581217)) (node (lf 8486466157489704943750) (lf 8855365009061525962828) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315497005) (lf 945853783786012680) (lf 7315497005) (lf 7315497005))) (node (node (lf 42333143932939) (lf 89619861536784) (lf 42333143932939) (lf 42333143932939)) (node (lf 1581201) (lf 7600842270470639566876) (lf 1581201) (lf 1581201)) (node (lf 121509793800333) (lf 882782499154460684) (lf 121509793800333) (lf 121509793800333)) (node (lf 8121147447) (lf 846753699786440716) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 1080963977066709046) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 918844280247222316) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108004270019068054) (lf 860285396771553322) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2105595) (lf 6936777493816350752788) (lf 2105595) (lf 2105595))) (node (node (lf 15944730714125) (lf 7379400270195359711248) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115557187741) (lf 8043744285419708792884) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925351) (lf 1062970465587028060) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 891816085010481188) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483134469) (lf 3359067) (lf 990895278289027128) (lf 2483134469)) (node (lf 56628540137479) (lf 1080962874132037656) (lf 56628540137479) (lf 56628540137479)) (node (lf 118760746303684) (lf 136354072559706) (lf 118760746303684) (lf 118760746303684)) (node (lf 16040943823) (lf 945859281344233480) (lf 16040943823) (lf 16040943823))) (node (node (lf 112710479093893) (lf 1116982327450206224) (lf 112710479093893) (lf 112710479093893)) (node (lf 100617462112403) (lf 9150422815860589019164) (lf 100617462112403) (lf 100617462112403)) (node (lf 130855776895118) (lf 81368088772628) (lf 130855776895118) (lf 130855776895118)) (node (lf 70926621122617) (lf 8707664920497642422284) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85771907383428) (lf 1080969474624847936) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023605) (lf 16107044908) (lf 66524816023605) (lf 66524816023605)) (node (lf 50033349713947) (lf 105015977410616) (lf 50033349713947) (lf 50033349713947)) (node (lf 8658034753) (lf 7748479269057321205780) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730843) (lf 7379508356586416799760) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564855) (lf 9150666024534118629430) (lf 1564855) (lf 1564855)) (node (lf 1941733) (lf 1098955282677071880) (lf 1941733) (lf 1941733)) (node (lf 3244331) (lf 1098989367538040868) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3441009) (lf 1062964968028782648) (lf 13355835527)) (node (lf 1053944579064422562) (lf 12885426200) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8043708269824413548682) (lf 81370235961352) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7852679251) (lf 945866977925742600) (lf 7852679251) (lf 7852679251))) (node (node (lf 11745239183) (lf 13087506460) (lf 11745239183) (lf 11745239183)) (node (lf 33538661834789) (lf 119857237147676) (lf 33538661834789) (lf 33538661834789)) (node (lf 1513271052682723344) (lf 12818104356) (lf 1513271052682723344) (lf 1513271052682723344)) (node (lf 1007707) (lf 7969876222341210996748) (lf 1007707) (lf 1007707))) (node (node (lf 14429905047) (lf 1080977171206242382) (lf 14429905047) (lf 14429905047)) (node (lf 103916399648923) (lf 113261375242286) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241869853) (lf 891820491177246788) (lf 6241869853) (lf 6241869853)) (node (lf 3350935) (lf 93461307244580) (lf 3350935) (lf 3350935))) (node (node (lf 270363) (lf 8855301925681393827856) (lf 270363) (lf 270363)) (node (lf 1614019) (lf 109964048269376) (lf 1614019) (lf 1614019)) (node (lf 2040039) (lf 93461307228168) (lf 2040039) (lf 2040039)) (node (lf 3359035) (lf 1098981670956531750) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1812045835) (lf 3375485) (lf 8707755023276515573828) (lf 1812045835)) (node (lf 11068532865973856010252) (lf 1117005965339246616) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7315497029) (lf 118760074313736) (lf 7315497029) (lf 7315497029)) (node (lf 8121131123) (lf 7748299120674179547148) (lf 8121131123) (lf 8121131123))) (node (node (lf 10805715085) (lf 136350381572140) (lf 10805715085) (lf 10805715085)) (node (lf 93089501971846011145191444) (lf 918834384642424876) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1761367) (lf 129749620613156) (lf 1761367) (lf 1761367)) (node (lf 14020102023849557459036) (lf 909808493555646484) (lf 14020102023849557459036) (lf 14020102023849557459036))) (node (node (lf 3959660571) (lf 79167790186512) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504349) (lf 105565196386356) (lf 33539064504349) (lf 33539064504349)) (node (lf 140752254075040) (lf 1062958370959122502) (lf 140752254075040) (lf 140752254075040)) (node (lf 3490065) (lf 97860293378084) (lf 3490065) (lf 3490065))) (node (node (lf 1269903) (lf 136349106503696) (lf 1269903) (lf 1269903)) (node (lf 1630279) (lf 112163608428616) (lf 1630279) (lf 1630279)) (node (lf 16040960235) (lf 801734195516096520) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 1098971775351849002) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335431) (lf 3162451) (lf 8707755013380910923826) (lf 1335431)) (node (lf 352291) (lf 131948911886360) (lf 352291) (lf 352291)) (node (lf 40136939708425) (lf 136353133035596) (lf 40136939708425) (lf 40136939708425)) (node (lf 1080994218402152652) (lf 103358120001544) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 24740957888517) (lf 810737552788455440) (lf 24740957888517) (lf 24740957888517)) (node (lf 131954281660560) (lf 7084360458003596869660) (lf 131954281660560) (lf 131954281660560)) (node (lf 990904631520952460) (lf 945860934504169484) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130791) (lf 1062926485121449996) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944596496403) (lf 12483584058) (lf 15944596496403) (lf 15944596496403)) (node (lf 93696104730989123407855638) (lf 981894675969933356) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 909820589593149482) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056439) (lf 846758097833099284) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 9150287701274697891856) (lf 51131384569877) (lf 51131384569877)) (node (lf 105565801365684) (lf 7600923349557583544374) (lf 105565801365684) (lf 105565801365684)) (node (lf 1925315) (lf 76968229961736) (lf 1925315) (lf 1925315)) (node (lf 3522847) (lf 990895278289027108) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3293533) (lf 909834881834975288) (lf 4630814725)) (node (lf 1400875) (lf 918834384642424856) (lf 1400875) (lf 1400875)) (node (lf 99740291179273090748661770) (lf 12818571272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040714415) (lf 1098981670956531720) (lf 16040714415) (lf 16040714415))) (node (node (lf 918820095555379338) (lf 102265520603160) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 133602810945683) (lf 7527172387765978988572) (lf 133602810945683) (lf 133602810945683)) (node (lf 7583948877) (lf 882786897200971796) (lf 7583948877) (lf 7583948877)) (node (lf 13872496543863466033208) (lf 909804095509299212) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 98966516703364) (lf 927851485340483656) (lf 98966516703364) (lf 98966516703364)) (node (lf 11511308769138242404404) (lf 7084360467899201519662) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 121510733439179) (lf 118760074313784) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105585) (lf 9002857866071852417044) (lf 2105585) (lf 2105585))) (node (node (lf 103914654638221) (lf 7084369458605781860368) (lf 103914654638221) (lf 103914654638221)) (node (lf 11806208975238779568160) (lf 9150449853951027707962) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15906676933) (lf 801722100888010760) (lf 15906676933) (lf 15906676933)) (node (lf 3408175) (lf 846770192460890150) (lf 3408175) (lf 3408175)))) (node (node (node (lf 40133852209159) (lf 3178869) (lf 1098999263142838328) (lf 40133852209159)) (node (lf 33538124898341) (lf 927851479636181016) (lf 33538124898341) (lf 33538124898341)) (node (lf 1679437) (lf 105014769303560) (lf 1679437) (lf 1679437)) (node (lf 7718199347) (lf 1098993765584617480) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745222791) (lf 98960543219756) (lf 11745222791) (lf 11745222791)) (node (lf 64324987412517) (lf 810743593928343596) (lf 64324987412517) (lf 64324987412517)) (node (lf 12470404365078690807826) (lf 105015977410596) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315739) (lf 8707754992490189996044) (lf 16846315739) (lf 16846315739))) (node (node (lf 31337759301641) (lf 14631329882) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260109995) (lf 136351119769646) (lf 138001260109995) (lf 138001260109995)) (node (lf 14832853149) (lf 945863686705791044) (lf 14832853149) (lf 14832853149)) (node (lf 3260681) (lf 108856349081636) (lf 3260681) (lf 3260681))) (node (node (lf 221199) (lf 109960827043856) (lf 221199) (lf 221199)) (node (lf 1613893) (lf 112163071557696) (lf 1613893) (lf 1613893)) (node (lf 1876169) (lf 107756703219720) (lf 1876169) (lf 1876169)) (node (lf 3506491) (lf 1062968266563715110) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2885902347) (lf 3473789) (lf 8707854102468317904964) (lf 2885902347)) (node (lf 11142328850567594852366) (lf 16643981336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 7315496973) (lf 129755190755336) (lf 7315496973) (lf 7315496973)) (node (lf 7852564533) (lf 76968364376076) (lf 7852564533) (lf 7852564533))) (node (node (lf 3422724115) (lf 13087653934) (lf 3422724115) (lf 3422724115)) (node (lf 134702322573461) (lf 864793387331960876) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038939215151126) (lf 105015306240038) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 14020074998952721350716) (lf 1098959680723779604) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 85232590957988797898440714) (lf 864770297587499024) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4094124061) (lf 7600959377255090946100) (lf 4094124061) (lf 4094124061)) (node (lf 876645) (lf 1062960575552520266) (lf 876645) (lf 876645)) (node (lf 3293461) (lf 1062947375842476068) (lf 3293461) (lf 3293461))) (node (node (lf 1564815) (lf 819740897712504856) (lf 1564815) (lf 1564815)) (node (lf 98531217785703672605851654) (lf 7896134315027861192776) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943819) (lf 891806189405683720) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 8707709972986590625834) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p31437 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x458a400c3d7100143561eb90d49613088c5844bbf87ba2efa8a1c5f52285444e1ed9112a22b0f6c88a44f58ce213d2884c3db2211435e1e790d6a1db16bc87650d3844a434a880c3ad2201443e1ed910ea1fb0f4487e50c787ae431a8b6c5bb217542e61da90b885170ee414542558446095212cc22304b1095e1118256a11b0f6c84643f187ae0fc21f6c3d707d911761ed845c88af0f6c22b445587b61152191c3b706450c9e1db832689db0f742764369876a0da21b1c3b506c50d861da836084b7088c12d42c3844a0b0a163c225058d13be1ee84ee882b0f6420a4321876e0c82192c3b706490b2e11282ca858b089416242c9844a0b2212ec22304b9105e1ec841688270f64209440f87b2103a208c3d9082111661ed845888b70f6c22d44f387ba13ca1e6c3b30799427e31a909ea12b0f6c84a514d844645320eac22503a943861db90e0a2d7011485351698b721a22892c2b1224a04b28b3c1c702711e164368784a2cb081404c869103be068a3ccc79903d520b6421882c8fa321b43e851638506022c12c51618efe218a400c5bf1001457e06f80db00510f9e1e783e689e30f74278513d840e0dc40bb81a68f2b1fc43ca41a5834e09c40d2486b90da21aa55bc3cf007a04ac89e83e689e319c4278437b86f62af455b836f1525457635484090a3113c608c84f096130f6c30385a686f70dec58a83711611456e02090c0a1ab010c86a4365876a0d921fac48907e92efe08784f285630884158437b86f60e1c5df515987ba043c278515787ba13c23b0c8410ec145561ec84330b9e104a8a9c0c9050145462e3865b0632162c11e875710910d9e1da8366a29f06140e8514d8c0e024c12d514b8e5e19f437d51498c7a18e42d34b7b843e01e41254b6d8e7e15ea3dac2690f6928ee51d816b02ca39ba51dcec102c639e251cca3b14722dec5b2833b16d92dee197833316f528e651d8a3914520cc451651478e621bea8a2c0392281450e10f8081049545062d683e88f6b12142d685ef079e087c03c803904961ed41f447fb90821fea3bfc8410efd44fe329864d0e5544f63fe87818fc61e0289dc2130e2e44e62b18578a26f165c2cc86e8a26b036425b513387661d0410b83cca2631d042bc512f8c5e0ec4064827ea25b21e443d8854a2570f3c23b85ad07c9437e2d5803121bd44a603c90f0a24f42b43d051258f861de288fc741223d448e0b581651e41448604082488f8721cc3e1511f842e15ea88ec0d901f1446e88d85b30b5e420288dcfab0b563eb227ac11909e90c7e1d7831ea2331d6c3fa511780660f9288ac08908ad444e0c3818308ad44463f287bd910e1ef23c6c1f303fe03e2061c87b0f1902fe05f80130185443e0448458a21b180c22c84550046442e36f85a6a13b038c84e51098112116a883c5b7220b17ec30f5103808242cc01451018dba05f41a84633876a1b94319872a83ab19c408c82c683a7074c0f681d4a1ff0b8407f812ca1fb172402a8400a1f708ac87cc06b21b71e8c3adc8750eb51d4e3a990daa1bf086c86ec2f104da08ba3a9c5bb208616dc82c84770f521d4c3fd85bb20860f3c7c6803f0b52437286dc5bb20863e3401f821b0b72416c2db90590b5216542c7822b045a098c86d90dea1ef01040e18134a1eb072406050f3909a1e92878c02d08fe03bc05150ef8e8a1fca876c21b006e09bc11750eb8bda1862874c21b05e2097c11750e78fee2136433884ca1bf09b416f90e71fe51ed686f87b4a1cf096c81a83552021437686e83e4a1cb1fec3a990e38f5208aa870c6ad02ae0c9286fc8730fe543762148e28a1b7098c1378ff3010e3b021f9c02500260fca86cc1c5026d435e2d8803d07d1435624b83f48c9f193c325872aa1a719bc37382c8a1a3040409650cf8b660bd411750cd825a432e3d3877d90a21df2405c80b10e61d92864c6c50d961caa863c04307e143160a48695218705c4360813f8f0e210c4374139827e005409c50c1810e02e285fc6c90da21caa85ec3db0c0e024c22c50bb87ae10d41f950b98dca0d8a85bc5a70c82198c39550b5826a008485980f7017142ce08581090401427631f84b687df0f5c1f747b3844a0bfc84e47578eae1eca858c7b1100f210440350af90e6202a3ffc3d707e91d163a287fea14f0f5c8534f6f8bde17b47b750ad90e61ed2412c74910191d3e3a78824900312541fa47c98e9e1f223a4c749100142ae4078867104542a61eb83f28f5f21d43d750a78b820fd2852c10d02791eb643987ac8f8f1f1c3dbc8670f6d1dd642d87748c4b05440aa80288c4318942c78620a147054c0a78028a143061c2a6509f888a12da0f3c1e703be1b641a986fd174b1f5c4438876878b0eac1e24691813203ca345c6910b221a2a51dd09f174a0ce41968a3a974b427c5d2832b14b5427e19b8329066a29221bac375177942760868667058d426e0f781f503a142560c1818708b5424e0f881f703a108ae10d822aa01b424c84a900ca1333ac474382df1d9d425684a8fa305a24062849d09305ce0b3c1718f80a12f1c7438b818506c9425616a82eb1ef140368069093a1260b6c1788f76a1273e4c16b9014a01b3e0c80682df20754236021908ca123010409e43e3879e0f8a847d08f212200b40188e68a123423c6dc80371b39423e01780350076367a846c48d07e9) (ReplayFast.packedGroup 6 0x49b6687826f191d49ae32c8680a4d30ed41db82c50caa199c3408d12a4cf19945df52418a464902932c385077d498e1d686d90f3d4986275851a8cd719bc335525f8db21bf292ec03b044d496e39f9180a4b31c6428c5257842a2db292ac1f50aa1464e2279192a4a7023404184a0a4a302d410781d0a49f00c42d982eb249b01b4925d0db045949260c886e70a99491e39d86d282eb034c06a8028812f025c0ba81a8a48b05dc36c8350a263085c8985243842a15ea8e1c3930482470a920c1490d2a13fa91fc7d10fb548f63ec8848a4771eac3ce52398cea0c2291bc5b507cd46661bf9198a46b18b43245233a14600a415b8324a46321643c85103810e088c881522f82ae146a08bc6950d79044e08b81130401287e3078a1ea45b082c1c28733066a0f0a915c7330dae15548dc5229876a061410052278abe15e2912c18506cd488e91192251822131c6015225898a133c616522393f627bc26189e0a3c7096431b91e2a44318fc07184b8a43f0dbc1209196a43b4274071863f229a0a2a90dc353078a48663ec87e6a42f021c2fe8258a223444413f521585be3fda909c20d225e1ce43de92118fca0f1a907c6dd089948362de8688a417012411e52098c0a096a903c1250406069a902c6d70df9480e8fa81a6a1a70b2486986710a9948061519100a3ff043416151fd90c21efa0f3c24103cd47ce1ee83db0a951136120912f23e60d4a0c7c44d031e153a8fdc44523f31c5c38d854f03ee12da8fbc795035147d63c987dea3e71f643df519982ee1b648cc81a88f131e143c451f1808202e28f7c3ad0fae1d541a8814105420c928f6c0a323d71dbc3fe51e9841e44728dfc213237d479e31a8403097146a68d483c6a3cb1e143f483c6a3c7181c25b51e18ba610528efc0c3035147760c3855f03a1467612c82550c0e46728edc29b0c4147663a0821723af126c2bc51d58426158c8df51d3878a47460d491cf8f261fb23a6d1ab07cd050e0a2814305621f243a651c182ee47020c1c181030600a28e0c37f238147363b7884ea3971a94395466b8cd61caa8e4c63104fd471e3728366a38b0e2c8c751c382ee470636c8352a37f1cfc2bc51bd8bfa095a8ddc73323730f1437e91b790c21f9a8dac24106a546ce8bb87eb236321643245183830e460a8d7c04307dd46b611691ab8f561ff28d4d14102e1469e8518326a34b1b9c2a851a38d36053428051a1808202ea8cfc1d506d146760c8854ea337030c3cc51998dfa1e563ca8882a32f05f436e83529d533aa41379008a32b05f429e5193880a169a8c8c14902e1463e39983c4a31b006c20a5139842644e28c5c5cf096546260c3854ea30f07dc07c518582f2155c36b853ca30711142a75181842a15e2890c8530f7a1f5c890827e83cf1b6437e81e710ee1ef413f517f888a45f60c886e70a9d45ee20184b90e4a14628bcc20722ef1ce41e25175878a09dc3dd87eaa2e705e40d451718036096a8a9c0d9213d454604480c0a28b1fbc42e51418f0e1fb2894c1c90af144860ef8352a22f1d3c3fc510d90c2212287fc0b5039943ee2a985788f371d443cd50e983d6211a867c635097143162018518a16b046433882c891231ee4139488f8df616ac37e488d808242d2445c21d22a1222601890fa910f148c8624691840a1a4243dc48522890fd61ed83f490f30ec48a94875879e4502439c3cf222d21b62fa912090cf09a4894485b8076433a421c5b321d121061ed910c907700f487f42ad84420ab2113c21b044d0f1e1d583c684ff0ec413f4247843e091a125c21f0495093610f824c8493087c124444387a6110a1fdc3d107f510061e88400847b087411e423b843a08ea11cc21d04710a061d88280887f0f4c21f431d875e0c721a7c3ad069d08b610d822c8453086c114422f843608ba159c22105650abe11082ae87870eac1e143c187560f021dfc3ab077d0f961e783e48fe300f41f143e1879e0f821f4c3cf07d113861ea84e087fb0f441fe43ff87a20ffa26ec3d509b913961ea84e489bf0f5426f453d8ace14f23cbc7f10f2d1fbe3f887ee8fc31fc43f041eb908607aa3c9c8430f25204e4218812902b210c40a47e3908620ea3bbc8430eed1e1e4218786801f1f8c00747ab8fc61eaa3b7c7e30edd1d8e3f187628f971f8c3e5475190821d4241fc841107d1db6420876c90b3216c42c47c190b61f023ddc85b0f751f3643687cc905721b4415486190f621e241cc87b10711f6643d87d88f7321ec3dc479f910e1e7a3aac8870ea920de44388369053221c41447d7910e1f5a3e7c8870f9d21464288860907b214441e483590a220d23eac8510fa905fe433817e9037219c40d480f90ce203a3b4c8670ed120ce43a8832903321d440c47d390ea1f4a2c5c8730b151d0e4398742903f21cc40f4715911a1c52442c8910e2921264448714908f223c38a484591161c523cfc8850e29162e422858a8f3b21242c5479b908e162a0f5c79d03d51e5e3cf81ea8f131e6c0f547558f2e07aa0bfc78902fd003e3aa800e8ea31d44007474d8e9a003a3a5c74b001d1d1e3a3800e8e871d0c00750dd843616ac86e516f808a1ffa1a8c3ad06a10d4e1d683528a77159c29d44ff8ad213fa27ec56909f914062b48500895b15ac256443d87a610f2220c3d3088110ee1e9843a89c70f5427151638446)) (q (ReplayFast.packedGroup 6 0x4bf2443c22d0cae04041ea80cd043a0ea43d087a90f4e207c3bf885109c2138c868812b0d02148c34a81490dae155c0bc82030e5e1b04443886f00921f8c0f5874300fa14f2981c0e705424bfc01d80cd1a7208b43d4876118d24c06024816300cd4bfe16682f524d94bf697c8d69007603341dc83b325020a7c68d8c690c86098c2f78049045a34e495c87a902c64afc3b084cb00cd4be61dc83b30ca20a7a93bd28f076a0edc3d992cd23fe19542ce82cd05f649dc64a8d5f1a72353412e83d51a36097c11487a10f521d84634803125f235346b683b907660a7c32886f11ad14be606680490f5a0ed41db80e700ce4be497e832f06e62bc297ec0cd043a0ed41db83b315e62bfc97dc233048a162a97cc0cd07720ecc11c832f15c549de1db83b523fe0b3401f92f924ee2192962c591258909761da83b904b9436602090d8a5f30edc1da91ff059a4b3432a87b325f200fc11687a90ff60f9c340842919054be6358803f076e0ed48ff82cd259a16442cc822d0f521fec1f384190bd2194401f83e908ee10a463f52f7809201b238ac4930e294bd61da83b90bfa0972979c26f045543ce29984409a2743cc30c484f8c32344c42752f1992a098468d52ef806208aa976c76d21e14bae3b290af087d2096412843ea5d3004485450dba1b64972973c66522ad4b96080812aa5c70bac17a8cb8a5c305ac92752df845a46ac1f252dd8386030296dcb9b06662f7296cc6cf0bd1362608083b5076e4a3c16586671b114b5e07f810119b64a3c6754d0f80f201ec68d8d0f1ab54b56175822ca5a700cc1f3911900d54b46199833b15e54b3e2de86870b3a186a966c3b5076e4b2e08682caa59317ec88752c78d0e4b162ce8622a58716f434352c1809601b295fc03b02c64932344c59d0d114af63a6822ca56f012c0b1806ca4f71fec1f3526d876a0edc6b6927b1a510976043825ca42301e40514d138f5608aa687c3b507723436303809304b9341e41688469a0b17d421f4d0394e233f667e8bac99ff1d0c3d0822c8f9f1f3c9084cfd865e0ccc5f144018802161c2704cd78e9e2012658d0db00d9323e86d822a98bb15ac06881ea92f725ec198897e8ea31d443d447158bf64422066ccff19624adc68280cd008a1ffc95b85bb1a09033666b871508be4adc6828d031a1e12642458c8f1a0e31746478cfd19ae0334166822698bb33f403d87a90eda028c0778c5c99fb335c936826119f9340e6898d0d19fe32c406686ef0dea340a95bcd131a1a11d466b803f0b6a0334166927fa35a0fa293bc7ab0459344e66b80cd059a49fc95e8d050b6a00fc11787a90ff649dc95b4d039a060c046895277a57a341493b8cff196211e42308c8f1a0e01040e29150a57b49dc67f92b119614ae630c884f0f5608a293bd27f19fe32c466b80cd059a117c95c8d05008a200424484971a1e341c64785af24ee00dc876807b25771e843d487a5215e1db4426843f0146131c30c52b988be49fc66b80cd059a16d401f822f0f521fec95bc3e50852317295ad1cf034d4ace0b5806ca56316ec8b752af80f64ab63d4876d014d4aae29f9108a54702042fa84409a1301ec8784d0180f6029a67fcc5d19ae00ec67f80cd059a34246868d0124fe335c01d80cd059a08bc2da92a31a0949fe66b83b5076649fc9368d0319fa098464792a983920e8a684ccff19ae00ec06682cd18ba342468292a31a031ea43bf812b02c63402951ccd70076033416692a324ba335c2d78d0f24da33f41308c8f254f1264952c6510c414a8e66b80cd059a08b2684ccd70076033416685b51a121ea41164d0999ae33fc01d80cd059a1dfc684812ca543072494fc3b507660e8a94ec5c121a94a6e1bf8afea4db335c94091bd24d934260ca83b50766067c6845299886a0fb294bc6cf252b19943434d098746340a67fc10101fe34249478cfea52710d4948c5bb07d94a3e1da83b7251b046433882caa51716ec21a90c6a51316ec943c0430ffd45b6022916ca4ef17bc93b8cfca4eb089c93a80a2a50b12641f847c78006001412587c7056549fe66b826d04be49fa941cbf306662e8a940c3b50772342a57ecb15065e2bf293fcd0f19fa46f61da83b92379458609591610d0149f60e1839ca4f7199c16240cd819a335a93cc079014d49de1da83b90bd617b412e80931a0d49a61a385ef16f503369348cff019a0b4468052758ed21e92939c1cb033649c654f83731539432e1da83b3073d342e0438254988f16fc24a83ec96df00ec0958b67a19608b259fc3b907660a7a516c50322b128ae28184331447173c20a40cd9a02288c0664a29821e04ea511c3b7076628e43678d0b0bce288c2168c5c94470edc1d9890396ce28bc1978b728e2b00c462e40cd876e0ecc6808a390e3a1c9c36980cd005600fc8b68d04819b340468983b7076628e451185e70bc616cc11687a11a0249a467f821b188e0ed41db83b318ba03345b18b6506e60e7c68140cd876a0ea41dc83b306260cbc59f890316de2dcc5bc82a90db2017c31787310e2a1d0c3e080cd0501288e1db83b31472178c9348cff188e0ed41d483b9145a28a45158a23146e0c4c31787390db20dcc93187150fca1f041e281d9050149a61da83b707660b148ff86671962344c17a803b0b6608b43d3885124d21ac451c8d00a4df08bc34088510f4d) (ReplayFast.packedGroup 6 0x1e3e2da803f019a08b432c80ff0f421ea43d387c30efe1fec42882b1056620ec09583e707d21a0418783190692080c29285590e5e06a4360886b0f1d090e65c8ccb1982090c1318ccf092619448834243973203341da83b9160a2b94154824319fd332e2da803f076a0ecc69683e908d24aa46654d2d8b6a00fc8d64cb985be0b7466942ab855634b465a80cd17320c3c65c4d2d8b6a00fc06683b5076634b416e80ff17320c3c1d18195039204b46a0877d08d21fe41f44cff8b6a00fc1e7821d046233fa5ccc3b5076e0ee45cc8b4504822be2696c5b5007e0ed41d9839f07460b340e48d31198b11a493f42ab855634b466082dd01fe16d401f83b507663312155c2ab25c6333c69985b5007e0b7411680ff0f521dfc0958d4502c631fa662c3a3032a2d9e5b3812c855716d401f8263055632d469387a10f52207c3fd83e908be120466581c90aca14c429f8cc515d3041c5744d278b6a00fc11542ab84c616d401f83cf1a4e49dc98382dd045e0aac3d053078b6a00fc6988481260743941f45277876a0ecc0e483a09a4f098c2da803f059a08bc93b87a895d3197c27149c390be09744e18ae91a9933e62dc868e997731744234b698b7a1a3a155c0cd043a0ed41db83b916d22dc45a082ab25f52ba665d803f0b6a349c16e822d0f521fec632842907cd270e42f825d03e607e467c8c9103960b5c18180cd13860c3c6494a89876a0ecc5748aeb06e22a2267cc85f04ba33e297ec30f06814bd60b2806c99f30c0c67c52e38b7a124c969c5fb0c4533e61da92d3196a0b5c5b8834719f14b4e1da83b305de2dc45bb836f15dd4aae367868aa24b2ba41b98aea99f34a046594ceb868e2ba2438c7ef10e1217e12e8ce110be337266fc4912555327e39b83c699070c041d04bbd876a0ecc0e183a2974301045b2c10f026d2ade2c78a9b8b3a1a1a4e1c3b5076e0ecc5b18b6506e22a6a443c5b90d0d217e66d80cd061e322c42f85810b5a16c467a8cf9110e0b4c55b8cae910f4bd466c83b50766221c1a38cdf073e0e8c1808195195e03fc01e9124910f0ed41db8b9890bf336c066830f19160ed41db83b3110e32bc55b89c316d22e845cc833b10be0c041b98cde90bf336c55b83b7019a0c3c5b4804119f20c1432c86810386217c09b87c301f60ac255bc3b507660b34167927d19bd270e066830f076e290a443ccdb019a0c3c07f803d05a62ef4443812b156e1df43fc83e9076e132c4e1488782c63162431c7570ff9160e2c382b084bb0ed41db88870b0633846458c83059a097467c82ff0cce0bf465782cb1b120054010886301722ef606680e725a63162431c8630b7a32bc01e81f303f206540e7812d09361df43fc83e90c4617ec2308ce690c732bc66f8cf508ee00f41da83b307d21ff43c0812d07161c561bf8bbc84bb221c67085831916320c12e92cd195e00f41da83b70596008407d8015251e33ac32b82cd10c61a0438a845f21ae1ff43c0812b2616337238ac887251e33ac32b8c8b19060b34670825d259a32bc1da83b70596005407d8021007a4bf464f8cf50e2a14c427188270f024b8a64fc887193e322a97ecce725fa1fe423090d6a5fb00f43be92e3825a06540604863807a218c3bf87fb025a435c0ca8c7388be030212ed28f19d6195c2ce859104ba336464f8cf518e64bf497152ff8e861de297ec45f0936124c6788ce7010217d429984e321561102639cc9f19ea4b5c65782fb18e6337a971c6510c3d49de3fd847707d1327e1da83b30de21bbc66f92a919e1320e1da83b707660b14333839f19f2337c3788cf518e74b1424d86f319e1160e44385830b6233822c1c887251e0ed41db8ce119f2199c16582c505fe03ec6758caf007a16b42d485810b06033410e83b5076e199c16282cd191633d466e92f519b231cc3bc881f09c614c438a8ce701021d0c0248c5898e704ac0b3930319dd221e15088870b6a16cc2d78c9524da35b46b482cd05fa0bfc97a8d391a9a32f468d803b1b12097c92e87a90efe04ac0b18c68910f4a3c93b92fd007e320c6398c9f190e04044438c9325fe08b43d4877f0256058c6284887a5fa49dc6418c73190e4a3c64f8101188200fc17a8657045a221c3d487a70efe21449864c7398e64b8a982c015004202f2980c5ef0c3134f6333868698e700fc947930505ea08b43d4877f0ff6435c980819521a204bc69e816318e54c1601f8d8925fe08b43d4877f0ff604b41f481952603117c05f52ff876a0edc16682e9058a199c6a452e399724b8c65d92ff19a61bc497c8ccea5ff32ec17183b5076e199c1658cbb25f2333c1368021002a0ee41d99281053e02f4659864308be17bc95c52e3876a0edc971866705fa0b12971c03f19a64b8c11687a90ff60fa422f92f9199e02fc24081c91995320e97e927725fe033498280e725fa00fc174822d0f521e9c3bf876110a24c04983930f019a00fc07382e9045a1ea43b093010ff61dfc64183e89b1303ec6c44c8388be0ba401f928f076a0edc6398c830202199c09682cb032a0054988c02101814c3e9478c730202195c986c12b0d024c2e1db83b326130ccc19d8ba0a60f033401f80e705d208b43d4876126023142982d2fd01ce03349698c62a6071b3c343488785ea221a97fc0e7019a3154969c04908524b4a97ed2770542325465e92ff2606))) (q (q (ReplayFast.packedGroup 6 0x6b61aa8306835706ac0eb81aca81329745e9833b17f5501e1aa83a2a80b07241d3540394b20ce45f954019f0a10a46ed53ff85fa35027d9c51f14f13df67d98ef505c23df29f2c08527c94efe9df8fab08f23a3a9fec61118393ea67d4842d084e377a7d4cde708523ea29fdc19106d14fe602493c8a7ef4c446f653f584164c7698e83c2a7e719f408b417f82fe1d2a9f8d1570a994fbe0c8818707494fb602c850b08290d5e1ab82c8a7d71d6403553e98e5e19f435e533380224cca9eecf8527ba376a9f3c35526ed4f960da80b8a79701049e553e38f62201c87e53e19bda107c7d953df96460cec58553dd883e3e1a9edcb3906762c429ecc331141d4f5e0178ddea7ab0d6c12d53d3821a0b1a9e8c1c9017d4f3e57793cd8cfa2ce29e5c1c3026a02a601080b8814b1a5c36040038152000c05253c9806601ac9e3d11910e54f160c28364a787124488753c1870a0de457f53bf88ee11fc744413d838a04f29decb0306e62c3297fd2ff02594eee10781caa773196407f82b2a76f04b400680a6a76b03fc9b9538780624e1a95cc5af25711f1e32f87c6a577119495d440b8d4a102a99cc03d26714c8628f932099830b7c66050cd806e43328e9c02d23a54afe17492bea253084c89452f3806e4bca9b7c03b26dd4ece2de861ca62b086c98a5297806a4a5a62ec3b118b949a61339268a75f16d49d753a384d24e8a9d8c153064d45e61c391788f9300fc3e452618d4a4982922c37f2489489e1099226a38b081c8e251dd842647728c1c561230521ee1e7887a90b7086c42d50cf81b2433a9d7c03f07c94eb69d68373071623329d6c91906fe233a9d5c22504464ea61cf93a7874e4e960c28368a66f16d499b53a380f24e862f78248a73f16c421583e68b4714fc22d440b8b4a168c3128029081614629cec44901ba12d29cdc5cb0b9a1caa97ec2d125f94e6634b831ea72f157c8df5395842615d29c9c2e905da37b283ac0590821393e7278429084641d2727ce4f0836391a9c8c1f503de07329c7c5d108254e3602b8200895b034431884aca717083c06a8200a71303fc5b34f1b9e360b7c16e8f489e373c6c17a9020a70f323c03353858cd60b229c1c0d904014e06105816ea6ff081c106820b12e94df631b85a6a3f7157422291fb26f715e40f681f10a9e1c8425b5379842e1d042bb5337807e4cda9bbc08704b54dd610883cca6e719641584b6780762d9a9b8c1c322b521a62de9348905320a4434536f85d208b29b6c35507494c3e299930f21e5449e00a90a890db086c42d912710d94ade01792b6a6d7070c8f8532380764c8a9b4c41921514d9e0e181388ef71d6c3bd53658f5a1d629b1c10d008204ea95ec03f25794d860438258a49b00c4024924ca50b16fc0219284a6bf010c854535d866a4d6e0b7914107854d6614d861ca6af00840098136a6ab012444453538ffa1dbc908535189564d0a9a7c7c3055d4d362fe825a89b712ac21e43f989b60fe43a1534b821a0b229a4c5fd0c394d1e01b822aa68b199c08682ff0591270e2da89c2a3d749e48f58874a68701542e483fea6831d2c4078d32809f013c3a1533f88d617b4411874f101e1fe4220800310e94cf624a933b8b7e45ba99cc46d07d14cde1f491ab13854cd6049860708b94cce00d80b8a6630d541cf532f80361172981c03f26054cb6086813aa39303448e448338a4e20cc3fa511181a218c4888479b8202195c3cd532b8ed21d72994c6dd247a4802993c73907814c9608784ee89eb0f7427a532385ea08b2990c6950e6e4c7e19d83c7263b1fa443586c0a6371b9c0c88366a3731ccc36b91b8a30f07b48c353198e76460298bc055047543ce03d847121e54c56137885aa62709847045311a6220b7c1708db8a62336fc17a8dd8a61f162427152bb80f617b495d530d8b9e104a866c26b2199438e3b690e2a6170d548a6530785e209ac11752e386aa096a954c52d16d94a5e179819b21a149fe32885fd0c3d49ee35485a6a19b0bbc0cd90cd045d49de2fd8458a45f181c22d51d388fe03bc05451ad80f611cc0514d49800e43c26a2c467087d35061aa82c89a6701ec2f68d3296f717bc1348b7a9a6711cc21f4d318cae040410d826f05ea216c3d087a7103e2144696c4e10d0213dc358852e99731ab491749c3807e08ba3e4c037006236a23e3c10705ae0acc65c822e8b031f1c2c082290f4242b43e189c28f8f0abc3e387c90f4e089a09ec041262204f268bccb9045933fe18083b50766071c1d04ccb8cca32d629f8bbe93870abc1568589001a092a41dc5b5007e08b2121c85f04ba0ed41d989c3048634a464a8cbd00760b7407f883b1ac632d46608d6d19961e8411685af1ad21b3c32892f9074602d49674ccb819a1eb43e182b10b0e08f40248c68998316cc32c822d056232e63e187a0996b0974659cd29019a32461878d38907709746948cbd019a0edc69c830f1965090e4e1885f04ba033401f85b50486324464382dd01fe20ec6494cb382ce290a630d1c517331d543f2483b861e08b43d087ad0f860ac42c3823d009231423c7c5b9252d0aae10391d284874a041218cb32502345c68c80ff05ba16d401f822d0f521dfc095816318bd090e2da803f0556090c65a8d3505ea08b43d4927b08523182121c2ab048632e41b5878f055603345cc830f1a91) (ReplayFast.packedGroup 6 0x3b4aa82d50508ee11fc75e5505a08e11e4762550384de3d9aa7dc465207d4d4e9a983e4a4eb00dc93a54cf9d02533a8a8c49122a153e6a7c826f04d23daaa7ccea504c63a22740ce8129f13b86770846708f241e2770cedb08c23b82740c27104ce09b474054f98c823a1c1318ea28c8309bca7c45cb8b96190255fc17122820efa505ca0b157d4b7e2da803f25bd21b6130886c8183022424980c0a9ef53eca7b54ffa9fe53f255fcac1158a12fc55f5501842a4472a78d4f129813fc62f685ef1fe153fe7b382691d0953f67c88ec504c23fd2a7cc26904e23da2a72d4f929c953ee7548f7104d23a32a7cc26904de375aa7bd0091dc609847dc54f58092525aa79c137060d53c68a294b4a9df035c07c532184164c82682c0811a093bde77b8ee8a9db097c6d054eb84ca375a3a6c9c30b6a00fc3a64f5f8092012c7af54bb938646ac9d7533f861652ec1824ef7a6a23bda574d33f15d153a623b9486a70f01249c354d586e25352a73c63722125262a72cda104c6367a520c33114814c4e6da93131bd5538e02490f89d53098c75454e1809216bc87c54df9df2058c7c650f9806243e41164f439e86058c82154dd9f56400c12f90669fbb097c8364e9b8096012474d4671809601247ee41198ce2046293ac07904c249d2a6dc03b1b8953662d7822ca9af16b488d54939bf2098c6ed4fb39fda098c7c24afd84c64ae2568cfb329252b3657e8a1294172b342648a0a959b2b3425e8ad0a9ab05dc1554b9f86662e7a9eccafd27b22882505c4c3159127fe4ff8a0aa9a7487c12087dd0f824722a68c20b06765302a67cecd1ffe09847d046bf8e6e1afc1e354cd8b5e4d524ffc33b13fd532e00b80230181532612091c8a98f085407c549394c2524c60553dfa7be2852a62c20b040e280aa61c5b527f1530639c83c6a97f16d4a074a3f86620cec51f54bd80c605c2a5dc10d026d52e624d80f8a96f059478f54b58e7219228d9c739236552ce05680b32145438e13090e2a96307bc0fd80f8955f0f641eb84368a771b5c0bc85570a75282e557832f141552be1058207141548b633e922d0d7f21c435f53e990e24fa2a55c05504790e0e2918382932b52ac4ca837f138d51eea3d91c0a95b157c8c4479587221e52a55c3730716264aa54c67d0e5e083419b9265022f21c408b54a78416080c4ca54a5826e0c0aa4ec4130a355056a4e8a508233046427949c59c5e107c82449bfa82a15ea4c6c69706624c724bdc98d12f60cec19989be931b27644c6832f1389528e109857aa9430e2c98e4c8f991e01b27d7cde708463eba05dc017004602eaa4fc40700b5527619c8b72a8430ae433949ff94020cc44ff411182225082a4dc73707850c760a3831ca933036425a531d8e6e4c72941ca47066229625dbcbb725054fd639b93f4a92f00c487c8226a4674ec49195495833a000aa49c52318093ece7d985210a4a30ca7d9cfb314fd52462dc945ca91f16eca2e5403a8062de2a46c5d1081d522e00f801b0022428c02d4ba98292051c5d4438382920e0a517c33b066e28baa44c5b728b9521e2d693c8a90b010c05c548380ae104aa40c60104b151fe0478200a8fb2f945ef84bd17ad51ee5d2925ea8f3006c20947958dae155c0bc8794a33f49248ce919ea8ef180412b482d905a1fb2556c12515594f161cc82bd278951d600f8412a8e716642ce86408f2b069c3ca914aa8e30cd45ca546f83de145aa36c17718b90d463ef8350a8d714b4921546983ea0da2a33c4d9248151962018512a88b05e4a229204a8c717dc30e5461830a0e6415a8364a8bf08941915203a48a0dfc0bb9202a8bb172c2f4537d8c764df2a2dc2bd06c951662b19180951b0e4454654578d06491aa2ac13f27014d6e59c8a190a4a2c6a1c1c20b024a0e0c9ad5453a3a20f0aa28c041026d513e15c8322a89b145c28981550825512e585832f15e94fde1ee83d90a252bf69688afc91f308941ee86710b4d23de47b88f90b4d1c1615c8324814b0cc4052451f9666147c59c46c3a7ee286235fc6c30e0a1afaa24c08b04b1511e33e8a32a88b1e540d35441a8822d7aa21cc1f097a30aa886c5672219510633e8b40a21b4434902543f8fb21e621a7c6d9069d50ce43588610cfa50ca506d43f06760cdc506543f94260ce4575543d82022d9aa1dc7d7238550e61aa8256a653159c9944b6d8a522db2a1bc2b521c150d656c812517254fde548812515dd4ca61d79328a6234c449fb54338df21c2435e5431872a0b2c18353e3a7c64c5aa17c579285b07b42a6542b987214946044bb786760cbc5db541d828e0ccca0e80a4964b130c2648b24a73307d41924f7d828e4e623a3c06b0eb61d1a0c5c54f0a92062c8ab45018d2a14020b7c14702dd3c6e78d8f7ca8530efc8db9204a497492c0335427807e0fa2a12c30705760e8aa11c69706661b023c4c78902dd508608a8200a8330364a0c541f8d2e051c861541d827e05c2a0dc335065e2b9aa0cc08501124e0c9f684b4a0bf1bd4378905ea82f3a6498b8ed0971b05c409f86bc82af055c19349bd937a13145c6540f807e503a98bc5c9262d50560f78518a82707bc2bd4357822a0d5aa08c20707160efa41cc8390fcd503e87293aea1c700dc8719210800700dc8718002a81b05e48fb9204a8173f6c20f8fdca6234c446e982dd1c39)) (q (ReplayFast.packedGroup 6 0x5362272c6570ace15a427280fb0202436465f480d89a2203443acd59084631aa406c4d1101a35842db8d6b19c6163c2d48c6b006221d464b8c850f42437c115822d1a9e098c16f8d1d27ce34aa642c6570ace15a440f84dc90eb00c432b85670ad203bc13792f30f421ea440f876d09ca0034051480d89a210644068d65085a31aa406c5910b1a21d2268c5b7083210a4213841b09a2203463c85910b1a316c636803f0e9231d443ac503082a208e00e91568e93159c2b486570e9221d2406c5b719011d2688b84dc89a311dc64043e390460f8c3a48cd50ace15a42688d6f007a11e423a847708c232b46cc8d9b1b0617ec66f8d8b0202137c3a787f907ce16d467d44d187c6117c3a48cd50b7632149448cad08fe11f42688d9b1b32362c336880d1b2931ce077954a901b15a40b28527101a207c41844d187c6117c23f846708fa366c6c18d990bf6168c00987fe87c732146a583e31ade208c3a48cd50ad6159c0178d7909a2134c32180ef195a33ec1748c73102234543ad87a326de53642bf8d9b08764d3c6c14d1582c600bc03680491a2935e640e8763102e42bc6a5874919aa058c01783e31ade208c2b58567256e01bc0368d7901de001c2188cad087a46bc2468d8298e71eac3b1802f05d2536495b8d9b1af210c494248358106022425b48338ad6159c2f6843a8fe301ac3b1881c87c7352c3a48cd510461fc41f18d948fe315a43f8816710650f8e1f188230ad615a42198d79190a012c1fe87450fe64ebc67d43e3906a0f8c6ca483590461d2466a85690fe21fe441a852702ce352a1f1c74919aa208c6398d8b007a0f8c3f987450ad24da46bc850318094da62b490fd1a2935562958b4e98e700f41f191171019208e4118d6f08523212411c4190e9233546428423085a35e46ca85bb0b9e42a400884150a06362c411880c901709bc40548238e9233542dd90a919f6010c656882710461eac40792f31a964a446cd936f092a122c2bf8d9921e6360a406c5670ad2040426f47499aaa35bc02285bb26d235546b78c73285a360caaa88170ad6134c3a48d9b1aaa35bc9538c8501de32b23a4cd551ade16eca168d8318e601142b585670ad217b421d880d0e925544aa790a8aaa335546b785bb2aa1557624c80beaaab15ac2b390af087610f42f6807b1b364a9c6565551808a4da2a16cd551ade0114a16933d0912366c1f7955519f61e8c97995511959556e2dd87fea85b556c6aa8d6f008a45b42b993950aea1c5c5b2942caab735546b780450ace15a4aad8573272a15d438c8b6503de145c617555b9aaa45b46b755598e7e15caaaac4191aaa35bc2b585690e92553e2188c851af2012c1fe533b808a16fc24587fe98e74cec6398d82a67735546b7846508c64cea639d54f18e632b2aa7cd551ade11fc23e933b9b364cf46cc4c7388be35546b7808918e607146cc847b2676366a639cd551ade01146394d5599f63214aa785b52aaa503caa980e701de355465640c183860302aabc0412aa1554e2b59552aaab11846c1847908ea11dc6568d991b3601040e280c0aaa74ebc3fb84d2824315ac0905551838a45426aad54f2aa24b7c1668d54aaa3117c23a9551017d35569e5838f1aa955460e28d98aa9f10a42168d6f22da365232fc65f056155362f68440aa9700b4035534f8916441a2c0c30f044e16043d08589269d508e2929422a45f024c9175549aa8e307426789e52302036438d84b8aa8f1cfc31a857903e212e2aa1c017004602f278cd54305ea0b7c78c55458d521462904c35d2411550e77982e11ef5550627c93e2aa7f2e0433e8c0aa4df16cc937466d892a4a62334c66d0cd21caaa9ec2f516cd49765c3867d183d04869d787f709a1019e033812124b92e965d283528fef206c3fb553b8cc619843954117841a1cdc08b83c6aa7308141c98099035154de106953587120f12a99c1310266457a69fcd3f040154c62db85e88d3f1a7c34e85a6aa5f17f49bb552d8d2a148c36050c588064314a95c1fb0971202e8d6880b1a6514060a485230a01487690e829eaa530e6c9ba5141a2825302038c6310762159c3f487ed0fca20ac62e879f0a7213fa037c071000201baa93c399244947ae24291eaaa4b1cec2968572aa47010ca90c5bb2151547e09980b703a5413e2fd845c970b174c3954b4fa73617a24e2c62d0c5e2d3a4dec5bf215126e64e2904e936f26f45bf89b7098626e25bfc4cf098e2dfa4dec9bd1709547602b8410aa3744c414f5519841a0f12a8bc20d0d7d2dc6106931c953716f454d861c87030f6c1eb859f0b26187424e43758b3217a21b6c37507022bbc1b68b0487030e041b78b7086eb2c441ba8b76aa2b158c9ca54758b3651d2a89cb7315da0e145854b73871e0e245b95511a2be0a7aa87c6d903b154362c685970c39542e20a8057096d54261028393013250321f7c04507dd486e2fc861c83b30dbc12087390c5e541c13f81d903be486aa83c7bf0f7a1f643f2835303ae45da097c73b0af504a609780050251535e10d80490ea31d4411354a78b7e125430d4ba1838a2e82a44c60b29ad51ae10494a6a89f192ca4447058d4e1c129e2c6a7289d3df61998f7ca73f00cc9cf52f38b5e4bca930c73b28d51ab637093c482af1ab40ab4ee182a249821fcc3d107f1050e0a381429da73b8423b847f08ca) (q (ReplayFast.packedGroup 6 0x335c1fe450b806616c466a44d38176205a090c0bb0ad615a461280bb02420f842b484d30c6a30142648c3089a715a425c80d908ab301426589f0824302ec2b38569024211546104121824211562a1853f017607a41f1856f07da0fa425885cf27da0804624850d006630fa1f4c5cf081d048605d85670ad2303426484cb18760a6c4fc40bb83d2048405d83e90e92134c22a845b0026023429483f118921e0c25c856f0a151e0e38d87210c6a3552269c3e90ad615a422f84890922325c3c184190866356463580ef0096134c40183fc8f0712241f480bb0f0607a42b3852b0bd2301c2e788748f070fa405d81210912123c6b584910ad6159c3c18449012653e4598474987d202ec09081e903ee024422d845d0912123c29487490f0735ac2958291053209640ab881a8e9314aca2e85e90ce7173c25c43e9817604840f4856f07d207dc048845d0a5214ac3398567017614a429581210ade0fa40488c070852117428e81e9081a29ec61b84e50bd20cec14c8bec89cb1c440ed81e50e0e430a1f4c0bb07d2140c2b38529180e106c2148c6c87d302ec090856707d2442422a8c1b0a5211e46038c410836142c64d43e987d202ec2724673897218d4a2e450b8a1612c410044e5823a154c28e856703c2076c0f287070a5214ac2b18c0714f604e461b8ad7085205b43c18787018621bc0d3942306fe2ec4a1b8bca87d30f8c2d880bb0242139422f84910ce613743a787f921ae0fa401c8c888ce7123c248845f07c6331c6508d8721ae1ff43d5931519d916a62b58567184d13962b3910908b602342728ca108f2306a272c5b109ba1d3c3fc84e508f200e41f444e58b623224620803d04023354285841b193502ee090853f0a82150c2d4855d0e921144294856f0ada14ac2af83db03d20f8c05d881d09ae1394015850d169e18d4395450d8b62312c61f842919a9139640e84d70c4a04dc28d810d0b9e19ca05dc3e30b620f6c0f484e508ee20cc05d803d07ce132c2868623189d14365a786350e56143426b9383115d02ee62180bb169d20ce3f9881f09ba188c6c344e587b607a41f184e521ae2fdc4a587f30836135c40f84dd189635cc257872a89cb310c5a7894b0c6a139205dcc4308ee11e46688c890c9e142426b90cf01751d260f481210b5215742a083db08b2443c3a4802308ee11e46558c4109ae193c30d46738ce6169a2d4c55d0b5120869cd85a6903b005c01381368b53150409083db03d214a42b6852b0abe0fb46248b4f273619442d48749129618d48e585a68b5335ac23f85a9192d04860f4856b0b2e0484225844f0e9214a42958bfd099617a414d89e88e9315ac60941218bfe17ec301881d024207a494c8d6b189e159c294856d0e5614246bb8c81083e301a090c5970e92048240ec56b0ace111c61347498c8607a4294852b0bd104862ff86070c06165c0f483e30a5215b429585e90532055c090881b09120fb2090c5ab0242316c622803308521cac66a850519d9048623b803f02421d2420d842918ea140c636481b8ace347469d8ce304c62cec9688a1c9033140c29f85a30b3a13b240bc5670ad230ba408c73b0ae5200e40d88028f9718d489a45a9853602fa272c72b09af1a9493d41e98b7607a2268c01d026d07a62c783e30ad613440f48c710b52117c2db8d6b08fe119464b8d5d19be3584272882710421eac40c8cad19c631f426b861310b632fc02091508b5316dc63881e907c613442c785a90ad635ac40e8c570f42205c26980e719c631f42488d5d106620443e586f11a9e072464282631a3a4ddc8ad834506aa32fc6958f192771321669d82eb045131f60738cad017d315e2c790af103e20cc6ae8cdf09ca358240ec1e9192e07a46b583e309a216442b58c5709a620743b787ab19c609bc01b90ed262a484486e82cd05be32fc68e8d4f1a5604346a04c5783d2315a638c1e907c6359c2db86ef1ad5315e0778c6a81830104060483d87c214a45fb480d811202f23fac2cd25bd0f862b48c1883d30f8c26885910b1e16dc41e87f30ffa0f8485787ab03d2320462d8477106600fc3a48c7118ea14fc66f8bbf18a64c5462b41e98aa61fd440c87f3215e1eb42c785a90ad600cc66a81e908ee20cc26980ef101a32346768cdf19d1203607387f3215e20cc2d4803319aa16442c7940f25be098c17a880d194231f4644480d901a330c66f8cc6901b203404480871a3d31f665a8c9c901b07148f847f78cb20b7c15741e98b1e1c4c2b5856703d21c1c3fb8c852aa60484077880d0c9210f421d8853000e02042c287bd04fe08ec688483d8b5220f4019887319aa44ac642483d9902316c01f912a87c30f8464086ef18f90f862d4803319aa1fe441e87130ace07840ed870719f60f843fb8c851b2e554c090855b01de1bcc0d192310c910f8601987fd0f561fcc857847710661bbc1f08cf3199a35f407380ef21ba329c6a9808926d533ee68a84770dde33ec6794d158b5200cc66a87f7190a33ee17a92de99ef0c3c9b94c8588ea11e42308c8499ab0f9c88b84dc990b163c2db880d9b2e32ac6c08cdf1b0d13762b385690cae13723fbc5b719ed0f862b584d30fee0f82268c5b709a235ac406847f08f6119464b8d671aba3214656c1c90de2353a642c58f19be358427288270f5616dc6b58ce322a200ac0208cbf05ea) (ReplayFast.packedGroup 6 0x1b3c05d4a858c6a52423c1c989099e2a12389d53b0cca19840fe851687c716e405d41e9817616f42e08113981a36042308d6a81772cc405d87130af607cc0f881ef022615cc2ae924307c607a45ff8bc7129a252c3c14bff916222bc3c1c783089e1c949be84e70a2d113e40d872b096e1a9422785a6978f2cc405d87130af607c42b9855329460f8c88f84cd09962f1c2768bd723ce2fba5e3cac323ce2b62276c1e10e0e13b2598c11301761c4c2b9855d0aa6528c921911f0ad607843838be5159e27a42768c128e270f8c08980bb03d215ac38c87170e7e4fdc5988bc70e2615d40f681ef042a153c2a6915d09ce254461489e90b4e13342258c128e2702ec0898b310e7e447c389856b03b615742af8be518522b3c609860f17fd303623284771ab92ffe1c591b2978f044c598873f0ad62f1c2ae8bfd185213246094bc781762cc439f856b0aea08545fe8c29099e27a2598c0bb07c62cc45d8c71b0e324312598c1e90176044c1f1871927ee1e0c419c73f0e7617a23c1c5990b36103459843e38ad20f8c3c1873b18651e0e08980bb0ae615742a994a32486447c0f087070ad227c456a8c1909da2faa1f1c56b0ad2309408991fb0f0602ec0f483e30ad230645d8873f18621324266860f180a27c406c8215226a12e42ba844f0a7e44146c884311ad63204419939e976315a488f8beb03c2076c38385732486528c2a989f115aa026c53c838b0676514a3c1c113017615a438d85732486157460c878307f92d3e27386a528992cc69be84b30972113c0fd95450b4d287650e8d65085231e250ec42d084e31aa4fcd2550a2d044e08988168a1f04bc350946e8227143c05d81130a2e07bc2bd873f025e144c0f485a908062cc2287c0bb0ad6159c38c87250af607c428784b7184d143e05d81130e3215ec0f7851507b215cca5186a90d4a07a428743c3a39e0f0a287c5670b5215944ae89f88227205c05d81130a1e100c2d4450f8ad6159c28781ef03e2146439284b9184d143e2bd87190e361464a9585a8880b101431d84b889db0e2c04d82aa8227287405d856709da044c5a794a30aca15ca089d243042a1c6c38e8575022616a42b284ef09e644d425c859d0a1e425410044ed943a02ec0f484ed2486495c10a871d0e76044c1ba84f289db02ec2b384ed0ae62d3e39f89ea96771a8492349eb93d6301a276c0bb167615ec0f98a1d03d2159c60385a913e6133c2768635186913b61ee8669097212dc27684f3081a111c01385a6967728740f4871b0e3a1cec2b8873f0b52044c25c84ef166310342f44a1d8176159c0f8857b0e7e301c2d480d913d527e622385a6904312cc25a8725100707ec28d474fa57643b2272c191234902ee05d856b0ad213943a7852d1006309460291fb1832132422a87cb1861200e27288168e9f13942b38569185e13942b483fd23f61d3c60c446388c2118c6b3474f8e9e13941fe80bb0ad210cc25994990f0718d44f884cd18611d3e27280bb0ad615a43c1856d102e157460c8c2508aa1d3c89a478389ca205c05d878323f24dea3c1c4e507f919ce326945c89cb14ac29480bb0a3a07a42b5856709ca15b43398bfd180e25044a1878307661d3c2598509081a2082339c4e50ace19cc401855d052e0a644f5c9f3099e30d2401c673100621d614b829913ca21be2678c1c900713942b68673017614ac40181e90a520ecc265874f0ace12cc89a83d90a1210344f988af10431cac40dc6df0dc6169a401c56b1826132c14b89e88ce7139429580bb0a3a1c442b581db09ba15742af8673100a200c5f28a730f0e2b3a402c71103b629b45ef87871595200e2b580bb0a56139426e855d0ce614a42af856d0a3a1c440ed84cb0e9e44d44ea898713361e1e19d94a08e9f07a439087290c6a2d3a339cc2b183e13242658c390f9627da272c52b0a5202ec28e856b226213743c184e5185647ec3398c1e89cb14742959131017613748be87110ad6076c27291fb17ca29cc5e3833b06e64c72272c51d0a5214ac898878301761394339c1e90ad6132426587870ce615e48c081f113ea0fee31a84b6817714740f480bb07f61d3c29491310a56139426e88030f071e0c60548038ad61324265857d0f0f27a492d8c288afb0f6c22786730af246040f681f3115e27d42be85d522161532339c71b0e7e27d42f480d90ce51e0e38881db0e0e298498f8bd689cb44c40f4856b18262fdc60f8a6d17be552419d840d09ca17a4032925b13c91d3e2b4874f180a0fec05d83e10e9e15a42648783230211523c1c5690e7e30c23a7c52d017644c428e871103b61c1c2b48c3317d64c7c53c450b8ad215ac39d852d23022ffc26589ea87f715ac2b4850b07f61114612450b87f611142b5850b0a5630aa3a4d50d2a6115f61ed854509ce2082285c3fb088a02ec28e83e30e2215ac0ed913117ca29cc19d931d0de6350a1fdc0bb07f644c426ec51d0e22159c0ed8707186e29ec98f8bec89a7036425c43fb8a56205a090c045215102ee2b38569017604842ae8c2e824304842f283fa87fb15ac2b48c2487f704840f484d30a7e4a6421984190ad615a41fd8d6118ea35cc019804b07fa1d143f9912b220e361a1fdc3e3024210cc0f492990832142c1fd88050e9e1372285cd590a1631b21fdc56b0ad20fec1fe857d0002012c66a8c6a8a1b))))) (q (q (q (ReplayFast.packedGroup 6 0x332388c3b7076a4a346af83d519c2033412e80371a1e1c360808707a9ae31a2350c6a1076a1c1c1d98aff1a720cbc5084707819a1bdc12e8c911a511a861da83b715e21bdc12e82430d4234a237bcce1012a09bc97891bd1ad11a8635083b7076a2bc42f08d4d19c21bdc1808d6d198200c463446f7876e0ed46708b630d7f0b4469c46a1876e0ed457885e11a9a1afc69486a11a711afe07d83b5076e4a3416182fb1abe040465e46a199c200141da83b701fe0b4465e8b63060235b42d98d170fed1786670826d04be35a48de8d1a8b53196c874457d8b5e344c9794571876a45349408d5b08e63252287c3bb27b1142e23c84751dc913a610f80790e85137607790e288c747b443944558bfa0ff62db86510c390f863998337077e1fa4a1987e68527040432b84e283d31be4385864883cb061c109855f039d0786350851283b70ee431e872a8177079405d85a882270e6c89940bb822607942b5856903c207a42ae913103ca15ac5f28113052614ac0f4855d226202ec0ed8213272e489c0c38c6b18761c5c38e91f30a9a1a1c27485070b8216f410084a7016e02d4a8841db82260a4c29581e50ad630ac089851d03ca02ec33a856b03b60f84502833b0d7d0f86089851d03ca1c442b58a7306760e2c9fa42939662044a0f4c1e90526044c0f280bb0ad615a40f08bc707c2306c60943e18b7a4b3c343873f0cc61994a174293822607942b585690a56142c60a41e9822602ec36785690ad60794089855f03c207a45608ac91416132c14d899883d315ac0f28a73017615a438381db0ad61c3433a81e50226157c0f081e90aa62ff4a3e944307160cec22a41e9822602ec2b4856b03ca07845e3856d0766304c0f486870b3a54ec1498623017e1372149c293053a51ca0f0c5291849044e05d81130a1e0f842ae81e087c317042ba857303da1cec94a85e083c30ff405d81130b82143c3ff801303ca07842bd857d0e321c5c2ce866508b227e20f0c1130176170428787ff002e004c5e3929d0aa645ac35e83d7223e079433a870d0ad607840ed870703da07bc0f982150ae245741f086f708c6304a37bc81b24ee154433292c30b4e1a842fb872a87c328144c28a5514d60e2c04d83e08a1f159c2b581e5184d044e0f2856b0ace309c05d85b9022507a605d85bd0b1e07940f493c309b9044e50e80bb022616642be81ef03ca15ac1fe915d17f90ff60f283fc822707942b585690226143c61246bd8abe4e52287c0bb0cc21994331859d03ca15ac2878517169e07d40f78b6d0aa215342ae93c3259e1374609411383ca15ac4a885690ad602ec0f286bd07ba206c2d385690ad602ec0f286bd0afa07cc343873b0ae614fc2ae8c13022617dc39586a118491af6343850f184917862a687170ae515f6097868689bb13746228d6a8a8342a4276c0112619137623f8477192d118e62b846308fe314c0b28ca488c736440b28c8087c7220c37c43e1a3ee1bea0f2c3e103ca02ec39d83e30d0d113e10a857487c3113c1f0881688ab1bec8db949a889f47ec0f2873f0e761d041f0859d0b22186c2b48c3318622fac60c8a790c1e0cec6a343e183ca02ec33285910b321c6c38c83e1080620ca1f0c8030971079622781e50aa602ec33a87110e1a159c3838569185e47ec60c83e11862183c26484cd0dee30144f8887d24c2490c4358a791866147435e833b052e2faa1f0c44f0ad20f8414d89f087c302ec31a85b90ad2113c2b38c2f244e2b548fd8c1903ca039c04d845508c6198c33286612a7607e40f98c410aa24aa494e83e10a81118e2dc85e10d0d113e05d85670afa039c22785290a56118c8fd89eb09da1372231c57d08c6133c265844f0a5602ec28e8959183a13b61d98c4a88c7113c2958529017615f42b38c0723f620f45e384cd181218d4231444f8af607bc0f8917b089e528c88f857d03ca154c2b38ac3180e2f5c8fd84ed17ed113e2bd81f1081a07cc2be80bb0996133c38991fb129a252c60e86350b72113a389c57d0832039c05d856713d618d438985b90bc61a1a2bec0bb0ace15f42bd924303de07c40f989f30b722ffa2bec5670afa27cc14b84dd8a5613722bec52b244e47ec28e857d13ca307c14b88048afb02ec29491fb178e14ac54284638b721a1c1f08c212a750f8696380ba83cb02ec33a87110ace076c0f287070ae64604898851d07c214a42958c7113e6261c4fb89df13aa47ec19d8bc713ca2e3460d8463099210a42de857d1ab931c62bc81f107c210342b9852b0a5207cc0f6851d226202ec33a87110ace076c0f2870718e247ec8f98bc712b220f44a084cd183630242de8635089d256605d86750e22076c0f28707099629b45ef8959183d31c65f68a7b180e30dc4acc06518e90f862b38569185e46048fd8c7112b20f8263ac33b171931c62b489f092b315e40f691f3230207cc0f880bb0ad213344ac8c3108aa18d4aa385b92a76464c25b4c6d86d644ca635c6630cca428262dc7ff1da5315e05d8cd108fe11dc644929d197d220e44187ef07892cc6598852e989f123c9694c4b8c6a3032622c4791955310e43886ba987f0e6c14f4c3b8b2a16943434c1b983630ea2a0cc1b18421cac2a08c3b9ace11dc6cb4c21989211dc6274c1b88ea11ec6b54c0daa76221a5e3c5c107d9103631d840d09712a1654280ba9663) (ReplayFast.packedGroup 6 0x7fc38e81f303f20edc39383b3237a348469f86d304c2143a026c3df04ba16d41da83b70cea4d143338cc9058a362417e90cd1aa1003e1ef83b5076e0fe46c9800f1a5e09743338cef090a0b1413782cd266d003e677804d215a1e840078d210b5a00fc1318103045d0136677804d012a0f7c1218127038607146a886f51b19049e0078d210b5a00fc026809507be090c1fc8d9304c6049c6a883470dea1f1c8a18d8d1b0a332c6bd4127876a0ecc6414103809a02541ef8243076a0ecc16682d724fa3542026c00f1a4217bc2d683cf019a328c242803904d201e4677804d032a49e43b2876d215a1ea45bd93a302c208ba026c00f1a42328c677804d1aa201e41348039090a17bc2d683cf189a03340fe81ff075207cc0fc8127215a2dec9d18349069609f40b090ed0f521db40538d3f061e040a0b0c21d054e0a942c582350e85049e1da83b30f4208bc16683a0809b49a416b90ad0f4243b2007c00f00724a04651400f801e35441dc83b51a1a35ec23583f91b2616b40269281194633bc028c07b04e217b416b90ed0f421ea4857876d0882029c298837f24ce1f1c6c2404d801e35441dc83b51a1a35ec66480ff250211ac1e780cd043a328c138807b0336029c3b28743009231da007d29f07720ed46868d7b019a4a0465187231992003c2358c4d03fa07fc1d481f303f206540e68d3f061e1e04026826f19dd0136169830f01fe01ec01c846b0bda16b41e7821d014e1d943b587c3215e162c3a1877d0faa0ab42208d330db6196c028804d024e05f43188161055243a2007c3b9076a34343918cc901fe4a046518d7b08d6182c1ef80cd094a4a7c0078237046a1e02007c3b9076a34346bd807b007216b41e780cd043a003c3fe93388f030edc1dc8563168512966648ca3019a07cc0fc83b7077212940e68d8d033a2a541198aaa8e4735ec1fc8d930e4607e467f854f1b1a499c6c2853315d11bb66bd85c7194517161878d3e87f316b41e783b5076e0ee45058d211a1a35ec2f6846b2502328c01c887b00f61fcc3fe87f9215e1e0442884411a66281466483f9059a0b841798d2f1aa20b142ce943887f3207c2f680cd043a31341d48a0f1a5e4a3c6c286570202138429a83f90b161a0409586950a021bb42e28d06941f1f0c10e865901fe162c3a1823726e528163d58cef076a0edc87682cd05be2812505c47719de0ed41db8263266e0b3417a82df199228168ff8d2e93f319ac16549f18cae04048b049eba16604ea4ccc5b3260d25665db8a86925707d41b248df8e6605e42ab82aa8227044c46f49298a5a447a089c11314fe0a5c4c384cf223e14b4530411394321cbc46f8297130e044c5038611099a131c5368a7323f6222ca848a7a91c71b84a2d488b8aa644c2423c0a10c2e09da089c11314fe1cf4423888a8227044c50c8a33071e511c397829705320a344c38a7d144e238c52783972265238e30886d904821be48fe912e91bf0a6453e488ba27229b2423c2970532261c2668a7c908b1cf49ba483d84aa20ce045947e8b8f16bc2e3479d8f3a3b9c23b8edc905f24ac4948028902f0bec870852e900b2014a388a70900b0cdc19d8a309007082c8f247f788fa11ec76d465f820e197a3cec47908fe42023a8c5d70bba169a3a7c5a10b2a188a389c7131d7a118475f471388f2119c81f47119d1e097c755470d893e413c253450b88ee142a383c2711d091bde1c483731605143e2878acc8d7f4fdc28b8201021e05d2350cf19203a0b747a345e188fe11dc76b45c7806e09bc3a745a98c1e185c59e457194da30642918c1e89ff165c2c785e887ab088c14542b7856e0c821dec73702925154a9642b1a9f2400c7d582611db5040e01b82270f4242b49d1827b0bde16bc3d2884d0f861eb43d5821d21c64c041028731020608f400580510b521e72081c5870b8e0ac4423810303d50aa6399872f067d08c65bd90ad0f424bca0bdcce10d420ef40bd83d51a1e00dc1548cbd046234a493682f50e2108c606683b705ba13fc1188ae6855333841ea80371a1e0ef40bd86a1019a0ed41db91ff1a5213fc11886bf15cd08c610e82a9054608c446f875089ff0edc1dc8adf05462b821eac3bd02f61a841da83b3192a097412192811a52346c1a3927d1a990ef638e81f30bc21bdc6a68c95254215e20bdc2cd0d42338462480cd07520edc1dc83b307aa34a43868ae115e605ec64a82432502047468d8347069209ec6a68301038635b454585b30cb2081c11481a30f421e2c3e1875502060ac20bdc2cd19c200dc1138d0f07660edc3868af307722b841ea8d290d4233841da87a10f4a1eb4857884d0e0e00240bd810301fe041c65e83bd1a3645348de82571ab635a42f585710b5e34ccaa6861923920dcc36b9506877b357c1d983b70e1a2bcc47183b915c20f5469486a119c2312406683a9068e0d2c13e827b048a35341808d391ada16cc11e888b0b92355c389851d0a062bec27f882f10561e5c1de88448e2731a469c83b71ac605ac507470799c200dc68783b70e1a238c166870701991c3665983d5859a1a8467080cd043a0ed41db83b907664a3412e8d5f006e0f543868cbd05f64b3417f8d4d0caa16746b682570b66089c68d87a10e260dcc97d8ae28e270edc1d9837315e51c361db83b5251a357c1ea8ce104ba00dc68782cd0e1a)) (q (ReplayFast.packedGroup 6 0x20861ec83db07ba47ec41084b312da189c87448438f8e0dfc4b5872f0db205dc1d688f1143a23fc4cc819f12a62d0c566856b0fca22c43cf80d710860a544b34a1d8ff2080c0bb91c30fbe1e4c62e953912a628744584adf81722b7a5b5c20b29811f1e4b583d907ba1f1a5b1c9532932133445847c78d2a1a5c3e34b4f8cfa2bca4b6c5690ace25b25a1c33b28212cf63188cba95f70e2c46f495b92b62bec462852112852bee57d85e712d52bee29188c492b7147457d895a96630e244784b03a56a546257fc7190af52bee9fb871907b20f74a09851495e73e4c7fb82611d8d2bc61038179034d2ba636b87330df52b8e102920295c348649224adf8c3a1282566c09905552b261378f9c955f09bc7604aab8d460c8a3d7c30f0f5e197a3e2c7ad14611ebe3e287af146101f60c28360809f01f40274a9f8b6a4c0a54ec40920852a5680882df20b5213e01885af109d29e61eb83d91c9e29e2495c2b506460c8438f892a95170e548994a89838602e2542d11f053d29e6557894294e34f1c0364a578e3e1c5c3694a4f8a664a8a523c32b14631724a554a1d87b20f6ca4c4a118c463b4a507c37d03cd0e062b18380914f0f641ed8800833f0a3c4534161833e0582505c61124bd229e14688a6940b369ca768d9e9273026c028492f856a0c12453c291114e266449784c7127124562af8914933318fc1ec83db01c612ea48ac18723e521ee1be88f090870f641ed86270c5a12ec4a948018c6a12ca1c0d1d507011fe61ec83dd028e05243e3c9151972256a3c0c29104b106060c08131039d06b60d6830a85b73eb482482e91e8d0b6616c82f102c10b6616c8eff05b63bb216cc2d905e63e022a2c72b0a8a0a9a3b5c37324bd0d2e78c834a8e47085409746ed8bee17e439546658b6a199236dc2eb05c641ba350c1c527291a262c786888b8b1ceca5145818b021714197832b16f1110606e84408ccb00fc87283e68b8b28dc1948a588b032dac5238335174515de23c803907c9143623f8e9889d700e48f644df89264b22252c07b014511c669e8302881311dc82c415187b210240a8851709d6169a229c11314ad110622984b687f3123c88243cf8b6a4af21d4c73b0a56490a1bcd12d0c910d2e3508fac8693100c26943478dca0da2159c16b25810ab602492b28553024c3038258854f19a427942a58b3216442f4424b813604a211bc04b084a13e428684de839714fc279419f85be0bc417a8f1682c3058416e82ef2031058679f82d71e3901460bb837f035101362ab940c801f003c6a8804d2195003e007817b03e607e41b58051199205840e582370336067c651929d1b19072e0e7929d039508de11b804d076a0ecc54e8a9f06de2a2211bc05119920bbc6774235a4e20e141bc8ab082c3364c12580511992364c179823700a233241b5804d076a07cc0fc83b324e6328a028ccef076a01341db91ff1a5e003c0bd804502c217048b5845f046a363499e929d07ea363c6518d7b0b5e00dc02842358e3a07cc2a9857682c3364c007817b0de6363499e824a809b01340f9871d0aed01360268d2f251e361416681fd03fe07cc0fc81611b2608d46a882fb19de332469f85b302022dbc0b18c76846b05846c9823504971bc46c74235846a08de00792a702f508d60b08d93009a34bc9478d85001e05ec65182351b1e4cf46648035252e1df43d3899919dd08d60b086f11b2505860268d2f059a003c0bd83b5076e4a742e0866719460b2c677801510020fd46c785c71af501360268cee8207429c18440c180f6068423880a6809b0b341da83b9009a34848de8d0d25021bb46c7404d809a354406080cd03fa0ed40ff81f303f20edc1a385c515e10306136825f02c2363a026c1fd03fe07cc0fc8cef009a0c0469f81031b1e0304137826319464a04690410399de07cc0fc81fd03fe013469f83011b2616cc16680c1237a3484007817b019a098465181c3250a557420c80e729c631da060c7270e3a1b4c1db83b30a1d0136007817b0182363c2df804d07a635ec24592d2809b01346518cef0182363c8de8d2104c201e466480ff00760b3406694d718ed03060268ca319de0ed41dc826f0206348412a80130181040e67782cd009a328c63b90ed0f521db4433404d801e05ec021804d01830a84007817b03fa07fc0f981f9076e0ecc69f83070a1e17042f390a8809b4a046908cef001e05ec13192a71b1d003e1ef80c1009a003c65182430602049a007c04d001e0b34865400f801e363c8de8d2119de098411a81031b1908d6677800f1b1e46f469082610b6a00fc11787a90ff61db43d090af018208d42368d05242213141f242358b7a313c6bd404d818233bc0268d2f007e16d40078d8f1aa208dc11a816105ae09ac11787a10f8642b403c834704961f1c8a185891b0a35ec15986650a7e03ec279423799de01346978d5105ae003c6c7803f019a07f40ff81f303f20ee465192171a420d1c12f85811a7d08d66c68cef009a34bc16b826b0207120c99b40c199de364c08180c082c346f469040c199de013469782df007e16d40078d8f07be328c12181611aa24a840608d8d198a35ea0b0c00f1b1e0ee490b8d21009a34bc01f85b504be210c1a387a10f8e42b46c291431af617ec66f86f31b19049e1da83b324f9013602683df04ba040e0078d8f03fa) (ReplayFast.packedGroup 6 0x470c43087ed0f26081c13e807d044a008c00b85870cea0d8405c8a79171a4264480436180fa46ec385827d053646cc492431980fa23bc111801701b21f2c84f915114390c5e14e827d00fa23bc1ea85950b42088c7fe91c9123a0c5c7ff82750c3a1d3c8a98a78862f09f447780230446005c3088e81124a02e48a887ca853b44cc477807d04fa0a741ea88cf11b2233436b8241243e05f40ec87df0fba1f5c46d87e30f821f9429e91c917fe10e43e588d2853b09f403e88ef22660f54111829d126a248c399824128f653541378f68853b09f403e88ef22660f5436b8179053a246412091c30fbe1f743eb87930fc61f0443b95390a7a229c4528439126e1f2c155d1c912590a760bc807d11de088c3998207055619048dc427d853a089411183630e2e09f42a9918084fb08941118361030a0c5c04a829d04fa1ccc0b983630daa1c0403e82ab06320a6c46f4319a376082c45c4317924e0a76477827d0e660894111836103da0d8c38b86d5030a01f4011801701722ffc74087e710c243ec37e427d844a088c1b08173030a2d8c380807d11de44cc1ea83b10046005c49a8913119e159c2ab827d114a02e443d8099053a3a5c18b8eb084fb44cc112822306c206144678701126a155c2b38b6312260d8c36a807d11de249c4cc8b3d00fa23bc899822304fa3ffc308829b126d09f689983d500fa23bc1d8822504fa0a6c49b87310c221bf480b831910ed2666112822306c20614a6581ed06c61c5c8eb492780fa23bc2ca85a104464d64a67407d91de44cc112822307120e4c4cc807d119d24464888b6d124d0c6e3f287bd0fda0ec4064820d10f20c6c0f54bff8e6654648e28898974b084c2b18ba38e7615e218cc3190f3d2e3611281ab0b0e047491c4adf8e622b7a5bcc96b08b12db61128aaa96c70894111836306c21c7c9cc4b3d9f7e3d6c1318fd496630a644874adf86f2481253cc8cd0132228a49fd5430e9e24fa538c55d226128763a794ce942308940a0831706422382505c7332a6d259ea5a9145264d23f6112822327490f5647e828f07a9237e4b388db11be25ba4b3c6111192237c479493f84461e1a30fc20d29810f564b3822507aa088c47e871b051607dc0f8873b0c3e009c00b8c3b127e158c0e7830502752666473837d123124fe49f8023002e02e249fc967044a0f5438b822311fa1c6c14581f706d21d0430f8291129a26649d688af0b2a1684111861d299e24fa4ccc5632125259e11283d50e2e088c47e871b051607dc1b4873b0e82187c14885950b42005c4b38563272a18744cc90bb094d26661cf8c3b044a070c1834967844a0f5438b822311fa1c6c14581f706d21d041d1495d92ba235447789310132237a49fc8ed098e23d21eac61f11fa24fc89c8291044a16841118967086a447c2b9857b294e125c0f681f107aa1c841b493ad044a088c2f383a31876533c182900d11b9259e89c8291129a165401185a1002e02e44b3861d094d259e01185a112cd24fe89c8291129a165401185a10b36005c2f490a9127e15e44b3c96712d7157422e493f802e008c05c894d28ea07c41ea8721127e07b42d28027004622c42b7852b27e21c3249fc93f1152131c4a349678b2a008c2d0801715bd254e04c839311bd187e47e89530522187a4afc1fb0515187e147894d0c3d256e1b995188c3f16842ca861f2a86008c22c801718b5254e47e828f115623f44a98291129d254e47e894d098e25224a6c0e30c7e0f524a1c0b523aa0a7a499c29b017124862d285950d1d24562ab8ae891ff089478a82df1ddd229e3988a0a8e03064445346ff8c720a2a2c3c7010e061bfa157c2410c5e4484324423d847a161c15748078b6a10a4a7147b1883e16c40198049061e28c43d888070ec21fec9a1806b09820f92414c36506c218149b046cdaa5a20a428046c78d8e1b3439548f1838a235e04491a09163393c21388b0918b0b7c93748b1885a108472048a7844a088c373836890f7081c10288a490870e141c58aa4906f4dfc1df47f9899a12fc4c243db841645049c043d99f1a41641318ff28033256c53c83d9003214b44a143d98ff20f641ed84c3099e22c4a4c89529043106c78d47f98032178c4b347d3a92638b23e3cdd5146237823c3d4e52625167e3e987a28b270eac0bc8c6087bb0e6410780b5229d0f5e351832687031d543c581a2853b03248cd9538852b0e5c9ba419f870e46ca012c03314e1006600c894d0702235c05d83dd07b6164c49084e512be05e436b896b0e5e1f1c00c894d12b623143fc8203004a254c14a88ff0f0e067a14ac3b11679009610187f907b20f6c4cc84b511fe03141d8882080330f6c22f802507ae00642cf829512660a745b680bd1da50a562c989210f8e25ac3978b790b3e229c4a98295098222c214ac3ab114e254c1ee83db09ca257c2aa86d70ace0a5447f86310f3e21dc59892048b3f259c1ec83db097e2d8a2c9ca1d16f22874421896b0e5e235c48a895f0aaa117c41b887b1422164c2cf83d70c4623c41be90669423117c2c9859f07ae0f6c0e48a1090f7164c2cf83d70c4641fa41bc8d7122a257c2aa86d908c2465441b887710f648125bcc61711e12db62c9859f0c4528764a683811086235a0ebc1d71749210e1ed83dd1086154c2ab895f23e625b62a481ed0e2e15e2421c8431189))) (q (q (ReplayFast.packedGroup 6 0x22741cb80b9169d09ee03188b70e02228c45a801f044a088c44b827b0672228441783230e3e460c455889d0c42550c30994fc80c72db445080630e02228c13dc2a307aa0894111889706563f8c120889c80c7179c44b88b3069609ec5b688a111260a7403e836b11521b4418e88a3240248fc031431d87aa09e414a829e80c7051c19583d5044a086411182a3202a38347f18fc51eee0c7c0318241048a08cc2d9822b0d3248ea13dc56716da228414e807d06d60f541d882250446295c47e88a3054648040be87db0fbe1f4444b832b028e0c747068fe3202209ec0b481ea86970d2c417c899053a0b340138017112e04d409288ff1e5d0d2e5b688a10656225a14ec2cd1241050639d84b7096607c42bd852d0a56105200fc87b00460f5413c801f01ca050414e88af0696258a410c2251dfe3c741688f2e869722b441782cd0b4a089400f85950b36005c2098941098a24b41d9821713d642a43478821069520be4179131126120be8ea8027002e0b3409a807d0b4a089400f8595004616842cd855d0d1e117462b88d3105e25442558f1b082e14a488f893091a719f44b4482f844a3d2c81182dd1f6d0a764578963105e475443d85950046168400b84592a861d3c3ff8ed31292131414e48ad929613044a8482f8776050416683a700f9050643d88af00fa22b40a0890f120e130448291d5074d05064568103115a01f40a0839907aa21ec417892d123a23b445387e50fae487c9cb8954905f21ec013801f0046005c260873f227220bc48d88eb041a1ccc62d414191aa21ec45688d3098a01f41b589390e0205043f68bff115a24c20a0c20500fa0dac3c9814111ce24d404c855722e505060a0809915f617944a24939874601f2469c8d310f5246610285591271234e03e83a30e0223b4469892d12a62552456c8af166221ec45788ad0532255a456c4c5223e0a644a3852d123121ee43d88af053222d243dc87b114a22b445788b518ba3186105889698bb2274452873300fa316c451839911fa227c629c6d518a6154c8df4c53914a1ccc03e836b078a1f9c430914b0bc622da43dc8a5115a01f41b583d5113221ec44e83a30e022ffc45987e50aae2bec62991b898b701f41b583d5048244441e248af915e131c4a8431b80ca22ea0a0c07d07461c041ea80c9076223cc46488ed11ce159c36b8179040a471431887330b261f940a0879f0d260c6c19388e098af4aa410b83a698a71ef413491c8929f0f54111894f124a185c04e82411d55313e3a09138988315840c38c40989b16dc30e4c4b80b24e32624c5572a1131160c181cc9883083c87f4c339f460b847bc4c2f81c200a2610c7330c2e0e24a14464f891617ec2df85cf08620fc40088013082a116c26b881b0c9e4d3a60dc5bb0086123421883f082571234887858f2119000600080090255305601f8cb11075138e08084e2980b3984214907c89cb49249e184e4971b02b407c4a29808a28a25c2c02f25e917462e88b848ea30cdc9f49264803300643a8481b8032206a26bc01909ad060e00c81828d3f006434f4b63803254ca59ec019234d2afe00c94b294f30064a454a1d803248ca4ffc01926f905d600c817493330064881495b803245224a1c019216d24ee00c90a28c4b00643124029803200a22d3c0190b4d23161c59411236e161a32dc6591189050e32d8142926f098c1378e92926739fc1348f56924f3f0c1308e9e923f082c55f491980fa0e6c2d28225004e165400b868729e5245611194fe91bf153438648d983f21caa467c20d078d229e399895a8fbb0e2c48a42d986d60b621b0c73706c11f2e9d5807c8f830c048b342b7829e0ada3b5c49b27a119b62df866c8d3b021c90444418c6e1102320c01904f20f548af42218b6634c20a1c221028518563058ea88a7b539c2694383877627fa1b0c33b07050c6619d93f4862f0384a4f42ab8d3a515a052c73701490a762f2893c84fb05f490741d9a4a202d48c341d792762db4489410387aa09e414f407da26623bc08180170046075c05c81d900fa0f54111829d04823a8c13e88cf0132229213ec3d504822ffc3f287bd0fae472490f91c311b247ec46941038206154c13e88ef07aa496c1558241123d0aae2ca85a111de18740eb827d00fa44cc1118fff0c22249446d8937238248648e241d983ae01f44778223299628720ebc5a107fa075c1ea88ef053a090403e82230e9e533c7ff81d92a850a7613e891e83af23bc1ea913300fa09e41118943299d040e13e88ef03ae0a7408186110c2e24948ea891a820723bc13e829d03ae01f41128223002e0aac3a794cf1f42405c7ea9071038a550c79e80e71c7a0b7440389010206419a155c1d700fa16842b183fd20e10a760eb807d11de0f542d0822304823ff414e83fd1ffd0a76111807d07aa23bc1208f69044a3f940ca8e810c2a071478680ff05ba2d9a0ecc22311de185c7408611016a0a6c4a741d784fa01f4477913307aa008c1118017053a233c46682410db2076446d81d712663a020ebc6d90e661dac0eb91ba853b0a7413e807d11de44cc1ea8223062e2464120817723863ff43ef87dd0fae1e4c3e088772a72229c452893706320aaa18bc29d00fa23bc1ea8223238a1f943f387bd0fae1ee48e1831706c23a0413194cb0aba3e7a1b0c8ef07aa47143f287e70fae) (ReplayFast.packedGroup 6 0x42d48be84f4916709b4457c26b1dc522b616e82e9202122ae7458fb104d23db20c6c2631f0d06260c68189005115362a6845c8a2314448f048a99c72107c83548a58aea15cc0f7925891470cbc19d8bac91430aa498d40f982ea03e244fd3a706c505860b08c331de122761aa90b4913316d4a13489792b62256320828a8b370b542cd489383ee444c84a8637097110060198479080122460ab84f090f70b849da4879835e080243bc469149d21962f3930c907720ec590860f162d20ee308861717f1116622c84570c061532418c5b305ba49ac43287ab26dd0f0e1e1882f905e05ac0b28eee905f376c0b38db88787537c6f3437586ea1a1a1b8c20706e20f0c89e48218d3e1b4a26ac42309a91fc684e91e289ab12ac02587f109a9065e6258412800b003400280a281fb03f40cb812c900b0aa48be47cb8b0a10fa3e2c66727fd1efe1998a308f1717242c5474f892e46ba380c5d90b4d1bee018923722321a0a34cc26f090a52fa342c42b0cc91a0e01892f68cff09a48f54679861e28c230dd0af103e4c3a2cdc30f0cbd149e2e7841688c71f143d0444d89f243f2200c0ef08c50d2e41d85b52356509a18fc013004204ea18ec3ab0196282c1068b98863750fc8da42a3900a2f8c529833916e90a7611f828a8207012c081427b867248b2122c7250e3618ec31b81e70da508ce73d82f51d1d08c677382612015079e34286830b4d075e1058737283d069e0df90c0820713e40b281010a4e20c43a2881f0801018e176816313e1014624893d0803f014400f83d504f20a7c00f88b5113a184439883d50c5e018c44f807d06d60e54451888b03cd007e14c801f1156550c119401f80c6227c14c88a50e66007c03e836b044a47548fd889917fe22cc10387ed0fce1b5c2ab81790f2621840d3811d04f501460eb8063003e01f41b583d502060a64028839b072e243c46e890104fa47ec48640518532075c031801f00fa0f544458231072a091439888f511b624941028099238647d40284245848a47ec14e424587aa032403e836b0762159c36b82a311ea2324472862f040a05e418d9101048a1ef43aa8a1110f1091603e836b044a1e2c122431b80fa0dac11287df0fae1e4c122c877034e451c08e824485470f541518c4902f21844a9c892528761e2a151c07d06d60f5446d827d11990a7603e836b07aa25bc49188f30c5e18440f3423180fa243c46e83a511961cc4308870118922432081c10303ae007c8fd91d5046109ee37d82458cea0c1a118c07d06d625720ebd5430462075c08182338e9e01f42ca80230b42005c2f283f11da6116c38093970745075e14c84cd03ad08c6031807d06d60f5448288eb04620a641ca839b03ae246c46886d902ee1132118c3d504f20a7c2f282232a861d3c4758595002e0fc449e82b1085224fa0ebc063121e16542d0861b07aa09e403e88f52a860a7c1ca894e80c7018c118829903ae08cc4608337118d08ce0eb8b6d1125075e19c832b066a075a118c0630532018c118807d06d60f54119889d11ce032410683bf0fda1ddc07985e5063623a2119c2310b2a168411995430c460a7418e8ec6846708cc8ea8062846309141198063053a01f411291bf038e08c2122c23300c60a644528c6100c60b3462987ca8467018c166807d05320e9a118c0ef262108667428ec705be3aba031c31f00c60a7403e822502060f2c1188295043240547c9859b05ba0d2c410421980c6089410c834b11fe0b8417a8f76843316542d0861d053a018c13d831f07aa089410c831d11c2239444a82a3048a19e433f8f771d5e3f14809823324764bca2cdc2250446405457988e105462392118c023002e02e414e806304f60b3403e85950b4218741d283450b363e4c83082311d8d166e2ca85a10c3a008c00b80b900c623bc18ec31d12290cb617a8f14863f0c34031831f053a0f542d282250b2a16842cd822316da23dc13d83230642090438f81f506d22442031c31f00c6007c03e836b07aa16941128595004616842cd8223002e1a641868aab06460c844b9871f03ea0da448888f704fa0cb44b89543230602e234cc31f00fa165401185a1002e1efc19583351226238434c8911072e20ba34cc7bf0656238448b829d059a01f41ea822504460904196869927960b541768f088f7f0a7443d83d5044a088c45d88bd0546090434c82eb1ec90cb6031829d00fa0dac1ea8241065a44bc34c860b0f7e0bac448489391820ca445e487b91de0f5413c807d053e0f2c43d8295117d21ee2ca80230b42005c417c0b90c3a0cb61128223065a0bac16a8e830fb73d941348f7e865b0a7434c832d04c21b761348fbc865b0a7411286dd1d710c7e33e831f067222ec14e83d50d3209043ed832d067222f23edc22504460c8c190871f28d222fa36ec29d05a60b4477f834b1d211a6611282231fd20b447ba434b80fa008c00b8a88863f23bc14e807d044a008c11180170cfa40547c98af305ba02e40e18f2e863b0a7413d807d044a008c00b826105be0bd47578a8911fd09ee11282231fc648547b3406380fa0dac1ea83b1044a088c45a862f00c622dc39a827b1166159c18e88a106460c84349871f03ea0da445186dd02fa227491e91b4863b09ec45988b500c622dc39a83d50c5e0a7403e836b04f2008c1118017065a1a5c99488a3053e)) (q (ReplayFast.packedGroup 6 0x164430e4b8d93fe12e2546c949167915ae19186a70d0d1006214840085671094159431d8ad60c720ebc33b03ad15562aa8c20809f0f440274593840e164a1c7c38f151903f601a80fc908f034c5c646e18726211a1dec33b077919fe01c867e8127181c04943638dc20d8a68ac03f246d23c624888f09a2314fc244858f08b600842c884f29607081458145938ace164a687c20b26b92b361c38acc8afb09bc2be43bd8a460ef246fc48f11ca237a683d04308c24142681cec108ce4142177c2ef05e23cba67fca931629247622f891c8bc3178483e84791dc533ee23b846120a9337e67d8cde92d725ac2504b799f4e3d747d288251ed5024e0498b788f2b080c3ca4cfd82ee481a67dc47508f6411a1c8c39115752cf6a2f8b3c99e70ce45f84cef866e0cd453f4cd1866a29a2651cca319a211f475e4ced8cd2145a674cf8d0cca410a194c90306520cd451e4ce388d6414a670d03908ee40b266fd05d08ee41121b1c2bd06c5335e8d691cd21d505d603e817499ab38842428e2c99a3328c8224baba39e06aa576c243175528365068a2128e22c52354c6a90e5509ee50a8b23161609ec5764ccda7824492546c3851519332e10583e1870a0f82664c04125b926e605580b1005124f649e86f11371331ea9d916895270e2c549407184161cdc1e381490d2a01c459a4cc5826204cc0144cc3829246a2547c38b151d33066ee94bb1c6132fe50c8b3906322c42527c71f149d32f623b847f1d9132ee55f8326996704641b4418983060622210c427084240f2658d24909e21a22656cb0b151e2bec58f4cab84c237ea653cd371a32097c66e4ca5816a25668c38958923f051c48f49eba30e1e3488e89ea957f2afca584ca388ea11e47614c89991237aa650c03124951c460e18711074d32761318dbc98e331c47b04c7998f2098c1368fbe991332247044c9b9fd63e0c1319038924f249c7b04c9787460e9c15a8368992b0e248ba4c919922375c1338ddc9923098c1368dfa92e742cca28471185f625ca132d4cf0e2209941358f7291673a344598eca831306241d1458d8b1a16643434063805e018a646c4292985322612f8e3c990b3214214842d200132166fe84271c09320e7ee900899033e644128f9698fb3dcc7b08fb11f6a20962fa882498f33d5c1338f5a904b0204255882526a131de17590f898eb3fd412f903898e33f0c12f8fd498d3055c2974c6184c6377a522ca45210e10b47294a458842291262ecfaf085a10846f04c5b8c0a095a558c39307120df45584c57809601247e94c5388be4a42619c26904de3362457d06d115e3ee2602cda51bb609bc7164bff84d63b125f4c26d04de3aea5ddc25502b220f2557d4fd155e09a4a814aaf9d0a098c75045d1a0b22abc7c6435b86ba2f8c1da85d117c60d6c0cb4235872608d22e6c5cd0d5d1bde37b837d17752f8e12b82550b2e51e25dcc38906fa2ee2529ca5314d228f41988a50975754ec33583088cdf19bc1824a53a5b60cbc19d8baa947f29445018afb14c9228e68188a3147e294a451c8a319f92ede21a849e92a34d5c9b5494f92a2253a5d7c0451379023e04793d4975b082c4c64b9d894e157499a440b86aa0b142ce937682a3102c0a88ee0973316dc4f844e589ca1272360c7350d812dd670d901f083e406a2d8c5b10b6a52247de495386d21b844a94b4f856a0e8a5a4c7250e361b4a372c6e10dca0062598c93f1c592a262e7954492ab0ed439586338c662552527c60909ad29162118e609477301421684271c91284621684271c4127c6376861c86bb18141ae46898dce4fea2d0c5bd0d1218722cac5a10b2a18720acc01b02b127ae62584168f2b04943ca435d86ba095a4e3c66922ad25ce1b483a292e3112425b496fa86a29f24aecc4b0829256610781cc85c33e4c7bb82e11ddd046e08d802892af17e44aac6e10b4d1aa68e586a90b4d254e37285a6922f245c6e881671cc1254651d8d9d02ce36c24a7ca3b1b49228e45183331739252e5f78a7d065e2eca4a4c6ab0d4e169a4a3c6971489180e301872a82b300840ac49458cde1ba24a0c9411c66106c7184941884610a4831493f8852411a48ac915122705ac489493d9c3e40b420f902e9273387c214902c8a23016428849359c3e40b42159034925b37e42148fec924b026455c492386fa271a490cf0f02c63fb248ed0bd1da520a6043882904a9246e04280b8922f05ac0b18f4e922b370c0b38e389227058c79c49119c3e52dc81a490f87120e4c55c490d87120e4c55d44e5810e181c8a684e508b923f67cc88fd00f63512483c5bd0c452416080953c92030bd41e748ffa0760bd478f48fd9f3212ac7cb48f7802a22aa47ac2ed1f4523ce5a48a2506762d4a476c10d005103de07b80f5040123ae4c389bb024a266a474c20f030a0732473d41b15d5239640d861a91c30e9ca03830691bb0ba41768fba91b700d43bf876d276d2366956822691ab2edc941895891a72fa41978bae91a30f5c19385cd0bd123362d9932291974aec97947bf8eae1efc52f48c9806e08b245fc5af0b663d5245dc5fd2871129601b84a4916f2f542638bda89d348442748764846708cc77348ab8cd60b1a3bcc8ab0ef23b7c13090068ef3098c1378ea68c37180c22e45478a8e23622a7c81b0a9d04b6080819d006a186c3bc812c916b) (q (ReplayFast.packedGroup 6 0x14bc0ab8835162e2c344d58a17165a2bdc03281d6906b1c1c1b5883511ef2cc4a00826f19a23af241aca5d17a62fec5d68ba685b328445fb427b82c20a6c05f809505321cfc32691bf27a207141218c0d0616497416c903a82c3058425086430bca0a441548aaf16362cc449685ef280215f44278da482c3475414c873f0536007c04a827b0c6a20d46c280b9048600542f285db0baa0a443bd8cc711ee12742b99547055214bc2848a8d12aa22ac1cf816091ef20d405c8015092212dc25983a703ee2a3447b88ab02c322d40b08aee8ef717542ed85e5012a1cfc8ea8d850c6a0a6c00f859f093a15ccaa384470a5e14242d3895507462bb22cfc0950486475439f84910b3e0e3e606830a84f7475414d9333012a0a6439f85e5261a19341c781390486331c1d3827b14224d6ca9f8b7320750e3e148864d23aa0a6c99985e5261a17542ed809505321cfc00f8643059a0e3c28e852f0ef612742bc8089055207cc472913f0d521a4c2f5844b12062cc49ee8afd1259240e14d8cad121e240a3bdc2cd012a475439f8643092215742cf877b166224e49ee826d257217ac9b08ff08ef732b44878a4a8b3f025414d801f12a20e8c1218955181a167a1c7c09523aa1cfc2bd8573116207cc2ae8a3f17fe1dec6bd427b874e09ec598893927ba09b41c7427baa7e09ec81d8f9304da41822a2c5050a89240e5eb89df16e2302a210c4211c523a84821432b803a03940884235846a3332194c903065229441958b9a91ef20a447b90c088d3442423442d799ba0b5c6924925924a2742374d05f20c21bcc82e43e38e660f8a1afc35f0dd13246a258a14905f01944174c8999223222337c66f1b2d344e2f78d1299a310a46d24a2f9d1628bc6688b949d4f055c20a4ea385e24122750c41f2095335666a8da49d270264554c383155228041998abc9d1750545ee4e818e3620d222dcc0b14c20cec5eb408d811a116a68bc5e127be502468b94f69ca70ac42148786951b055c00f8d81082a20d400880bd1b2a2a32727d5051c52410c2e884291b2138e613694be99c7439c1f249b3934e26cc19d897692470e244914481a7b62862237c6f7277911a6234846f0902338a234d04720ba11a482a4e1b8536007c4aa871f244921ee7a281631c91197e43d865f1e4d3816019803f1bb535b67d9904699db3e1c7b38f59104a3e2264dd04525be3e3a45ac8b51ada326a525cf8325be40b2417c38906fa292a3bdc77b25be20ba237d04508de40fa544ca890b4e135c6764d138b5e344c1174df99bf2387a6fdce2f05ea37026fcc0ef1d7537b67bd82d51f59366e6cd82eb05aa37626cdce1d05a237b26ccd00f1f0a0b7c8244d97860a4b2c18548a99152419246bc45f11ae54140e28cde91af33ec46b95049b2b10541f48057088e12da6c9d50b07d133ee67d94fb208d364682194bf1f19363e81694bf1f0529be2d684008b3f2d3c18381ad057a293c2e643438686167c1164a6b94de260e4c184c714d536366c680a1013a266a6c6cacb01322792374c6050dd1362e10a94ee9b13148c56a4d8782220b1a6aac49b017d1b6e36d8d548a23144425d4d858c6a0a6c41a91f099f3088c63a81e719f125762e7895c84a7094c1454d83838602fa6c0c157081e41d42e983269afb18fc6be4d5b864614441904c839ab6320c13682631ff5356e6ad8fb89afb038c1454d7b8ca22a747148f8d208610a496f4d7980822ffc09880af005135de3288ed29ae70484250464184a21902268c01109a135be4a483228dbb3a4436e8f749adb099c1368f669ad716e436286cb13e135a63088a6e98eb180430290c8912322449464bffa8a24d5c085810901ee47c245acc751f211c1e38388b517fe3e426b3c61114cd2f863088be09acb07dc1454d63808a54825f4c3eb0166011a383c8b517d21c1a157c6d9055d35860d693768ef7448c71041298ef604a26afc6110e623122446c0f5111922b64568f289abb0a14a404d5b9ee2099c7ce4d5993fe44d267cc6cb2a7633e26abce2b0dde38b208ac11506cd1b6e36d8f9d05ce3eea47fc8ff1f0535567c6903505e2416a6a9c111059122d675d8f8304de40e2450c8a1116930864ff84b2959311e4833439190860e445bb4ab582f611e4121438f871e2bba386d2210e1922ce2ce8c208e2b354c38a8ab4915f22bc56488b29903067446d4b9d973a12823fbcf6919023d6a285c50b0fed354e1c58ab49aa32b6c8c28c368fef1fdc83f847f1db1353e25f84cd13d1190632086fe9a9b3f6c8019077104a41e26a5cbeb17e2148c2294ac984e22b22132ce8104c9351e3a29342952f39c42338f34870b18bc3168a9685b32f7c1c28b8682c30b640b04d45921a2c441c58a909a87304c4f284c718393506917909c9a7f028413a41c18e5e01320dbc1c1036e08020dfc1bf036a080269dc2c928e64e1269cc45f297d1536165928d0b3a1532690c73b0d15147e28f8d209a6316f44f841cb8b4616740e54d2f8aba4c62695ca61170204945614d1b9a364eba301d4732a7517fe2ff860289df14fc27745779712131c5c944eb89d615da694c33b28e1348658e8a150a462c8a68ecd1d05512a3e5478b0a9a3f488448e4d1da44242f25a7c30b169e0c1a68dd0ef26852ca65968a170a462ca268bc2a9094125ae4b584a6956b2ad41b98aba9843) (ReplayFast.packedGroup 6 0x36d24b8cac91d9922ae80180791db50b0e16188aa92c711d49d740e581060392355c0a928a1076e35581da92bf4dfc5004949948229520c1d04905be403a08dc183023515462c692950aa1247e293843688e311c418548f98ec2002403648ed94e629f4263898691bf011499f48d985c63a8a469c2ef26964032436c42f0a810b5e4c688d2859f0b3c16b42538e6654d206dc0db04a50a2630082888c530894476458b803e0a6c4b14071867601c20a8c59102a10dee3928a4e86cf10a4a7442bf865e247a11ac6290c56162a0e7c2eb2059042661084b5057e06f205bc621016e0fac0e7933f06f604249ca41cf8212447c31080b7091612642df837b02120a7c13c9395027215cc2ba87190e2e4d240f681ef064e0d9c51c823510d902de1bd81090c42007c05b830b060a043446f83b3116623642498bff008206bc0e748df821202dc1858621003e0a7c1dc88df17fe35e40dc81af189610da46fc62102120dec05b9395093e17ec14f830b060a007c9ab85b70bb22524a3188f9057a4d3490e828b03ee237a4a4c5b70e01101e31f840712e102de084911f016d236624f87f98bf60ff2386cff904c23b22357d32d20190dee084911f06f5073e10883b3086e16dc0e78c4b13fe149a1bdc1090c421254247829f213a0dec185951509a222cc21b85b707fa149c9a481570dfe27346cb437b8c42125405b431985de4f4c806418185722524193895b12bd042622a8621021244cc14f818107720c645ff830a863322cc310810922660a7c0c0831906f60c2c6cb88d926ae4c6c386437b853e0ee45a788d917fe30ba18cc621021214a4899829f03020ee4459950d0a3a154c247856d0aba427418c86af17310c663058b4f12560c1408e82a10b6e27c4349837b0ff226544ea8319130d1fe63978bc91562312452e437b86f6267c4e78ae313b2081c3fc41818426158c89c951f03021c6c22a8894931b0cec5cf4407880e2ed246cc3eb267d225e15e8896864b53ac6ee41cfaa521c5c45985b72692055ca938d96827700dc46c4109a26610d405bc62108be106445980b70272084c2b191390e320c94020813b021a04248069097039d0c9684d898d229e40340e7c325199902de310845f0832007c05b82ef172a28cc5bb83910676292a05bc45f0832084c2b19139185a073c38c80b7030a060c17793b1199b0db451c8a4a998f257c1934cad9aba1caa617c49f058f17ec6264115858e04541624c2d8ac6074a613c09b13592f265e489ac981735046be4bc9965e131c59b48ff987227dc2638c2a85130a24a2448f5912a0a7a179cfc91fda40fc412903c85df0bbc172cbc905ca23d477842e585ce0b9477f42ef91fe0bbc7c982f31ddd0c5e0a9831692af255c1b34bc985d20b8c1758f3e90db3e0c75d8f1f1fd640ec4369030973714b42e24b719aca471a569c70f12cd27360fb91c6930712cc25a871b17351fe68dc91bb0db2273231dc7f91305105625b84b50c7610524ffc1bd13fe12da562c35703992b064fa84c313d1265e4cb8ac5098e2b024f7c9ef099a130461649ef93f612fc4f749ed96e2350a4e7cbc917a2131c4e7499f933e2b742638ad2897b132425e84cb13d92ee6678819d195d2a9e2918aa6976b06f425c42c3876a0b0a4b8c029037a25c25d6c1f10af51c36219870c973707c42bc4b719a9e27d42608c2892a325445034129825201b257ec1f1025d2bb6019803d1b712b3e0d984d0956b140c2784ab1984e27cc2638c34837b037461741b3837a06cc1004a8f93aa0e2c4cd4a8d81de316252ecad91336285e2638ace94232b64267899a905b20b428046a98e321aa244bc2bb112d1aa638f87250d5126360e9914f2695210e5bb8aa51722081c42191b892a3362456d4939a16228c2487cf9f1de20674743461999c61862167c2cf05c6336a2a8c81b0aa1065e6258201032e03740144903a12202a600a80a891af04349c2484d87260e24500483594fe114c19b8a328ef72ee4585837316011c164878a8e871f2aec2ab8bec82c319442f18160854708344c641d79c5e10ac82441618546075c0b082990bca0a446bb82a90ef6055c568852f0bc10a8e0eb845f053602fc04a816105321cfc2f2864d294646fc29793d1038a055c121838f1471075e0b082990bca075c41a82a3114650240ab852f02ae0b342ea85db0bca1cfc14d801f0c8619342bd8fa9147622c40f781f10f9216bca6c83e9064e1c143d284b712922c2442685eb1ca6186241ac1d7094217542ed85e502c20a6439f829b003e193414882a90ef6055c568852f09420aa43bd81570af607bc19389491a2e3654458477b8a1e394c52941d78bca058414c873f0536075c45180bf02ae167e109827b8a5e15ea0ebc29b23aa02542f281610532075c29781570a1e294c13d83b502f610a41218ab112a2319213dc29b12f64754554820514721dec2f281d70a5e147432680950baa176c39f801f17fe167c24e808911ca1aa4225838f06d609ea16ccbb5065e2fc213dc27b261230dc57d8bf084f729fc229898d1485075e326829b23aa4ccc2ea85db0bca1cfc2bd857303e207cc24884b717fe4c342cf88b1145d058614c81610baa176c22f873f05361934148950519f6337c46b8ab5017e01441548ce1116a386c606830b1999058613d816105320a6c2f282d91c9e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x178c5cc415382a60c82124c5ef00e60922093c71d03e6049c0e28578824f2ef404a82cf04ba049c1828138859f1c740f9916d0af507f62f28d6302c105ee213912a824f03341db83b3012a4a042dc82cf22da1b3c0bd885f0b6a049c1668301194e039c14d81fd0832538c6318c5f18ca097c28741fd83fa1c740f987270bd214bc2e785791742146a653c2cf22da1ece0b08b3e824f0b3c36783b70f66049a167c71d03e615ea093d281076a0edc1d981271472349469b8d19194e0b3c67546e98dd240ec81b86ef20712e662db950d19e617a2325c7290e361c943258b989acf0a6c69acd67142912d62598289096933ce36886c91731172e14285ca99df38bc16f8e0c960f05e40bb8b06900f0bec4034cb9997209bc1368e9699733f541358e9e991b00dc13092108b430b349b682ee86fb184439a837d055d0b9617285a11e792d963178611141d23c6101946c8f4b0bec19140db8b4e256c06d476582b220ca354c6570d01188e0e28bfe8bef241c96285f70c464b0a03cc5af04c200dc17180790f4a08ba060c47d04d600dc255807b01821d943b690af0f5210fc2bf822e8c4716f431186c683832f640e08ab88a271aa428946238bf2188a403c10d044a03e40dd90a48c9f0084009824f11290fc62dc92d887cf10ac1e7413d8b6600c496a410f838a44c200bc01707ce039c09e901d021e0fc4810410f9f0238740188fc707ce039c0248017027a40748b69027085a01ac3ac87450b7623c49a890fd089a408c27b9025021e45648468b650b4a083c07c43e787ce193c810413d9f023f1c70e87b71d7210a42da8049002e201c9e482cd08be11d409e902891e3387400b8fc71f0201040228eb9203a1ede23c80ef19190f9e7e38e1d00923e04018801708460f9c80e85bb0f6e01ac3ac875b0e8a1e8c9a890232676423481592f31d711ede00b83e7203a45b481385bb1c3a108c7c080311f8e03bc75c9015055a1d643a29351211a408a1f3ce1d08463f1c7c080171a6a0f9ca6192df275e52fc07782cd0fe63ae43a287b726864d4480c84a9204609b426f902a8c9f3f1c70e80491f02005c69a864f203a16d421483e727924b7c07782cd1d721edc806464f802e0fc62dd843102410f9e23a846108f240a481188f11d71005e78e8fc71f020f9c00b90231c3a0124677901d0b7610c41f890c71d7203bc233806704de0984815927f1fd10fc621885bb20460fc49af8eb887e3117c2dd8fc700923e04077806704de09848158fe9014f19449a440179c3a005c22f83e71e3a3e04677901d0b7610c4053848b09123ae4815902901de16bc1379494802f0f9c7e38f811a6a38740248cef203a16ec21880a707e23ae400b80ef0c9e40ac2d7826f111210b465c4cef9f8e01247c08f1d0b6a10a495f901480cf0f4c01d821b00f612943b287670eda1d0c3ad87a900cd0f9e8108f811e3a0f9c328902b0b5e3f1c02a8f81202a38745d8c423257d0f9e8108f811e3a3f1c1f3901d202a38740b182e908461a0c92687590b5e1d148159351269e408a1f3cf811e3a00ec2da841b07ce1ff43d58bb099734a4c8134c2788560ab25d8d36f2029240e44689028f6f070c44693ca8ed703bc433932b2a950dfe3b5849b23b5029e24690c680f301e43db876916f60dfc0534835906a2ec46778cf297632e5419d8b76975b1cdc35d40f3841a03ca0c6cfef031a4132590cac5260a0b22562cac503a526fe7e082631fb524866c08cb8916f00dc95793468ad32c644d484c7164114460fd85108a73309c5934193872a064a1a6c9211bf905fe099804682e326fc5d64105916e274203fc1c512e501863a083b31819017619d87350d2a148c31780c904120ec40a4856929a2484c3f487ed0fca1e1441581eb0f3e05c4920807f0a7204141a6805d00c205fa5d6c52908062ec45d684b8937f100c38d87250a5226fa6bbcd3f0e5535a612c82648a1b14347ed4d6587360c2a656d2091959353e25082a9155d32ae7358e7b04c639a2570cae12389323e2d985b520911bf623c94be8be71ccc37e43758b720dd229ad04325be3e3218dc3ad01920c6a271c031191d110e2f9853509c642ac2214be197f2276c2638bf4825300bc0944a0598122ff426389de864b2814192826b1955185e30b8be09a87315c9e44d41816a2ffa69fc60504b105d610781d1026204cc0ba4d31983e14945364abd957a3e5268bd50d2692255a55ecfd129c638c24ffc9ff07262af2678c4130a52105a671cac717ba2bec6074ce1966e12fc5974cdd8c2e4ff2402c8050d11336e2d4861118452ea630b829b1ad10d7e335835f0e551d1e1e8804b0e8d28f65d48a63029a28f20bac1c702ea06ca384c7090d7533468408e67083e422a666cb1b197b2cdc2618b2e989350c418545b18b62446a617c4352a4517062e0812092af01f44ab4c2d8b3a4d2a5dac2711bb92e7e17e895289af135c28d4a5d822229721b1d0b906c52b2651188b0952739241318dfc94bb361ca3982c294ab095c2cb93ec949f1e1c158841f0ef1292e1458d7d2919290614782a88313016c0c44a018e3e1c5c69849ff87122a4a068c0d10b25273e2d988888a9349248a6825b0dc615221b1c3630b4d273630b8d3e933f0aa413248a184c63ab227ac4f5114242d24cac2631ff1251e34a894692e332f44b8498d88ee) (ReplayFast.packedGroup 6 0x3c1448d7683e71e9c42886a8819b200c9c0400f92921e3400740278b660bd447c400f9292009c0fc899f03e64be40078c5118fe03342448c6f12be171a066c0270f664a42007c1f30f66009c44d800f1292009c2dd87b30e5207fc25b80cd0a823262066c00f1292267c64381f9076a16bc06680491762324a007c1f9076a16bc066804903e625244cf908f004e16ec3d9872903fe11fc13780ef25e6003c44492bb0912108c85484b709da35c21dad2f912921ecc0138ca918a603340fc804903e625244cf908f0f66009c1da872903fe0ee4077800f092a12246678d7f096e019c59f82611a462f8c32184d51ae9003e3d980272526276c216800e83e707cc38e8578933f1ecc6b180269137122494841f983f24be467a41f99292009c2dd87b3019a087439481ff0e3a07cc2bd916d215207e4657908f1916316400884b719ce4b5c024930d09d212ac67244e987a601ec9a041f987720ed46868949004e16ec3d980cd03e607e4090929119162a3462c8cd9195e423c22f84891866012496b81cd1772226c2744949804e16ec3d9935e85af0b5c4a48a7692bf31541748c62903316bc92647b3804e1c740f984350af50d9e4cf946b12bd072e24481ca848701240738366804f009c12143e98a060fa2121c78d0f65049e0b18afe804f02540938242803b009c00e81311889099e13394dc89df140c277802110312b8e71d84891c6926563f28b6a8f6b081c64f406981de00b43b1876f1a9201a23c5c42910e50f461e8878a84cf099c136899484cf3dac1338f948e13367c5da8dea8a230aa441e8c5b28ee144439547038e061c22312c04b0c4919fe3da867f15c648425b7c49727a1072e68887ff002600540e543ff809610941ff4b6d810e43d247cc03b119a2dbc47c87a895ff2dbc0048ca0943f117c5d4829b143d05462ce81508c032db457f40db8046036a2e5c6010b95188e0938622984f00cc61349cd87262732353c6a7284121b62dd886c820710940814999824e2662392cd3f23391446392851098cb17f48b14903853622fa43cc1b9024e21e2112c127120506061128180912f089444b4109844a04222a2c545138d18662d6861882a316940a84c018b9e364a5ffc12717fd2ef614d88bf2172187249cc93926852e8626684c118012d9674294bf1d792bfe3518a1c906720cc12c47018bbe1c02525d133053d267e1018205040e25fa45fc5fd189922760f88afe90c71cc45b245d3933e12820c9c39b0325145628b85150ba6104a038cb2f14322c445728b3900e22cca3dfc611165d1a761318ff689bf0c1c0d6928c85673bfc34e84df1ea20acc7a38dd31e0e3cbc0b586fa8d3b137c7a882b31e8e10ac6e944df89be3d541598f471742227489587f30e8a1efc7a5869d08663d249a88f068d3b334c1598f471742137c7aa88631dfe1a6473e82631e26021c6ae826d1e7e1a7485f847725be319427f8f2f194e4dda44ec2b31e8e00fc77f486389be3d541598f4708ee2e845de47bf89be3d541598f4708ee2e8477f94bf1e5e137c7aa82b31e8e11dc5d08eff25be098c52544e3883e4c5c431887289bf0acc7a38ba11dfe374c79784df275e4b7c3f982cd05de0b44857801709c639f43db8f0689c70acc7a38c6506fe3d4c31084931e96138c8be83551e2621dc08c8f4c89c70acc7a3952f216a3c4c43b8f4c89bf3194226c45f0c410ace6e987bf08623d2402584351ea21064797816b1dfe00c415987590eb61d143d184df1eaa22fca6c84e3059a0bbc1688263002e3c4c44e8f07089a3d3226fc4df0f7d202e018822b26aa1e842638d468f7f374c3df8f5110163d54797816b1ba61efc7a8842d18ca34d2405c7bf252212544088d188f7f374c948880b091a39f407784891ea6122c7aa87bf19a616ec6928f4910da12bc85f844908be3bfc45f826f21c6000c78981a124123cfa405c5bb0f7e34947a4886d095231946e98cd31e96548c73e802d01de3bfc40585bb0d921b444f84d25a522117c6e985bb0096108c6928f4b0c4a4d7c73e4d259ba64a442468e7d01de122c7aa8423009634923dfcf2f2522374c2dd8c650bd251742e78f491e0e012c2118d191eaa1efc2468e7d01de3496aa5875b0f464bcc77f47bf9e923d2c2599351095620243df8c029a33374c63285bb0bd2173c7a4842300964a4422f9285091639f43128f4a99d71224898480b90163d52312c07b005a03bc31293ea98cb31940b04ca785a20d5400b4c65994e39f46328f130ca23d54321829105523d2c23985ed0afa3bfa653cc651e260a4404382590b1e17949af4c658ca23d542f78dd30c86319473e8eff04c6213c22f85e5235d31963288f550bde374c321847f04d2213c77f4c5f8b7643525ded4bf1dfd2e862148dd294970bbc1688f132616005a4b1c2d1002d137e78384df086a292a26fc4191e8e2e847a4805509be1d643f98dd30bce179420c803300d6039c07780b71cfa0dfc7a989631dfd137e3a2935126863d2c25484df1cfa3bfc3db8dd2974310cc525cdd31ea23cbc20c865102d63bfc78386830eb21d8c3a287fd14963d1c9d7845f08c2441c7a54a4b88324d3c2188f4b26a23d2242fc0ef085a22223e5c0ef27f11c9e0fb81f1039918968578745009612ac3e583fe876f35f4a8e8a4a8767189426b42cfa0fe398c20f908884bb)) (q (ReplayFast.packedGroup 6 0x1d041a489b52a5244cc54c839515ca08145a380991abe18445ad919923f615645aa45f3869226d42678b5086930a3c1a444f795f20cbc50c44b989ee2b2a1a4c4b9144e082c14d8b5d15ca094c30883890fd246cc435870f0c4e18b45ab84d3148e17cc5af86c1069214945a845f389722b941c48a270416094c3f3886105362d7430891b30e1617cc2a99318948f173c19d832f16be2d142f386a327623a9a366cb930cfa30e21bbc37719f912e614b8a468693036414d8b5d0e6a12e41a483f70d9a2d62523c28f1695290e65c8e7e8f6b1cdc62187b494033a4c4bd49f9995609a41378eea93e33d3c73c826f1df118f67c48f8b0a663e3a196c63d053d0b86170832d05660b7400b432d85be0cb24e3c5af138d278e57982f51e16098473749db8832276a31ec63d0515276e2a08ac0938f16ac7c94381998e0a7a0afc15f02c60e02288c47908ee3a7a007c00f0a21267e0078cf28ecb003c3b24973801e2e6203fc00f00fd17de00785f68a27003c289495f801e35024aec00f19592236007888c82eb003c0ba4951801e29721afc00f06bd25260078bba9287003c56741b3801e06ca2a2c00f0a89235e00788d69227003c54448fb801e30320cbc00f032d23e600789c691cf003c6a948a9801e257244dc00f19f1223e0078c748223003c08841b7801e06da443c00f13e1217e0078a00837f003c0df45ff801e17fa301c00f0c0503de00780f69097003c62546c7801e1b1a376c00f0dd90a9e00782a6907b003c85f4837801e20f235fc00f0d7d20ce00789f8901b003c9c24669801e19a2401c00f2a751f7600794188f7f003c9c547b3801e4e6a335c00f0cd51e3600790c88eb3003c4a1472b801e42ca394c00f0e5508060078200871f277c58d80991585096600781af198a06e462540518b7201449af85e7110e2adc345808726ee0964356828f29090146007822300a231d436580192a760a149b04051801e221c331866100a244fc1ba4051910e1a2c2dc8ab700a2003c9bb88e30d5a07b40fb897308e1014600785b90bca4d2420c88870cc2198c34582cd252a2adc043809526ee096414286ad072a4f14395828f017e117c394838f00a2157484e81ff0a6a15243ac86110f7e131c4d647599c5a411c1f38f908a9330d45f78afb15b10e3e007868b110e2adc9bb86ad010e09641ca85e50cc61984142872b051e02fc2dc929526921ca422f83670e5a4f141b58419059a19d42a4849d08724cd40b881ff193614d44a8838f078e1fa43f687e710d61f8c4308d51230a0ed459a861118691ca6219856d09cb0b94272471da05a40d47c186851c3d195617582b28657003c69d8021065518ce5808099156509f64ef8c091782301c13e8b508b934c6c8ee8a9107164a6a0b7c71f0c6504fe34b816f027e1b020b7c20302dd159e26784c313c513de5368125170d12d60078d6a884b2e7c1d1441d915212d4212841d1c6112d6831842b1c650b9691082a9096909762dd908c82570b9479884f7008604ac12e83ff891a203212ecf0305ca3cc46e180491de200c412e8f3d0b5e3cd42b3841908623ccc9a888090eae1d8c3d5806d07fe08b22b3c2e51e62548c27bce711b863bc412e8f3d25e6097479e8ef104de16bc3d4876d01de43c400384f70832222227bc7a90eda097479e88671e1a3bc413790f1000e16bc01b92bb1e6a11fc07780050f42207c1728f310b76217c4448f3908463ccc2e78b090caa4ba45118a2b09ee138479b42e59b863bc41728f3908563c7c48986fb1e050b9621482e525be0b3495582ee87ff3c7c5238f0285cb097423b8f3c8257097479e812b08be11fc23b8e7125123cc2095c0e705ca370c20c8ef102561c74798412b8ace0b946e18ef100621064073843508623ce4799804b1e06172403587590e8a0ffc9a8812a8acf097479e8ef10b5e0b946e1841901ce39c413793551e0504ae254812b1e690b96172856704ba3cf42dd8ef104de4d7c73842e58ace370c2dd87291e7210b417247299e06039c12e8f3d0e523ccc21194cd1de11ca614d8f1f1e06039c12e8f3d0b9e17a49f68ef1052e1b3c1eb85af270e0bbc18588e68acf097479e8f310b5a159c6e180e727f23c0a38ed4c31e05159e79884291b850b9678f891314290976328825d1e620b9422f856685cb370c21482e51e0509769538e710e3a10c4799825d1b86194404a934f1e6a2a5c312471d8ca2311c79d8dc31e0601249428e7104ba3bc401880ef08fa01ac3ae8769191a22fc78647038d9e0dd212ec4191b861c0c12e84231e651c0e6e1842d1e71097600786510b9e0974a9842e59de216d46e180490c164b7c01282cd0ca23c7c17789130d9e0b922b3c461220e3cd227dc4fb0ace3e8c13790728acf09ac1388fbc89f73a44773826d1d9d052e0078832806b47143f388610fda1f8c3c987e50e66081c1d5856723721b5c57891850a761f74447803507a601ec87586570202335c42590af103e34cc27080cb0b2613ec0a5879f0e8618c447d46f9832a0cd40928bab106d15062a08c29099e2ff22a0c4c70a8118d631a8c0110011aa65088ac28a831314604453987560ec45a544ed9a4215e226ac0450082129a1dcc657020234b21dac7030df10cc619c93f285b3363429c8a9085130c3c49c41ff83fe4c24521833108a507fe16c8a7e83f3) (ReplayFast.packedGroup 6 0x3bbc2dd8f010092552c3ae8769191a13fa0d3c14f1e423bbc32885bb085a108c7948f230cda173c79584d708fa0acc2d984dd09fd053e6e08eef029e39bc3db8f00829f3bbc2268f2d0b6e37040d3864307be11d40a78f1f04be13fe9a48f0a889b11dc6e084291dde37041ef814f1c723c7a0d3c1a709fe39bc22684751e5911360d384771dde370421494be834f0f7c0d38f2d1dde09b422641a7834e115478541a787be3bbc0d3825f089b3c7c0a78dc0834f3bbc01f84ff1cde0f7c23a8f2d08ee17bc6898619089a069a23aceef1b8210a4a5f8dc108523bbc22f846108ea3c9479585fb06fe241c177874c89ff3704077842908f23bbca618f00889b106420d84271e463ca4205c5cf07e305bc1f8414f89fe053c785840b1e4200cc2268f2d2256098c3fe87ab138611dc0d3444d82de113479080330b6a0f943f9814f1e1605bc20594bf25be0b844f1837f0c423cac8578f2109263c9495188770a620464793414f82de102c790803309fe053c45f8f2c8a8f0d5417044ff88523c820a7cf2122561a643fe8e6f0f5611dc0a7440b82de102c434854e88173c04790854d1e163c8401985470bce13fc79682630815151e54d85468a9f3c0479085470a9b1edc73745479dde3cb4790803f0816098c0288f0a829f3bbc7908d2725be098c0a78f0a88173bbc69387a90ff610a489541a785663bbc7908263007e0b8415088990ffa1dbc377867f1cde3bbc790814f1e16098c54f414f85de0b8416680f786aa4ddc043840b0b3a2b94164835711ce00540a780f7034d151609c82b28a3715645d591c48a2b00e4019803f1b3d141628282e91bf514166ed93931b71135e21983f087f703bc2d7934711121ea400392ec87db08341048a12876b54548b7437b8dee2502153c16f053d05068ef879881c312dc070814083d31cc40f4886b076a1aec43f870f236107a6398885710fa07a20eac4f102ae0752148ca5d0031035e14d80d901ae1d6211ecdb51b3e09b46d341fd8b6623341168031193a37420b7c1fd054e176c2f2816f0bc60a6c00f823d15a20a4439f857b0ae607bc0f8855d02c2193485484891226004400a84b70b3a13cc28a42919a622fda11ec5db0bca05bc32885e30536058414c823d1b9a3ca49af8e7913e20a4211ec23d09ad0a4607789b2847b05842f2874f0ca6193414c8291054e176c2ea816f0ca2178c14d801f07da42a42448013047a17ac2d387810cd653dc6b7850f1fe2416211ec29b0c860fec282823d1dc641640778163130225ec1bd8a448a0b3a347c683c301de26044bd837b18b908f62d7857d109e3a747608615115e01249b782550f420d141aa87ad0f8608f475a44d782de55621fdcdb11bce15f4730437b82ae3002153c45f12b505be0b78160854700c4a6d416f8bb6178c2f285d50536007c32686530be642a400a82a3227223ec0b742a3854e23e4282857e82df17940b785e30a36135c2ed85e5054642a400a80130be612243a782910ca6193414c916d0bc619442ea829b003e0fec4aa837b11c206b41778391147237e44dd43fb906609541fd42a382de194c32685db0bc617942ea829b003e1514151851b924214ba151c2a309af178c2f2852e85472a6414d801f0baa17942ed864d0ca615140b78291053245b428e85e30ca244e42bc88fb03da07bca9190a909460044009801505524c3447283fb0a36135c2a68693238e0dac65f81f983fe2aba0b7c5db0bca4d7c0fc851d22da0a64326865305222a642ed85e30ca2175414d801f0946111c15485a7100619ac6b7830702de0bbc0e9826515ce2e541c889a305462baa0b7c29b003e0e7c0b793a887f70c1c1d382ef04ca2bba0fcc2910ca6193414c916d0bb6178c2f286510baa0a6c00f874f0be642a424480130c6a0fec40081570a12255447d872903f244e438a83a3025619bc13286c28a8b449c2a2429380760a4a2a2c54511f20a9c2a785050a8d0a4e46687a90efe1e8440f82f50526155c868462588461892174c2e90ca915fe40d8728890b121454f415f80f622dc680857f25d504460af880d00422b940884af198f231c2346c66705fa1a32081d057209a38b40818f2c83b7076c06d4ae5850609524adca9902c1134e269862c87ab09e41ea895a82bf0a14a3b40bb8176057a18dc0bb06352b3e05d90e88f1302ec3c44ac18176498a559c0bb23dd1e6605d879883d702ec0f5475581761d523cbc0bb0f2d221605d8884909302ec424479f81761e7a54cc5e525212a5ea1283a6890f09dc1e78486951b06fc1d148038b72200c2d344ffa76612d427f4a89a8c61b1c54d45138abe061c10981cc83c3144c0f08ab694ef070c5ff45118a562cea11ec30f05a208f2286c5110a192976302883c948f1ceca2c4a279c5a11fc6d249b59c4252fc6ed4795a7c23eb2316d221053d17ce9498160806b17cc1a489b50c5a2d4426284cf09962d5c5ae8b550e7644e454c829916960e2c01a462d8bce17ce31685e50be518b63168349053d18b65ae8a2716be1cd41a489b5148e2d5c3168b410f2a13345aa47958e822d7c8fd913916b61e5454c4a478692131c4da45f396a20d244da85f3098a2d5a430c84b261917ce2f98b5d05322d2c430838915c921865ae80352522058201acb4b16ba0d244da845f23aa47ec54c8b5b15f6155c04c80348c5b))) (q (q (ReplayFast.packedGroup 6 0x15d410c86dd05aa1f6a224c449094108de18782368f6f2cac4d584cf162d11ce2ba8a9480ef11cc03b401d802a00721e8c21d07a11a962658ba082a31a940a8475780261d5a045c08b15c9135e2e784d6854700fc15145cb8c9a172a32ec4231015154661d8550830715d40c144438cba110a0bac17527750d8e03e836286330b3418c4407929a101a337c97b05ae131c46a45b5819630a22a3c3a50cde20f228ac2b506410de62a382ee85a70b541768eec802f0acc00b82d305c10abe25b87212311086610c85750a2a3a42050c5b5055e02844d889a1134a156430787310c5e0de492f42af9522263c4ce89930c1e1cc415747b399b62cb23ccc61103d11e269a58b208f0314b406f476f82ca000a3acc787155e058c2f447098a52037a11ec23d0e1209bc1358e3c87e70fcc90447578042021c44a475385da0bac77e4337a80634a451b8337150d1b0e20c8ac88caf081c10689908a2b0b5474144f98e82085c270d1670af10b7639d85dd0f1a20820bdc65709f21382048c5150f92377c0168e88805306f40148091096d03ee5eb8ac315f6301a01dce2d04da1f4c70f82dd0ea6370401d80fb1c4205841a540fb810e16bc02186c3290a38ac0ca8b670dde03ec07f8e2f0f8a383201dce2d0fa609b470f82dd0ea6370401d94d90f521fec033817b1c42010c361844e8ea71f4c716826d1c3e1d3e043937112be332216ec2cd01ee383416e874da6ce000a0b0c45f1c42058423b8e2c82c30584310473f841a1a6a394d2530123024410046d391361b4a388c6a31679159e5f08567182e13144f346c3892e2db22a2c6c30a891bde39b873516251a6e399888315d11a4ea8a87fe8d1f2c6c2648b268cff40ec81b903305263e0a336cd1d04c918a603e915b010e06bc0dc8629005220a4141872a8cd311c43454447888e30820f9c1f31199195632a939e85fb0bf4333868e8c6b28b42cc86351456015c4a1448584de121232fc6cf086a16341f846558ffa1d8c61346538b9e18d2327c5cf0ae512d625a8a9a8b6b026c04e8a908a6b008432782c889d716dc2b9448d8bce02da204c1391a56000a1ffc6c30272000a1ecc47909d5019e714806707b2548c1ec80671f1a410c2da842907fe3f2c2049059153a19a2204c16f208610a403385d120a2341c9fc887301ce1fcc3a290af26a2194c8258be1261a545499943ffa08610a403383ff20b219442e88d071b210ffe821842908ee36421ecc0671f1a037c82c85af08323f2c32a90510812306c1ff848d01ce34741ec93548813037c20c90430a6a0f642048d908a6b410c32a905101be0aa4147840901be416420c80671f1a364429a826d0cbd19567e580df20b210640338f8d0caa410c2358d910cd3530c29a83d904da039c32fc2cd206a4dc407b88ac8cab3f2c02480671f1a037c82c85af083200c4218904b08ca4d4441288091fe61d5c3b187ab010e4c5c03592ef04f2039c1368d0b054e52141cb90348ca74144254909d1a0a194a2e8c493220d019e7e5816f0ba23e34760875301de1edc8218067269e41642d783fb08fe137420c84231fe6412c15485cf051e15cc4d584891021019e7608f8d0f6e410c07780490ba2414468184a500ce1d9c3b680030eb61ea4aa592ef083216cc2e0905a8ba33e3476087530ba2098432893491fe5194e90b8ff28c7733a400183c302ca1994710463588664fb20ddccef1bb506c60d881bb0401186601f8aec807b00f401d93d68b2f165c2c785728c2b158440245fba26e1eca2f9c83d0f6615ca2f5c10320b117a64fc8cab1dfa098478845e5950e304403289fa8bc700ec86d806c839b33140e6454b92da152a03ac07520ad176e72d84ab1ca901d6796807520c117561318d128b0709bc1fd457585d6258a184c9ff19fd037e3058651254a447ca8a80df2486113c93082150e32154c24a849b0aba10dca5885d913d622cc54d8517177e13cc08c8a970612403442140dfa54a545488f86510b6e4d2430e921b0bf615d424a855d053e15f484e80df0bce07dc0f881fb123e2a6c2bd80b70e320e8c65985168aeb19442db861d2692447c2ba857f83e215f637f829e8ae705bc2f444ff89fe548c21a85bb21aa113a2a7cfcd20ba3e3ca708e2a89ff13fc2dd90d52a4610d40219395267d1536535863b14ea13044c544ffaa4610d402185bb09fe153488f90c127ca0a9c44a87210e220e8c44b83068a9b548c21a8b6f272913fea918435260a545405443ff80860ffa23ec953151911d64bd88d5099e294a196c0ad010e020c196444d8b76523c8c585e8874b1b9441e425f8152430444a42378f5a1f0c2c1920a834f251c524869b1505053e1d293ef0dce063c8cf4107926e249a03bc5af04de22da03ad05d05263e42001c0031cde053c790807504ba3c9203ac14f1e4216ec0018e6f00ea3cac9538c2f26be3cb46e08f2908623c8c25585e70dde0acc69e92951e2a3c9c0838533046d01d60a78f210b76000c86a8e6e800737040a78f210b7603bc65b81a71e5a11fc12f8f251dde16bc137816f07f64bcc26e80031e02106421684230f421ea478593871e523c8c3e1876d0406173c8788b0907e217a403b8075056621b43688789095e19ac0a386691e2a0b8432f425f834e3cb4777802d0b5e09bc46541a7834e1944077814f1e424d3c79284670ca2) (ReplayFast.packedGroup 6 0x144c2af839f0156208a02fc0cf14fa0a5c5f78733181230c42908149019a047410583c70fd21e148c8805f297a051400e83610e761f9c3dc87ed0f2625844b282cd166e188466e8555071240e461a811f15b244a4289411f871204741058559139a025c08f86e1118a08fc3a187a103f9051614b8bef181229f461c8145264230c20a2ca7d18720a5c5f787330416033c60483c70fd221ac0ab94231765033e0678115852e2fba067c3bb0c6d01fe06c821500fe540204fc13912de000a00ec297019e083c05a809f030e15840e88c4106922cdc53e8bef0416162c12987e50f7a04545e6839f299200740998c29037a111415741158fca1ef43f688150fd21f3410780b5030e15840e8836b188204741a4827914fa0f7430a917f249245f45c982a1185213c45148439066a0bdc8e487ff095a09846048423083636a2067c09f166e29f45f7820b069209e456c82530fca1f5c8e18bcd019e0aa42ae917c819f027c1a48b3715b22fbc53e820b04a61f943eb91c3179a064437387e90fa24c6c3448c9705422ecc7be8d2f1871027e08a8c3515b205e45f78b37070e0d2453e820b076225842a482531002155c04f87ed0fca46e43c987bd04d206948e4811f09d2051406781ea822b30d459b8bef041e02d42b1811503b22f34474914f07ba04741b58a4714fa082c12987e50f7a1fa43e68b93066a1ccc1a48c3928561b343a883e11a1e0be438781e304c609fa0ecca7d04160d241b7921f0fae1f948c741158ac602d41078c35166e2fbc1a4804d108e447408a8c2929a62f3208ac0b512b2128c26a845d0c36181c1ee811503b1208e3928cb08c6f18dc4a547ff8aba16d6294844e81e72fbc2a480f323f616d204dc09b0ffd18de53e8349052e2fbc59b833b066a30e45c9863710462b6231bca7d066a2e4c19d8c39041618dc5e6836f0482094c3f287d7069e0a845554823852e2fbc55582a1056a2b845e6480b8bba0f52403c7332a5914ee400853b0a6646e2065cb0b163228f44d48b1f0196164a3fbcd9d1b5e36dc1498d9e8f97368c6fb82611bb11e565b3890501fe385a208c4290821161603d843f087a1614299823b1be51a965288ae1149913ce5d29515227252b49c887270a5e1c6427984b729390e3e352856681f70e3c07d464f8b7610c432746f98a0a0ba43ca82ed1dea107c77944b9827223ac00143618f7e2fdc2f38361183e12e4536436182de30741b08b87164e44c48998553072a0a345e2862d90c600d225cc7cb02de1efc5fb89e5183a131c609817118322f7c19d867f07ee18b21b0c36102de30721b0c7cb13ca2c9c3df8bf7098e304c0b88c190fee2b2c16c838d09722f7c37c8361183d1be6a928a6d0aa61be21b0cacb06c229b225cc2cd0f7e2fdc4948c1f027229b425c833900051fde32187bf17ee0b345cd8a6d183e202c310868b24ba0ce483047cb8fee307c14d8c1d069218bc536829717be082c19d87cb193d1fde3df85e717ed1efe3fb87bf13c91fde43a8bdf0fee0e2459347f782de30741a4862f10ea2f7c536820b22ee1f2e3f588590e72202c32447bf82de21ba396c6450dd622122a2d3cf0a891a7634e9060896b05bc25a470d82c610640b785e708663b4402592bf249e16bc76e8a9b1db51b8e31095048dbf055c36f83270a5e07bc5d146df8d4614ba33fc20b105a327a312c6250c8623b426388ff0c970cec5f2462593ee261c19d89d48b332f741c58ac68b2b49d42678d12865f133c26189d3130a0cbc4e044f591c20c2a233c4670c49104623c87ca870b1b7c371801886db05dc36c8ace868f1b7413788a0858f245448842c59b2e0b120e6c34b1bb5062e16688d2822b0e9c9d4932d194901360e6804d022a0a5c1cf4115809a0a6c2db921b039a0b1c459862112060a5c1d3889f041e02d408a849507d6201c5624115816a158c24f404d8c960a6c2db921b0bce0a3c0e68c4d068e22cc3108903009a345c5de922503da07dc8c3811529720a5c446815709ea0e4409588350cfd0136325829b0b6e486c2f3828f039a0b1c89a88b30c42182c1c288870e5a0854423829706da037c38484350ada076424f818b01662cf402643858e320a6c32581cd189a0d1c31080df28b2460409c849b05de16621a3c5f90b3a1e3490641cd839a10441bf83470e3246021a3c29b058e10440e6837f0c4202d42db864b226a02cc05685e7051e0a5c1d1917d06d616543058887143a1cb4026c09505360d1c1a4854903fe18bc02689670406114a026c3490c5e259c0268bec868f0a6c554854915760e144b341cd8822461ca58829b0c4216546268903052e0d1c10787bf108e158c0e64347a30e0e8c1a382fb05762fa410a80f888230a6c25a8411230e52c40ba82cd01be16662db8903053654348c389570c42117c163841901ce10cc21a82970e2a1fdc96f8e3120d21c3462b89ce88230a6c31080b501664cfc14d84b4881f103c2088599104513ae2e784ea9073304419d8bda90530a5c51c4825931a36a231bc39912550b4e16382d285c30f2414f42d3896618dc626401785c2005c17582d290432a043088a1a901b2a1c3088a208f67337440645a98b521eca406cb37101733743078b2690130a3401a4805931625dc4be886312f120068e2883923091ffe2ac9411071647423edc5e71ac51f162638be485ab)) (q (ReplayFast.packedGroup 6 0x53643d4876110324b047ec409382de1b3c2dc8093051a1d04301868681274aac061865f096a018436785b90a5203d404980af0ac612743438ab718d61172049c5b90d9e018425a865f018614a407a80a10d56030c16680930832197c0b784d70142018422f86cf0b72050c34393c50cde051667692df05e5050e2dc86cf00c212d43c7865f018614a407a808909222adc22e9249074611c207ac4a7094215742b78687156e117439493c502b1024e25a80610cbe024c02884a08127024c3c7865f02de135c25a806109ca129a06bc03d1de502869558061096a030c21a85d90142129c36785b90d0e2adc61d8661298e15b406b40a18186176414d84d700c21b3c2dc80b5016603d414782970d0e16742d2936117fe19a421281f50311018603080c280ff16e43344061896a10d41b080a10a16050c04480610a5201fc21980bf260a0a9c44992e7244211620a1c4b5086a0d84050850b02de018403f84330d9e16e44c180bf042613b434393c50cde337a050c06100fe0284153412382c6178a08fc9ef0a9a12fc266833b13a50286050856d0bb212d40308361086610d436785b9023e188c334411fa4425414769891d12e219b442085c9141a143c22b93c503b5028625a816f00c201fc1b08433086a1b3c2dc868b0d0e02849e2922127a219bca8240a180c201fc153406180fe0d84219843508321b3c2dc91310bee01841469133252a1a2c69e836b07360c041ca93d1059a0284a82850d277e2094024811f02c63054386411f9cee39b43d78e7480c31934030407f852e013414d8361086610d436785b90bb20a3c08f950519be33ec2b68123244e150c345868718760144301807f084a11c2091c53d2229047e36785b9022b07fc079cd3d0ad5033e0b18024815715c4033403b81e612d471680ab019e545488f816f007637bc6ed80670b72047c408844f022a193c94a829f0a3e388c71382790832550208fc489253a0ffc7128da5059a171a08ac8110c9e2292079c4b501e638b4513847b08ee38ac94e8e2081e712d40678b270077376c01d8c04819f05bc25a8e2d09ae388c06780f3083210d471084771bde376c4da8d1b0fa612a425590bd1c4903ce067816f09ae12d47168bc71c42388c20d883a819f05bc38184b51c5a10d405540c387e21b3c2c640ab9bb6030c6d2826f08be26d420c80aa8187388422f84b51bb60d2c06182cd2555030e01d8a9e815712d47108da51c5a02ac34c8dda8157109c20d80670816388a04dc09b0e7a44e40558097003902ae04d801d189e0d842648b9b13bd026e00e809b22660e5405589ad139644c42a98863101102ae06180ab013644cc1ca80cf013203cc4948bc081e7007405583bb08a6080c06786110e62222c8cc40cf92522c6a061c4cf003902ae49486a88137026c0558929158502ae508809b803a0eec229809b11d60494055409b8136179c35440ab95de13346af83611722131c04fd1fb1711026e1dd8453040644cc1b58139003a026c4d686110bce277c04f8621017e0b6473d409f803a1cc44ed913123f6154ca2289f28137007426683610bce026c04ec4cf1635026e00e8d5f0a82133c8fd8c06812f13341b0401d8136179c04e8bef14fa025c56c801d13ea2cdc04c8c0900ca282c3f68777099603cc1b0409d94fa02ac59b809715b22e4c1c6809b003a27d404c820514fa25bc04f809d17de0a3401a85e70192302403286910ee61dc43c280c30356068c2a981dd26f214740b6409d866a29f204dca7d012e2b6459b8393187200744fa80990b1602745f7854914160cec3f487ed10d61e4c0678bcd0136019408a8c09100e146c0d58c3106c2154c924917d09ce112c380409b803a27d45f78a0b0fda1ddc04b8ad90132081434880f303be026c1b0411594fa2cdc04e801d13ea2fbc50587e910d630e419d806502ca30244038c310a52019a067c01d13ea2fbc50587ed0eee1e4c04b8ad9013215241c9820502ee24640d1836101e647ec0ad831d1851027604e8a7d0157025c56c8b37072600744fa8099040a44cc1ca828d179a00d40bb86d92386032418d87df0f261ddc0d1815b0d21027604b86cd0d1604e44b782b2812f025c00e8a7d013a2e6c61c80ab18622fbc19d801d0e6627d4066c8cf0fd221ac40340ab8a5205c4a8a89ec813b007404b829f003a27d42a08c0909960d848fd8c350dae025c5f78a7d174a30e419d95150a5e44e438d8213041a038c910840d27da48a41008bcd02e60dcca4d87e50fae0a741a94097989e2cdc53e8361051a337400e89f5006a03241d8809d042208243a08c6d099615e42bd92271812154c28e852d186a14a461c8c310e5e0524902887d110221fc415886b102607ac3dd9241066214dc243401d852e2cdc31b8bef14fa082c04b805f003a0d849308c3904a615543f48c351056157c91385b50e2e30c4a3390a0812f033c08a8a7d012e30c456c820300be2cdc1c383bf0fd221ac93088071871025e56c805f003a16d493081710aa61594614838b14fa080c00e836118722d0c3f68793012e1f943de87e90fa20d24318873312ca472411f80ab179a0dc41bb8ae111e22b040918142815730e453e868905423df40ab8bb280bf05141d480cf14fa0a5c5f78733181230c42908149019a017c4b7811d003a0d84105834904f22cdc2aa8c3503ca) (q (ReplayFast.packedGroup 6 0x198428b807300ae06dc9ca4073923e046c90e80b1008d00a6039802900fa008c0b780bb005616e41ba868b0cd210dc12c8bfe80e700a4021955b017616e4334895f00560ed43554029805201cc8b580bb00fd01ce01484b5028602ec03981570106541476989710a1e0e4c132922f23ba2aa2041c02900e6055c25a8143017600ac33a8a6d0106019c383803b15ee2c3459681690171020e0148143017616e407988a280e7050c01480bb005612d4039808301ea22bc11e816b14da3b4c4b8922f23ba2132041c707019501ce25a80bb0056038413280f0805300ac88f80bb0b7234f4011816f017600ac2dc8375252a1a1c55b84b50cc200a4039946512d501ce05d84b50052129c2a985b900fa2adc6b786870cc6008c0158073010622bc2e982651a960a3c12d95150e660e0c4bd836502e62b32041c0f500e702ec0b78375096a106455b845f004600ac3838b6500761c74077896b2a2a540454740298b7202ec34386630d160c0c0b78375096a106401583eb005200ec38383b5026e042c1b287151f0640e41fd8eba805316e401580bb00fa193c03084b5156e008c09180f5051e35a2011c0bb005616e400980210052028c21b955b1a7a1a2c01195152949008e05d814300e616e40118d3d156e35bc014802b00c205642c680830246034ca6340838046021c042808308f9028e05d816f06e901ce0b780bb06ea00ac88f803b00ce00a40118021002602ec2dc8675086e1a4c9ab800300c234f43458ab702ca352c6b794a50e66069c1b583c10fd221ac35d8a7e805302ec32785cf096a00a405180130b7201cc2b984030286008401580ad0156101c1534029817616e42e7857300e6100c01184410b4e199c6b78159028612d432780130042006c01580ad01ba11244518ed30a1612bc2288565042600a206ec0871afa0a9a056c0dd24863a04a634073817616e4015807301a6008c010801b298e113c4dc8085011202b42a8856481871a5c3da40a399f60224a824073817605bc2e7801b0a4e055c0a184b50b7215cc327802b0cde00ec0618145083201cc0a68091026a1c1c5b280ef01461d9c3ad806b00923f245378fce826b008400983010f824e5409a414d80421a84a28414588be1b8c0448cfa828700ac88f41238056447c0b7829f244202ec2dc80f30cdd03d605d802b01ea447c50640f581e203d405d85b92266085c146839501e6252207ac0bb01e903c60b780bb005616e4091828f01e20a3428793c507aa0a2c44e8380824705bc0158a8501760a5c07ac50f017616e407940f1851a2832070caaf0197019ca828b28817705bc0158723017600ac06585c50271032e2eb801f03ce02ec447802b0b8a032a05dc0bb0bae00ac0918223111e03d40f380f1052e0382091c02b0e4600ac88f8123017600ac2e283a707220b1a091c01f0bae00ac0f3812f223e15fa065c6c505fe0c8c2dc85d706020d8c2f385c1003e079c25a86ab04ca44cc548801f0bae179c362802b054e15f438a8d7d0c7207eca41878d0a3210741c280ca81eb00ac2eb86cb0d8a1b4c142809b053d03c62eb86c50d9600ac36985cb00a247a2070c3a7072204e416340bb81c20dac2eb85e7096a1b14365802b0b721c8c88f85c5025e204400f81ed024602ec07883a105fa254a078c8110aa61714391911f06ce007c33a81e70bfe05142ae80f101ea050a0a2ca6d178e3b4a0a1c97f099e296205dc01f0d8a1b2c01586d30b96091405d4123a80a014421240f58d361e0a078ca650d362942070c07d226603c42eb85e70d8a1b2c01585b90e4604bc0f788d101ea1604533898b03ce13142ff8a75048a038207ac8110aa604bc0f887230b8a0d9c33a80f512ea260419784c914da47ec4bf898907161a6a07ac4cf098e0ca452f81e7048a17fc25b40f1a266179c0158067007610b439185c514ce260426384cd01de297c53691fb147d030e03380c3000503ae01580cf8006019c01d80c382ca23b205dc01f054e0e741428251100502e634b80a1975a21c464f40938d2a1ed2030d29503c100ae955802b060202840b784d701264884525403d800e028a015d2ab059a16e403080a1003e05bc26b80c30126048c33086670b3a4e7491084a908321e3c32f84b508be1b3c238836b0056129c25080470aa615b422283b30ac625740ad8395017205b401e89ad0eb2201201ec0ef1d3600f4158875925be00942d68e8e807b03ac07880ef152200f458383af017605040a68a1a817316e436780610142007c25a816f09ae197c06180932556048c0158661094e15b4238939d12ba106422f803b155e2d9407789ac8057018432f80c30b721b3c050816f09ae024c910801f02464aac2388c3f017200ac02882cd0cce12a420c84b508be0a9c8988491028a05b406780f516f2050c6a6416d82da4b7c6ea8de1051237620b6cdf11c820a2470840f5819e2de46a680f504c60d32067d2df18fa44ac2d687f3019e1d1477b8ef481734e7405c415b82de135c049922101420a7a091c4470e0100f601e94bb0c32048c89585ad0fe61eb40ad87c7019f3d7c067415b9dd228c477a41239bd63ec47b0815b1df900f601e8e490ce23d140918faa807b05b46f88dc51bbe390401e846329b105b60a18f5d1de63e940adca3126ca4ada0a1c2a30b5e03d40b1834d1e0a3d0432e85d481eb) (ReplayFast.packedGroup 6 0x30e07a89e105360a3c60888f30186502425f8c0301ba2f0ca878b2281bb036414d8c110c1e28bc529828f14d2082ca1b82b502a64f7c20a8389055248ac3448c0e818728bc529828f11e60a6c608873314d2082c0618599158e0f143f687e50fc603f45e182b527be184429d8c0f0aba1b9c0c780dc81fb1f5c8e18b22818728bc14788f30536304410a80b50ac6030c9ef950f178503d607a8389164503d653480f52812039c399820b145e294c1e287e50fae05bc91191fb181e1b5c07e913922761c6438d94611786465c0be823f1566331c06488f281fb303c399820b078a1f941d58ac719c605e42ab80e9160605743aa40f5899a05bc41c40f194a60b5c262897a816f0c141838cc50745028e328805b8b7e016c8548015175e03c462380a3269e44c4a31921b116602dc07a854b22fa4a345a782c881eb016c623913101464d3c14f909d13b603ea05bca9b0d8e2042051c621092a543445985bf2436518c02d9285269e2ebc8548011002a13ca02dc01f0c420fac24a849901fa037c3c08213085e2a6c05b80a327221c9c02d8c448147028c07a40fd8c4212542df934928c60fac3c09131153602dc1d383a301ea0aec47a40f581e62ebc07840f3886a037a078c6510c42125407980f112e6113a078c0f300460c1c07889b70c4212549a7909d2a3503ce31084950b7e4d2490d8023060e013489893a9091903c60758baf01d645b406f40eb8046005a069c5b303e500e601c935280e73b4c0698bd300e60a6c536820b17f245dc3f287bd01ce531c6c59501018a2d344e2828104fe46cc024823f290e53e458b407385363b4c0698bd314da082c5fc80eb0a3a08546c59501025e271403991b281d73b4c0698bd314da0afc5d38b1729620f5ca048c0481a752c48c38215298e362ca8080d310c222c40758a4f0446052c41b8d5d074a165a075c29b164a2cda070cd99085606ea06ec7250d11033e127895c819708fc13a40c38732453a060c76512b902ee39c86f7162902e601185b081631a8c0119246815b249c083893281574cfc09c409b852e026a03bc19500ed028e17d932c814316ec2b940938b5e08ba042c04d016d01fe35c816b068101ce14d883b0b52149450f8a6c80ab295441b4053aa0a328c2db865107f21c4a028c85f0b7a2a22027d293092a122c24c845f00a245b4282908f00aa013c02985b3045a1ea422a807f1c020984039407fa11e16cc11687a90eda1e84857807f010a0984703819d025a4e247018ab51bed021645b84a5033a381c68284c7010705bc59b407f9b9e36f468285f5095243cc0308dca80e739646408dc880c310bc1f44053885e4a4c24a848b08be39941598e5b033a04b403d813b1cbe09842818e0b137a103c63280130fe1013e02a9293093245b48478051092a122c22f804f1cca0acc2ed8e5b033a057c13084551c15013e949849922da423c28280550b6608b43d090af00a21254245845f00c201cc03d804f1b9e372c6e3853309b5013e03d83d30b6608b43d4877f0f4242bc3d6821b01fa01fc7158c7b1ca23974255810121a207cc221843f0e86013c0cc86b50d6e17c40298ace80ff16cc0ce812d16ce236c3ca8e4d001209ac13084ab1c6e380c45d82790b0901ce72c8dc90526395a030d293093245b428280550b66014424a848b08be01cc72c8dc9033a4e240308e1480e7423c28285b3045a1e8485787ad00f601fc0418073000636ec25580c1262e28c4682812b04f20c3c6de88bb1b7d020e85787ad1c5637d42558a31087a0c3c29881191c3101fe7288dc7033a04ec9c4826b04c2384c7198dff06aa2242039c07b211e14142d9822d0f5220fc0ce813b271201cc08c85310ab501ce28283070f9612ac1728b8880ab4a4c24c916d211e141402884950916378c6dc8de900f606740968de5086a54840088a2b1bc2378c1e98dd5043a015497f80ff1bb2018608c917d112101468b69293093212542458051176e26f2028d293093236dc6cf85b31b4a0bac847822d0f4e21443d090af092a36cc3fb8d9d091636b422f801107d628ac6d584ab1a0a368402886b1289e12cc36f84df1711014617585b310621a046d18589023214c421d402fa52615ea014c6070dfd008e2dc80bb028604540a180a300e600a401185b9017600ac33a8067007600bc0ab868b0602000c0b2807f01061a1c0288060810702ec2dc802f0056020c0fa92950d0e198428b40838cea02ec0398143005e055c0158067007600a434583010006059403f80830145018603081510c9e011a041c5b90bb2109203fc8b91182231c06188bc805f00ec01580670286028c20c8073005202ec2dc836b02de19d41d382cd0602000c0b2802f150e2824540809314b100be33a806702ca00bc03f836701ce4a54037875f0eb61df43d1808303d253649728f8a810752bc52d407f810601fc4b381e914b501fe03f86111425020e387870b010602843cc8a128107296c40683e280ff20344108695014101ce05d816f06ea00a42dc80bb02de03cc61d92950d161a1c180839b073201cc327807f243a048c075407f8b7200ac05d8c3b005203cc94a86870d160c041cd839900e6193c25a81ff00ce00ec00181652a2a29b450f810280e702ec2dc868d004605bc015807300fe52c40e4844e80ff02ec0b7802b243a19bc0674073886e))))) (q (q (q (ReplayFast.packedGroup 6 0x1c203bc215263215e40ff871928be32ea038c5530ac6243456f8a7b17da082c8d940638c260d82026c063009a01c403d807706c24ac4a8286a117fd01de9218719223e019c10a812f009a0d2413c829b003a18bc4af95152962461c03b8d45103a358c1f586bf00fa352a03dd11f089e019c10a812f06920a6c00e862f1622286459c935b0416148ca788b330f66055c0b895150aba2be45978a91166a051c0684071809a018c1a48279053614748b6829700f65404a828077199a0d849308529094e1574038407b8c46257c66f836080ef353ca82836080c7008c001829b003a0a5c026807700f6022c2278c5f00c5022e026829b003a30bc031c5b10116184459880628117184c26490471f222404830407d8c22259a03dc297009a01dc001829b003a08545888a1904161ce45b587e90f0a20ac435807b0a3a30bc03e8b3900e649842eb8b33199a2c6c0a491910fba13243df8429084602cc05a90491f0a468c27e8711155a034a03ed52d014a2ccc0ab8af880f7286410a812f00ce113c59c8c5f0a4a18ea03bc3490536007431780e72a02531c0628077155e33345888a1919c24984105873916d62ce4a7887e90fca271c43587bd2a5a09fc5998529129e438c1e1404d842a0a6c02685b70c3a25cc097859680ef0314317823f011609fc0d683790f7a28cc4ca8b7680e7008c288404f8c2200de0b7801c800f37740038e31006e38f423b804f1c3d00de0038e310ca2387c01b804f08c2174471a404f80f6001c71882eb069500de0038e311b4e11e422a8325153d001e2dd8091006e38f432880a301e6387c00394b1004623440278723105100de0118e3f006e02442dd916f1b4e09bc0118e3f0256216c17a807d0f5100de0488da704de11fc2d7860b006e01cc095885b05ea1ea495d807715c501ce0398e1e81234a249538e3d004638fc24b86ef1c7501f6305812b1b4e11fc2e38e3500ee38ec03cc48906c101de11e8c811b4d01ce6ee8073008a01dc01180aa80ef45b49ca4073808a16ec03c8c5f07ea01cc6d380771c6901ee0118e3e80f316ec62f83f51b4e171c71a4073859a0b448528e0e80df418416f901280d31b741a3823080730824528402d8436087c1394007a962461c0038903009a0a6c2db802311a21d242db85d70c3a255c2ce8d96800f0b340348007005a52c48c38175021500b611e80b9007210a4035802d1f5501ae136826b1db500e611e80e70072538c65c4039847a039c9df802d00d63d82016c23d04e2290c1218e88800f01a4a58918702ea039c166807300fa001c08580b9005a4efc6ef8d9f07b200e403d8dd71482378a016c02d1b6a1bf4724402d8122024c3d487fb225616bc6d4847f257601e4721828f055237f2003c07d00d201cc07382cd005a00c411394970f52001c02480230ec21fec185806f02d603541fd912b1d3a45b474c40d59fc23a7c7ef85b3080245b47ed402d80d201cca58918702ea039c0168f61004603fc05c93bf00d74fe47d5402da962461c0ba802d1cfe008c12180ff1d1100b603480732962461c0ba80e7005a0404024824300d61dac147875d0ed2342406a810b804603fa080c0230de23d8a06acfa705523daa03ec06900e652c48c381751522039c166807d0342066c2a7800301f203547c880230de23e4a07ccddb1c5a289ca5d85c71c42389424492b081ab0feca7a8fce80fb36947428e9529c23b12039d4b1230e05d4548950105362cdc261913307162c3a034c2cd00d2008c1858305021a0a5c8c380e700fa0854a8094c701f2035402280b912e201cc430852710ca10640ab850f1b1d01ce4a08cc11a862af2034c265052e0a3c01182a906160c1408680690bba179c6b9812100e501a613294b1230e05d4034935704a901a613282a9052e1c1c8c394b1053601f4471851500d223542ef8d5905ae085425f80f911460fac2e940ff91be0c2a031c063208d01a614d88d514a6130ca8082d680c7039c71693f91f9d018655f83d680b737740308f9d00c63e843288f8302d610b402d804d052e294439180c280c7018c0348d63025501a60308f9d00c637740b2842d14c1018e20c843100c63e7c62f8f970c1601847ce8ddd1d0e03fc24481cb0cda4ac47cd812b0202008c0b28fa300d2209c0bd40ff9f2e119c7cc40638dde008c7d1406180c230bc7434061a52645b404a8ddd00c21254085406180563e8c7d0806109121bbc7cf406180563e8c7d085ab22da04ac2dd84351bba00b404a8f9900c20f4c03d85ed1f36018c2b9864f0b863d6c7af821d0f35018e0158fa30d62018c7c140619f423e642f68e8701fe34cc254806111f903fe08d8e871f3201ec08e802d101e045407f8f7900560c2c0ea411b80923d6a08acf9907a61d2c10e8f5a8217243c0e9812b1f06058c503410782920502081c0410c5103f61aa811081eb0b349b340dd8b7610d41f990a9107a004c2cb825a81870eac52980c306761cdc06e898101fa29341b986d9114e1f943eb8103144a055c07a8a6305421a543529101069e2b045018a65047e189c9138719198d040e529816f14ce18bc3cf869502ae298a07eca2f14a650dc15a80f586420c8c0f7871904f5037619d8a2f14a60a6c1478a6711e618bc06e8a4d286e4f7c6b3838923665314a3087170b3d037619d829b14ce0a3c479950f27bd) (ReplayFast.packedGroup 6 0x4e3a0b7c16f1999069e0b781a6805305bc014404d82de013208fc16f023d08560b78214853f05bc3d9429d82de16a20fec16f03f907ce0b781f283db05bc0f6429b82de32f214cc16f066d0a5e0b78cda83c305bc0f0429382de0cb20eec16f03b9074e0b781d2852305bc226428f82de134a0dec16f037906ae0b781aa834b05bc0d241a382de068a06cc16f01b106660b78198832305bc0c8428982de0a92140c16f12a106260b78188830f05bc0c3417d82de05f20bdc16f02f505d60b7817484ff05bc30b427d82de235213dc16f11a109b60b7948e826f05bc09b426b82de2f42134c16f17cd02ce0b780b2812705bc049426182de2fca12fc16f16c102460b7809084bb05bc61e420b82de2b720e6c16f184503b607692028203182408040c78192031c9d0401d82de083c00e41a181de2bea0a8c2e90ea63ef2082c155020904560a8811506e6046a0b2c06b1d1105861aa82fb073d05060338165007503e65ff80af0341014602880de80f31acc396404585ea000a01dc1611c42028c0a0803b02c2388462f807902c2388402281cd1bb6028c7168da50b8e03e4712841909120fba0e6c2cd265a06ea07ccda502c238840518c0501f201e6717807902c238840518e2d092e04ec378800680f336940e681611c42028c7168ddb0a0a171c03c8e24839b058471080a31c5a1194513825d1c4905860b08e2d254a082c166845f0399082e0b0820b1c5905066ab814082c3058471586ef028105860b0860b04c23894235825f0076376c7028e2f11321ff43d590dd000e1d3c3e98a9e84bf0f7c12f426182c20f7caab825e82c30f7c6ed81611c4200ec282834a84bf182c66a8e211bb6301454f4141807638ba014c0e3213a10140a080290bbe063e08082c1031d096621585e084a705bc0a040b98f8a02e204dc2990135030e1dd80c28177190c05d424f867619fa042c651010900e61068038848b168400b41d982de076209fc333027d06060c0818e8377366c0dd410b8c66042a025c04b1761090e7c48d051ecd082e0af812d01fa06de328843305a5057e104812c81fb194407e81b7032103f63c0865111662da4121820b0c42117ca868419025a04e40428545074e0f2c1e4913101fa057c247824506ae093c0c481dd0672278c676424f909633c2122c65111662da41218139002e082a121c651025a267c328820b0c4204b428e82430ca2182c0c481dd189e332c05c424384161944310812d0a3a062400e8529189e131c61294a917c9082e3288577024506762638b8881b3067410580d9003908c62b6849f25490826328897283c71cd4324412d8046194406f911f025a082452b8b4903c617f457e86fe81c315d4070847284471944459421f9afa075210ec8dd05d23be2104c6510e9101463288050840f0ce410341a7834e2c6a097c12f040106fe33e81e881fb03f400b405b80b63e520d9c3b101921e5a082c1bf02b9040e081882508fe3922062c0d301722004062408d8a7e32d4992859d0a0e168c04681b326ad040e23c882481af186415180d681b308240ce84bf01b101360268104816f013408140a3809a028a00fc01f016d03c602680f0823f013408f4215809a1232107c04d0c49082e02684bc841301341c740fb809a03ea103c04d097107f6026866e83e7013417041ef803e151a0f6c04d0f6d079e026865683cb01346c141e3803e0b720f0c04d08e9077e00f83a483bb013447641db809a097a0ecc04d0af9075602682a683a701342f240e5809a03920e8c01f0521072e0268a00837b01341c041b7809a276a0d5c04d0a99069e026827c834b013419541a3809a1aa20d0c01f1989067e00f8700833b01342b3419b803e1b920ccc04d0ad1065e026878883230134502418f803e35ba0c4c04d11fd061e0268bc882fb01344f7417b809a265a0bac04d156102a602680a882e70134492416d803e065a0b4c01f12a5057e0268d5482bb0134999415b809a4daa0acc04d1235054602689228033007c00c414d803e206a0a5c04d2609051600f869e8287007c5b14141809a487209dc04d27a104de0269222826b01348ad412f803e24ea05ec04d017902fe02680be825b013414f412b809a261a091c04d1375048602689ac823701344d34115809a2692085c04d1391040600f85a681ff01344ef40f3809a2742073c04d1351036602689dc81ab01344f440d3809a266a068c04d13ed031602689f2817301344ea40b5809a272a059c04d13ad02ae02689ae814b01344f04093809a2672048c04d13f5022e02689d8803f013400f407d840e463a03dc041015501de16681250e9901c634e8f9280c33e1417a904880bf1de42118786809b013414b806100be120414d8b3724c21a3a02fc061009a0a5c0118215053601c49308ba300be0d241b0862f0c2612fc2648bfd14c22f5ca80820b066a188c8d98b8106d60c2a038c061009a0a5c1478023053607fc0ab801d069214e41b088350c5e184c25f84c9056e116c2ef80712a020c5c03b896917e229fc4dc820b033e2b6a03bc0d9053600741a4862f0e6a192442b885310ba20ac3f7807712622fac2298695248214043cf84d907ee1b543538b8c80ef0a6c00e91790676230c4dc8a0680e330ac3258a7280c3013414b829b003a0d24317807700e22c44477848100c213da038c55d0c22)) (q (ReplayFast.packedGroup 6 0x1b244548ba302764a4c0678a4e829b36640c18dec827b18140a68944822b026c04540bd822a04f40458023226605c45a481d500821d5c0ed8ba50179045609e808b014a30bc8998115004625040b880910bae194c0208bff037206bc086816c827b022c052805104ca08f4216813d115d01ae028806a822b022c052805103aa008c09e85dd02e202446448041265a225c4178114827b008c89986d103aa0244142866b03a101ae035816504e23eaa061c28302a204d2057c0511ca50246182900d00b9022e04880a5015e030c09e80650712022a09ec38914b5030e05781d30c22030c04881d504f201447ea804900463e848399039027a1e843d68239061a0782057c0910186001c18480af071218441304151837221e402c8998815f001c028823d004605c40e280af1cc5030e04881d5018602440ea85970c9e047c052805102a200ec598861103a5054604881e0826f014447b411f82ae0edc511801b25c6054a061d221026d016e028805b1d9209bc8334091851a0294899836b01860544048825f023e082c0648205099604dc89881cd23f6154c12e817903521e443ba81d30d21054605284cf01a104c6545805c8187030c09b8741052a09ac12f824103a6085c0289139001e0a7470440c38e820a5489885530c5a2f3a052c0370186026c3a080a5052a2f0c1468b531116218a052c0c30136029401b8ac7099a357c2638bfb181e47ec60140cb898e2f52061c04f006e04c41b58151014a2f7401c918f098e1f9c60180c3007603bc3dc80cb043d0546011804f00a2064402e83a7010a063c0a8806e83231cec0ea819d034617140d0863f03210686011814b03aa19ac0e881a08347008c0ea84f5034335f40c8419d859a013c02887db033a37ac1e78e48833b1f6c17d82cd0bba175c01181d5009e01440ce82ab01b6056c07f80ef0355067602880230fb616c4555873b00e6013c3648a77018202b40ce82b08183075406780c104260e8a0cec051033a1044747419d806e538c26692de8263008c027805102e204c47d09039000e3f54839804905d64b84836916d079e419a098c1d50e0a0e243bd8b7317ba1ab409981310c820062094c051010a37ac7b08f911dfa01240b18128831f01440278f910bae1774a8983291f422aac13d839f266207ec0ec818e82a3017402881c326622abc175806880df15d403740fd8bae177430082b901b5028e16a8aae810b05447c8804520c101460af808500a2085405180fd254a44c42ae828d072a154c1b587810c1600dc01a81890e5e18bc5078adf1795028e0db80de810b037c051819d034202143fc8230834310cc06f419d8f02014410a870904464a9489c83fd0bfa07642fc86ed03ee325c2e6416582ca3b220cbc34d02c631820a5c307002e0172074c0e914d9043e040805d021e313c952829f02a1043e617810f0392020403b805d002e06d4108819d02964a940cb836121a61674234419d821e0f2c89c410f810221140ce40e5a5be2a4c96f924d137d02060878bfe80ef026c899839500ee0e5c05490f680ef0684899839500ba0e5c05f91d900ee0ba45389131022e154c0d14077834244cc1ca805d223e30bc001806101ae005c1cb824500ee106405f845f02ba16c41f287f30ffa42b485787ab03ce3e440408491226102067b38419072a0d147c482431ede0204254824d04f20f241e580e50502055c2ec841719d9079e115890100e1068e1b58095006e1cc430882770f7621fc2c392050cfa30da03bd133072a0e5c08b815f034201740898037034601dc3088150834344cc1ca868a833b1a2c0b8c2ef02470c2c02e41178d161512074c037099a04aa04fc1c30609017602e803680f31b640bb83ad00f20c5418981eb06a101e636c83ad110a01e43f08311248901e6102836c80bb048c02e8b95013603a45bb405d824613341b0811700ba08341dd819d23f6027c39a86b100f220d45198b8f154a2e440d08cc2822f06748fd8b77189e2a945c88d5f15dd027e2638b89099e05c45c04079898e133c28e951503ce027c08b807915422a8c4fe8171154d045e5c18b8b146a05c42918b9680f347143f7838b0e720eac2ab91b900f21cfa074c4cd06c201741538a33154a2e4457d80e9055d017626784cd00ba2e6c5d28b7c80bb131c26682b706c20654a8a851d0a5228cc5ca8d29171e045c127890b12122e241fb805d2442510215bc4cf099a2df406195150a3a2e54a9f9516855f131c2678aa517022e445c4859302e205245c742a7a3f61574a928b7e809741dc7a2804b1c9106ae7628ee71d1e3b8c76d8db505d60f9a0bec4290a0902ce0d5817d067602ca149c03703da09a626680e682d32ccc1278a18817302e401b411f841602640484101891e44c2059c11f04d2130405940af8dea1bcc733408783aa021c057829307460e9c0b48359057a0f5408040a78046029c153928b010a0d8466f8cfb0276347445a42a783aa09e4042845f086a16c4053803b009e05d67e7904709c64132053c5e703aa488400e408588324a9c3848781254a124c22f849b005616dc4c18085014e03f453b830709e2152c0ba80fd059a44c41fe81d903e207ec2bc8719064e07fc0018c9b0c7a155c647943d06964102031cb9d00c50a5e308809284ff0a5c19d827e80c7018c01b42a584f20752151c4af265e) (ReplayFast.packedGroup 6 0x2f688f80a302e205bc149821f2a2a2382050c16b0edd012e10e8066805f16cc11787a90eda1e84856927516f649e437780ec802b00ac6b18171002a16ec339864f029630bc017805d017a012c948816f052233ac147402f802a02840158d6302e2193c05a81d503e61d045459131005e15742fd40b5801602d205ec35501b900566b1802b029605c42dd8015107a026c0ea929107aa2e941d182bd074d00562eb86c90da2358c015814b0b761c840cd813d21520054419809b037902de28f8a0d00cd02d6910816e8167028c0b740af81062c2c64883db142902b620c80a303aa427414d40a7a90612c425040a58a1607b2026c04d03aa085c3a084f9079901368b6806302be013402e828d014a28340538a7722ce328c25381ec814f0a240118c69063102961468063009a008c02e86d100b20294806866b0c7e05ba052c13904261b4427040598bba01741ea81df073e062a02bc52b0a5a288c268805900ae084c4a18ba28147002c0ea4075a442061a039cb1102d22ce2031c28d0a5a14a4026803709022ce45998b111432048405d80cc809b002c00ec04303aa09e40288419009a179c21984350046488405385b100ea01cc00e806300a202b415884e30ef1022e13f80e8803b010c21980a70bce07549108051003a3012039c0510b62075413c80730042022c0038c051c921e1c0b08d9b25bd022e338817501324b7c04582eb1fc1026676d908101de31da045d2df09c60bac845407580a2117c059950480e73d846f58fb1277e138c7d540698ff61e2a026c36b0086075402885e7086610d40119221014e13ec383826505ce07f468f8b9d00ba24bc237404b80a201a42f482ed155d010e021828d0a52005c04d8c6d15b6034c01b803515aa1cbc30883b10c5e1a542668acb14e244c456b85530dae4432021c037111600e400b87310c22010c04c8d5f099a466400b805106c244c42ae8bcb00ee2a2c011805d027208ca021c09b01a204ac146803510c602d4545820700b900e61028203025500862d8808525be012c8234017a2660e6c1cb802107960844088805d051a008c12a831f002d00861468023073601741cb83cb004208440288aaf015a028c03481a505da12a42f488d723fe4d2c18685910072106449c84330ef100e602f86b10ce5008604080231aca043a00dc0511bbe09bc724400b808600e402f80510046002c0348aaf0d7253da005c0430036013402f86b10b2e358c1468039001622c403981368037013402f86b10b2e008c14480390016052c1aa825b0026006c01082cb02ae54843614043809a017c35885970046010c3a7937706aa052a021c03900be1ac403a8043235e09b4a8a81da80eb35f401c800b00ea0a2c0fb81f110c222c203acd7d009a00e4005828711624c3408283b6809b00e402f80510046013445787070d7213ea026c05f001600e40268283004605c404886b1051202dc0618a7927a613fc458404d80a2320c2168c888073017c3588039009a01d4011830b17fe050c0dc852f10f205544cc80f91afa036203ac04d0072017c3588a770046165c6b0828d009a00e403a802314ee0574617800b1afa4554045805f0d622d3c078408b80a200ec6b6841f031901d6146804d0072008c0e4839914ee017c3588051029631a494681ff009e01d2026c05d007230bc011804d26ce0104357404d8046017c358859705120a3402e800b00a2052c0b88357014a35f41d3821310c21be4038800305ea4f7201cc051004600e402e808b155e01a402682ed0bd1022e01c805d0046017c358859705120a34005808b014a005c0dd916d08520532052c28506aa14d412d408b8d62014441a87068073008c02f86b10b2e0a34028803904ca1c1c048808b0b9e078415a8157231a096a045c28d00a200e4383805f0d62022c49581e081170a340118039061645b402882650016453476984a106f500e602f86b10b2e0a340288039155e022c2dd818103c1022e1468051155e017c35885970016293c039c11f03fd0136005916d015d00e602f86b1051a002c01c916d026e205c0f0403980be1ac42cb82850506008c144814b035a4c2c12d801300420b2c08f84bb2a4200b602884a101b1002e146800b0712002c07f8073006e1c1401695151816032a016c6bd0e09002e00580ff0072013c039803700be0134266909d06c21114a8a81730381002e027803700be1ac422d80ff0c3e1f9c3dc802d0fd6216413c805103c607a431586770cf6022c3d087ad046a002c11d8fce8117017c33d867d01fe00dc26686b108b6187c3f387b90fda1ddc3c9804f098e00e403987350116029411f8d7d17ea54540bd40a584ea2324139408b8132325411688cd00624592039c05f0d62116c28e808b009a00dc02f804f071201ca045c0e31afa00dc9108253011603cc266836123f62f646af8ab90426194c914408b8a3a017c358845b00a2008c045836b02e2030c383408b80be00dc02780738e6a0f043f4886b15a61b0202fc08b00e604542ee80230e76075405e80a500a2054406083a3019e0edc07e84ff00bd03f601180511ca629dc458814b03be0af440540cf819e09440a240c180e6008c39d81d500a217141098ba50d922e8c09d9293038e05fc729814b01fa03020a8c08b00e6045439d81d5017a029402883a7073e06142e28213174a))) (q (q (ReplayFast.packedGroup 6 0x8c00082a100960064287805b008e0854000871d0cca008202dc50f00ce00ec20c893503ae108421584eb0de2411a00cc04b0022008c0008b4900b60af4062801880b7012c0118001004e0aac162404b804e00441468023059a0a84025850f191e08a43d090ad00b6018c023405b8a1e00ec041800100460c2c008827908320a242cb82c5068a082437486230ada014c297893f03da24f430684a10aba142412382a306be24b2025c51d004e0044146800100460c2c08e85e703de011431f829a804f055c15a82b900220a340008023061604741668279009602c402d8061042a16c411487a10f5a19940398481004d01865918b0b142a0ef458e405b8832165c4588a2322e20eda025c1570096018c297404b90161a8c0e88cc6808f020c05d80e715ea2c2c5918a1507da1f3c7be404595ea02bc0a38a14805f0194090402d80d6016a010d0470de24122009c4fb05d61c1a003c7fb0ec2001c9cf842b1fae0ab481d4011800244cc0ea400991b2073c83440018012000417d84f88013000417d932d002600849b38009009a04b4008821f03f2061a013d3171f91008617d8355185a096a008c02102ae000417d932d0022013410f891e8043055c004800105f6013405b400980020bec02680b1021a008c5a4873b0585000601180210002002401780df008a002401082cd004e0f3c01640278226009c0ee402f80120084000812d005e011602e80f705d20114001866505ea01c2017c12d0b62035c166822d0f521fec68a802d142a447c051402d814a00ec72381671b890026010911f001100860008021254a124c1bf913100a207540568063213a0662010c001004200b401780770cca007402f80170d6202fc054828908be1fd4164402f83aa018c01b80a304d252fa016c04500ba000401085b1005a01dc146839b006a342c05f802f003a044c5488529226202541b5855304060ec40908b05166603240bb8106805f117c58d80e5009e21ec6b6402d83aa009c03180b2804f033c0ea402180420004004802702fa0172013c2cd07360d2c22f80be80430004022805d083216c406b822d00421e843d380a30016017c00b87ad0faa0eec1ca86b102ba02a46858289189235b44df830d02ae28c419e8a2320ee065c7a040218106133c090400988320302000c0270832000400480511a724a92004c001004e106400483cf0cca14141748085009609bc05086fb1d29002620c801d0cc90006022805d004e011c0008051254a037c03181d5020216dc2198109030d000602280270832035c15085b1045a1ea43bf8761001200b4052868300da000478240098b62035c022822d0f521d840138419043610cc0108ed30206541498580610b0603bc63988ab20ee00243a34021804e10cc2d880d7008a08b43d4876108320084017858300c23af2017c027083210cc010801d008a035c1b582a11b52171c721930b1bfa00bc2ea404585d2011416d40619ce64adc7684027804e0ba40af8003010a0bd403084851d8d009e013812d004e16c403c80bd00d209641e7406981ae08b403487a8817b040c1a54079804e0a8403c802d014a03a2016c0d70b6208b43d4877f007636a46e28e47005a059c125812a80f3009c150845f005a02940958079142a10b40778ed6814b448c7a1402d81ae16c411687a1215a1ea401d8da91c9237147258e470036059c35c88db068606541dd8ae111c22dec6fe4027841200b41e78209005a009c6e28e730b063d12013c20900f200b4013829280f3002c02f80bd0561009e104802d006e117c06b85b106d60a84250930b005e01e42c18edd1d7a058c01340799db61374801402f8b6208b43d387d50f521db43d090ad0076319c6d48e491c9637f4323864524ea2dec93c80c70dd608149228ae100f21f6419f86b5109100b6016834b0852040a016c05d005e028c00582b1072a0f241e582a9001e00b2017c0d3005e0292069c02f00ba03642b780e301a639cc7a2847f03d9034e02e802f01b215bc07180d301aa03740f640e38146002c729839500aa0b9206ec5b100a6132c09340d581ae36a408185c70036390c2ca930b1bf9034e8238edb1c9203bc0b1812a805f129c22f80d70b6208b43d487fb1132117c06b85b1045a1e9c42887a1103e0a84250843926160ac42ae85630232034c06a8dc5056639cc0178f0e81ab035406e816320920ee482040dd8226022206acda91c96088472240d3a1023d141dc907a816f028c05b40d181062a4401c873114322ce4a0e8af8819f094c0d68d7c818b09445b84089806e133c0624087817e0204020815b02b2022404340258b6202fc22f8171026a2bc464488b51906099c024816b0049033627d88af148608f438380150caa0592065c043223d01f602e8125067201f205cc39b00b901f6033804d000501d602e86db009a05c200ac015086a037c21885bb004601d403e95150d7a03a4943916f129e0f0c0a5826f0232245c2f5407d80ea00542188435223e075491082790bce01f40698a17006d01f688f80b9019603541c3807d0fd6216439980370c2248d2065c0df0832032c26380368197447c1c3807d0fd221ac0c48733006e083c53986112a5a3f3c9f1904c80eb00542188435223e01d40ea40bd8d62165ca1c40158046358c0b880150296447c05e80c1814605bc056930b043d) (ReplayFast.packedGroup 6 0xb340a7406f81b600d2035c2cd044901a65a7805c80c30b34506405ba78a017202bc2510069015613c825680a70bec02e404b80023e1a023c0011f0901160008f8e8083000477e403f80023a1201ec0011f5500c60008f82805b00047c8402b800209da013c0011ec100960008f58804300047c9401d800237aa00dc0011f7100660008fbc802718fc01a401184fa1844287400f8282000a006c001277d002600082b30dde3bea002c4cf1429000601180050002024453b814a800b00543e48009059a001402882270f521fec3d087ad025a4a94104843308be10649d7800c800b00543e48005007600241668001004616c411687a10f5a003c0088e111b52392c006801b0866391c35c865a8023003c20c8015000a0024166810325bd003e0078015000a040c1b0400f801e0004011814b0122005400484a70942071c21c855d0022447c04480fa80230054253855d0942173c053865300ae15bc39485970e5608044b5808f0326087a007c00f002a001408180d903da0b943c3400f802a1f2400482cd004616c411687a10f5a003422f834a801b001401d80011be2384433c8e40800b00240008005096a052c007800d013e2ffa007c005025a10cc104400d800a04b40008005002a00c400482cd00a2089c3d4876d0ec21e843d6820908324a9422f800f25be0102002c023000a117c00980090002003404f80be801b00c400482cd002a16c411687a90ff60064002801100320054006803100120b342d8822d0f4e1f54000802080330054002801300120b340008019004602442d8803714ee143426694e28033004c00a800508be00340188009059a000401180910b6229dc11680530f421f0c00c8ed30a1613bc2148026803300c400482cd002a004c0068005004616c411687a10f861eb4000809114ee014c22f801d003233445ba940b08da120c20f859b21060b3c0469084800b004c0008005004629dc0484005801a00c400482cd0002005400280230b6208b43d487a70ff61f5401093af001a28ea010d04720363f6c83e9081061e01fa002c015001a0024166802b0b62001496f90471fb6012404c4005802a0084000800d005616c40188009059a08b43d087a90ff600943b680910866194c00280070016394c0f98395106d009e80d90811fb6166c83d4005927e10a4077901b1fb6001411b40258f163b6a010c015001a00c400482cd000200ac2d8822d0f421ea43d687fb0f160076823901b20ee19e47ed40199dce3a7c76d8eb71d8a1ec476f400f81de00f4639400d8046003c22f800d002a00c400482cd29b21ea43fd8013000202440f280110026003c22f80010122079400a8019001a00c400482cd29b21e9c3ea801c8033003c00680150062002416694d90f4e1f543d487fb0026106400c80a3004609bc040803e80330064007c009059a003c96f800d002a00c4a6c87a70faa004c00080230122008413c802504de098c016874f004d0096000803100120b34a6c87a125be02443d387d5215a160c016874f02b60924013402180120b3496f803129b21e9c3ea81d5010200762c1802c801f003400a8013003a173c20c80090002008c048800f0042027c0ae874f1afa104a010c419001e002c146803100120b34a6c87a90eda008402591d2801f000404884190062002416694d90f521db40ea81f301020f2c1ca8025001e0d6a00ec0151162003600e800c8033183c041400d80260004015851d002a047400482cd001a4b7c00c828d000e011c2198d5b0089011e13c8001012229dc0188009059a53643d087ad0b06505a00cc009059a4b7c000802b012229dc01894d90f421eb40ea81f3072a160c00c804108660152020ce991da23af433c8eb2801b0004015809100261064020828d0016003414180470ca606c4548804b81061064056829b03da133c21c84450236200405540478082106405a400d88320104005800c8083106400980010056024453b8015001207541e583950082394c000802b012210640ea83cb00120e54006804186ba51dc12b858f0be5003620c80010056024400681ec807f0044016401d8c1e00da00cc009059a53643d087c30b5e000476e8eb31d4a007474c86590bde0f4400c4027800240147e090011fce009c7f6402d80023b7474c8ebd1d663b5c013c6b902d64bf2012c02110ce3212010c429085a3b5a00ecedd0dde3b62006c01314ee00241808015094e00c400482cd29b21ea43b687a10f8600042148423003243c4433800d200a3f044968cf71fcd006676e8e991d7a3acc768859b0c6a3b52009c0010046052a008c79d273e1782004c05d00020024011900c80130174008804d025a00549b380230011004600080ea8013000410c806f01c21a640a64007803a028a000c015000e006402e805100460004009936302e1001e003801900ba008c0088001051a01d40048a0d0d0a00ea003c019000244cc02e80230bce01d4004803f1a4e1ea400382e305e2075ca8940198002008c16680190022002c20c80210616179c04085d90bbe0004008800b08320074185810d059a009c0128133005a0af4320819e805b0044005841900a20004162859d00424ddc0ff88b4804b0144012870703960332013c0010022002c20c830b059a0ae406d802100f601040dc81af028604ba010c3cf005900660138011051a)) (q (ReplayFast.packedGroup 4 0x342001c0830c5e0ec43988b39160a2ccc36c81770d2a052409081b3110900061528001002a008c001812d0b62020420c85e7000e004401d8067004a011c0108049273e00cc3f987fd0f5a1d8c98b806d0096003c208803f01ea01ec45a4011825a01cc3088018800f10640118015025a16c4030803b00ce0094023802100924e7c01987fd0ec601b4007807d00d6071403f400380460a94000804d000e000c0008061279a0082001c14b000e179c02c86d10cd6004c0b74001854a020403180df00060004027802c8003000c04082a500c6037c042801500460064008808b086e00a40ab800102465454268852680070204152806301be106400a85df004616c400d803b00ce011c0168021006200949cf86ef00921ff40228763170a000c0e3808700f9006e04284808033009c00d801d007a195400c40018bb2177c20c805b033e01bc000805d00a61c7c0a98321003e07d402b8368800301a40ca804f000102162f380818146020c04e812080ff00b401086ef008900c6018802d0de2008203ec03b008e00fc2088024806b0b3403e400b801600d202cc035059a0162026c2cd0099018e031803480bb1e9402e407b818600d2000c001025101e613c81a6805300a401a4077859a102200fc01f00b901d6166811680e70b3414c407184f2) (q (ReplayFast.packedGroup 3 0x280c6af8a65001215740384009800a017c3588c68800f0004002800300be005c267833900ed0016090800100061d0404d808300ea44e404b40038002447c0008003101244cc05c8131006e000404d80430b2e015400a805f00a244cc1b5862f0c22078c1be88550f7200ac04a8e530215000e0008809226602e409880050a52000489981310002044c05c8a910072026c0014005802a0824002800703da02fc00640058106001409540078002001c10480231522020c28e88090136002408e852f02ae04840328b23027e2bd2004c00122660dac004855d005e01e2004c07f02c6002402040078002147404d852f02ae) (ReplayFast.packedGroup 2 0x200140658001000e0014001805f0016002428e8017012600d4095400b8002447c000800500be001c001851d002e44cc1b5812b067200d414b81be800f000400280cb0002001c88f4009a23e0002003c0370002000c00280172266002c00380e9099e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31437 : (runProg 6 (evenMask 217) (s31437,get4 s31437 0) p31437).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  intro h40 h42 h62 h76 h84 h86 h88 h104 h106 h112 h116 h126
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u88 (R u84 Z1003 84) 88) 116)
  have u82 := (R u116 (R u88 (R u84 Z1009 84) 88) 116)
  have u92 := (R u116 (R u88 (R u84 Z1014 84) 88) 116)
  have u68 := (R u116 (R u88 (R u84 Z1015 84) 88) 116)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s31437 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7448,(R u1 Z3 1)⟩,⟨(R (R u79 Z757 79) u111 111),(R Z4910 u76 76),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1789,Z5765,Z1789,Z1789⟩,⟨(R u113 Z2739 113),(R Z6785 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3878,Z7768,(R u1 Z213 1)⟩,⟨(R Z1154 u24 24),(R Z5044 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1941,(R Z6023 u68 68),Z1941,Z1941⟩,⟨(R Z2989 u42 42),(R Z6902 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u1 Z415 1),Z4374,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1333,(R Z5353 u86 86),Z1333,Z1333⟩,⟨Z2214,(R (R Z6246 u83 83) u92 92),Z2214,Z2214⟩,⟨(R u62 Z3203 62),(R (R Z7056 u83 83) u92 92),(R u62 Z3203 62),(R u62 Z3203 62)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4741 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1511,(R (R Z5544 u42 42) u106 106),Z1511,Z1511⟩,⟨(R u49 Z2511 49),Z6623,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3420,(R Z7226 u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3699,Z7604,(R u65 Z28 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4950 u76 76) u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1823 40),Z5802,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R (R Z2803 u86 86) u126 126),(R (R Z6819 u68 68) u92 92),(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩⟩,⟨⟨Z267,Z3998,Z267,Z267⟩,⟨Z1235,Z5105,Z1235,Z1235⟩,⟨(R Z1973 u104 104),Z6079,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u127 Z3050 127),(R Z6934 u92 92),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z462,(R (R Z4488 u42 42) u106 106),Z462,Z462⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z5379 u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2251,Z6330,Z2251,Z2251⟩,⟨(R u127 Z3254 127),(R Z7108 u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z691,(R Z4784 u86 86),Z691,Z691⟩,⟨(R Z1549 u126 126),(R (R Z5601 u42 42) u106 106),(R Z1549 u126 126),(R Z1549 u126 126)⟩,⟨(R u113 Z2536 113),(R Z6716 u68 68),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3488,(R Z7246 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R Z7646 u92 92),(R u65 Z66 65)⟩,⟨Z1025,(R Z4983 u76 76),Z1025,Z1025⟩,⟨Z1896,Z5879,Z1896,Z1896⟩,⟨Z2855,(R Z6839 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R Z298 u86 86),(R Z4078 u76 76),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1274,Z5149,Z1274,Z1274⟩,⟨(R u40 Z2034 40),Z6138,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z3096 u52 52),(R Z6977 u92 92),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z512,(R (R Z4562 u42 42) u106 106),Z512,Z512⟩,⟨(R Z1418 u20 20),(R (R Z5424 u42 42) u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2329,(R Z6478 u92 92),Z2329,Z2329⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7128,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨Z713,Z4830,Z713,Z713⟩,⟨(R Z1628 u24 24),(R (R Z5665 u42 42) u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2575 113),(R (R Z6736 u68 68) u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3540,(R Z7297 u83 83),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z152,Z3847,(R Z7687 u92 92),Z152⟩,⟨Z1082,(R (R (R Z5014 u42 42) u76 76) u106 106),Z1082,Z1082⟩,⟨(R u40 Z1925 40),(R Z5978 u68 68),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2940 113),(R Z6876 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4262 u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1298,(R Z5314 u86 86),Z1298,Z1298⟩,⟨(R Z2107 u42 42),(R Z6194 u82 82),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3163 127),Z7014,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z577,(R (R Z4661 u42 42) u106 106),Z577,Z577⟩,⟨Z1494,Z5506,Z1494,Z1494⟩,⟨Z2383,Z6547,Z2383,Z2383⟩,⟨Z3357,(R (R Z7186 u82 82) u83 83),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z734 15),Z4866,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1733 u42 42),Z5722,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u116 Z2690 116),(R (R Z6755 u68 68) u82 82),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3596,(R Z7397 u83 83),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,Z7481,(R u1 Z9 1)⟩,⟨(R u15 Z763 15),(R Z4918 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1799,(R (R Z5771 u42 42) u106 106),Z1799,Z1799⟩,⟨Z2750,(R Z6791 u68 68),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z227 65),Z3882,Z7792,(R u65 Z227 65)⟩,⟨Z1171,(R Z5074 u86 86),Z1171,Z1171⟩,⟨Z1955,Z6031,Z1955,Z1955⟩,⟨(R Z3013 u126 126),(R Z6907 u82 82),(R Z3013 u126 126),(R Z3013 u126 126)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4393 u42 42) u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1339 u82 82),(R Z5361 u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2223,(R Z6270 u83 83),Z2223,Z2223⟩,⟨(R u63 Z3237 63),Z7069,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4746 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u62 Z1515 62),(R (R Z5559 u42 42) u106 106),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u49 Z2518 49),Z6670,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3445,(R (R Z7230 u82 82) u92 92),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3716,Z7629,(R u65 Z34 65)⟩,⟨(R Z886 u20 20),(R Z4966 u76 76),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u40 Z1831 40),(R (R Z5820 u42 42) u106 106),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u63 Z2808 63),(R (R Z6824 u68 68) u92 92),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z273,Z4010,Z273,Z273⟩,⟨Z1247,Z5116,Z1247,Z1247⟩,⟨Z1977,Z6094,Z1977,Z1977⟩,⟨(R u127 Z3061 127),Z6941,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z482 u42 42),Z4518,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1395,(R Z5384 u86 86),Z1395,Z1395⟩,⟨(R u112 Z2273 112),Z6410,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u127 Z3261 127),(R Z7113 u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,(R Z4789 u86 86),Z695,Z695⟩,⟨Z1553,Z5611,Z1553,Z1553⟩,⟨Z2541,(R Z6721 u68 68),Z2541,Z2541⟩,⟨Z3495,(R Z7252 u82 82),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R Z7651 u92 92),(R u1 Z91 1)⟩,⟨Z1046,(R Z4989 u76 76),Z1046,Z1046⟩,⟨Z1901,Z5915,Z1901,Z1901⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6846 u68 68),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4126 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1286,Z5157,Z1286,Z1286⟩,⟨(R u40 Z2042 40),Z6150,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u116 Z3105 116),Z6982,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u15 Z519 15),Z4590,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1464,Z5454,Z1464,Z1464⟩,⟨(R Z2342 u111 111),(R Z6490 u92 92),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3320,Z7144,Z3320,Z3320⟩⟩,⟨⟨Z717,Z4839,Z717,Z717⟩,⟨(R u88 Z1646 88),Z5685,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u49 Z2610 49),(R Z6740 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3559,(R (R Z7333 u83 83) u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z163,Z3858,Z7696,Z163⟩,⟨Z1086,(R Z5019 u76 76),Z1086,Z1086⟩,⟨Z1929,(R Z5990 u68 68),Z1929,Z1929⟩,⟨(R u113 Z2952 113),(R Z6884 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u40 Z357 40),(R Z4274 u86 86),(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1302,(R Z5328 u86 86),Z1302,Z1302⟩,⟨Z2122,(R Z6203 u82 82),Z2122,Z2122⟩,⟨(R Z3175 u126 126),(R (R Z7037 u82 82) u83 83),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨Z583,(R (R Z4666 u42 42) u106 106),Z583,Z583⟩,⟨Z1499,(R (R Z5514 u42 42) u106 106),Z1499,Z1499⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6562,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3375,(R Z7191 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4876 u42 42) u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1737 u42 42),Z5730,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u116 Z2694 116),(R (R Z6760 u68 68) u82 82),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3616,Z7422,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3670,(R Z7573 u92 92),(R u65 Z19 65)⟩,⟨(R u79 Z787 79),(R (R Z4940 u76 76) u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1813,Z5786,Z1813,Z1813⟩,⟨(R u62 Z2768 62),(R Z6808 u68 68),(R u62 Z2768 62),(R u62 Z2768 62)⟩⟩,⟨⟨(R u65 Z238 65),Z3886,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5081 u42 42) u86 86) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z1959,Z6050,Z1959,Z1959⟩,⟨(R (R Z3017 u106 106) u126 126),(R Z6916 u82 82),(R (R Z3017 u106 106) u126 126),(R (R Z3017 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4422,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,(R (R (R Z5366 u42 42) u86 86) u106 106),Z1344,Z1344⟩,⟨Z2235,(R Z6287 u83 83),Z2235,Z2235⟩,⟨(R u63 Z3242 63),Z7080,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4754,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u62 Z1519 62),(R (R Z5567 u42 42) u106 106),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u113 Z2527 113),Z6683,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3455,(R (R Z7236 u82 82) u92 92),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3725,(R Z7635 u92 92),(R u1 Z38 1)⟩,⟨Z934,(R Z4970 u76 76),Z934,Z934⟩,⟨(R u116 Z1847 116),(R (R Z5840 u42 42) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u63 Z2826 63),(R Z6829 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z284,(R (R Z4024 u42 42) u106 106),Z284,Z284⟩,⟨Z1259,Z5127,Z1259,Z1259⟩,⟨Z2016,(R Z6106 u83 83),Z2016,Z2016⟩,⟨Z3071,Z6960,Z3071,Z3071⟩⟩,⟨⟨Z491,(R (R Z4526 u42 42) u106 106),Z491,Z491⟩,⟨Z1401,(R Z5392 u86 86),Z1401,Z1401⟩,⟨Z2295,Z6434,Z2295,Z2295⟩,⟨(R u63 (R u62 Z3266 62) 63),Z7118,(R u63 (R u62 Z3266 62) 63),(R u63 (R u62 Z3266 62) 63)⟩⟩,⟨⟨Z703,(R Z4796 u86 86),Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5633 u42 42) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z6726 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3505,(R Z7263 u82 82),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3823,(R Z7662 u92 92),(R u1 Z102 1)⟩,⟨Z1064,(R Z5002 u76 76),Z1064,Z1064⟩,⟨Z1912,(R Z5954 u68 68),Z1912,Z1912⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6852 u68 68),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u15 Z320 15),Z4154,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1290,Z5169,Z1290,Z1290⟩,⟨(R (R u40 Z2051 40) u48 48),Z6163,(R (R u40 Z2051 40) u48 48),(R (R u40 Z2051 40) u48 48)⟩,⟨(R u116 Z3114 116),Z6992,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4622 u42 42) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1470,(R (R Z5466 u42 42) u106 106),Z1470,Z1470⟩,⟨(R Z2347 u111 111),Z6514,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3325,Z7166,Z3325,Z3325⟩⟩,⟨⟨Z721,Z4849,Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5705,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R Z6746 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3575,(R Z7343 u83 83),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3864,Z7728,(R Z167 u20 20)⟩,⟨Z1096,(R Z5027 u76 76),Z1096,Z1096⟩,⟨Z1933,(R Z5999 u68 68),Z1933,Z1933⟩,⟨(R u113 Z2958 113),Z6890,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u40 Z371 40),(R (R (R Z4288 u42 42) u86 86) u106 106),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1306,(R Z5340 u86 86),Z1306,Z1306⟩,⟨(R Z2133 u106 106),(R Z6218 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u62 Z3195 62),(R Z7042 u82 82),(R u62 Z3195 62),(R u62 Z3195 62)⟩⟩,⟨⟨Z590,Z4702,Z590,Z590⟩,⟨Z1503,(R (R Z5525 u42 42) u106 106),Z1503,Z1503⟩,⟨(R u112 Z2496 112),Z6570,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3393,(R Z7197 u82 82),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4883 u42 42) u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1761,(R (R Z5736 u42 42) u106 106),Z1761,Z1761⟩,⟨(R u49 Z2712 49),(R (R Z6769 u68 68) u83 83),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3620,(R Z7426 u92 92),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3690,Z7587,(R u65 Z23 65)⟩,⟨Z811,(R (R (R (R Z4945 u42 42) u76 76) u86 86) u106 106),Z811,Z811⟩,⟨Z1818,(R (R Z5796 u42 42) u106 106),Z1818,Z1818⟩,⟨Z2776,(R Z6814 u68 68),Z2776,Z2776⟩⟩,⟨⟨Z261,Z3978,Z261,Z261⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5095 u42 42) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z1969,Z6066,Z1969,Z1969⟩,⟨(R u63 Z3031 63),(R Z6922 u83 83),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4470,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1356,(R Z5374 u86 86),Z1356,Z1356⟩,⟨(R Z2240 u111 111),(R Z6302 u92 92),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u127 Z3249 127),Z7097,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z682,Z4760,Z682,Z682⟩,⟨Z1532,(R (R Z5591 u42 42) u106 106),Z1532,Z1532⟩,⟨(R u113 Z2531 113),Z6699,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3462,(R Z7240 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3735,(R Z7641 u92 92),(R u1 Z42 1)⟩,⟨(R Z938 u20 20),(R Z4977 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1871,(R (R Z5850 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u127 Z2847 127),(R Z6834 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4050 u76 76),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1265,Z5138,Z1265,Z1265⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6122 u92 92),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨Z3087,Z6970,Z3087,Z3087⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4544,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1410,(R (R (R Z5401 u42 42) u86 86) u106 106),Z1410,Z1410⟩,⟨Z2314,(R Z6454 u92 92),Z2314,Z2314⟩,⟨(R u63 Z3273 63),Z7123,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z708,Z4818,Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5653,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6731 u68 68) u82 82),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3528,(R Z7285 u82 82),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3829,(R Z7680 u92 92),(R u65 Z129 65)⟩,⟨(R Z1072 u86 86),(R Z5009 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1920,(R (R Z5962 u68 68) u82 82),Z1920,Z1920⟩,⟨(R u49 Z2921 49),(R Z6859 u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z335 79),Z4170,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1294,(R (R Z5175 u42 42) u106 106),Z1294,Z1294⟩,⟨Z2083,(R Z6174 u82 82),Z2083,Z2083⟩,⟨(R u63 (R u62 Z3128 62) 63),Z6997,(R u63 (R u62 Z3128 62) 63),(R u63 (R u62 Z3128 62) 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4650 u42 42) u106 106),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1480,(R (R Z5488 u42 42) u106 106),Z1480,Z1480⟩,⟨(R u62 Z2368 62),Z6535,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3351,(R (R (R Z7176 u82 82) u83 83) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z728 15),Z4857,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5712,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u116 (R u84 Z2683 84) 116),(R (R Z6751 u68 68) u82 82),(R u116 (R u84 Z2683 84) 116),(R u116 (R u84 Z2683 84) 116)⟩,⟨Z3591,(R Z7353 u83 83),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3874,Z7746,(R u1 Z200 1)⟩,⟨Z1129,(R (R (R Z5036 u42 42) u76 76) u106 106),Z1129,Z1129⟩,⟨(R u40 Z1937 40),(R Z6011 u68 68),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u62 Z2972 62),Z6896,(R u62 Z2972 62),(R u62 Z2972 62)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R Z4308 u86 86),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨Z1314,(R (R (R Z5345 u42 42) u86 86) u106 106),Z1314,Z1314⟩,⟨Z2191,(R Z6230 u82 82),Z2191,Z2191⟩,⟨(R u62 Z3199 62),(R Z7048 u82 82),(R u62 Z3199 62),(R u62 Z3199 62)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4736 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u62 Z1507 62),Z5539,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),Z6599,(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3412,(R Z7216 u82 82),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z749 79),Z4889,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1783,Z5758,Z1783,Z1783⟩,⟨(R u113 Z2731 113),(R (R Z6781 u68 68) u92 92),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3637,Z7434,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3645,Z7451,(R u1 Z4 1)⟩,⟨(R u15 Z759 15),(R Z4911 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1796,Z5766,Z1796,Z1796⟩,⟨(R u113 Z2743 113),(R Z6787 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3879,Z7774,(R u65 Z221 65)⟩,⟨(R u88 Z1158 88),(R Z5045 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z1942,(R Z6026 u68 68),Z1942,Z1942⟩,⟨Z2995,(R Z6904 u82 82),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z420 1),Z4379,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1335 u82 82) u92 92),(R Z5354 u86 86),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2217,(R Z6250 u83 83),Z2217,Z2217⟩,⟨(R u63 Z3232 63),(R Z7057 u83 83),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4742 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1512,Z5546,Z1512,Z1512⟩,⟨(R u49 Z2512 49),Z6627,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3433,(R (R Z7227 u82 82) u92 92),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3701,Z7611,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4952 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1825 40),Z5814,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R (R Z2804 u86 86) u126 126),(R (R Z6820 u68 68) u92 92),(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩⟩,⟨⟨Z270,Z4002,Z270,Z270⟩,⟨Z1236,Z5107,Z1236,Z1236⟩,⟨(R Z1974 u104 104),Z6082,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u127 Z3051 127),Z6935,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z470,Z4494,Z470,Z470⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z5380 u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2252,Z6342,Z2252,Z2252⟩,⟨(R u127 Z3256 127),(R Z7109 u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z692,(R Z4785 u86 86),Z692,Z692⟩,⟨(R (R Z1550 u86 86) u126 126),Z5605,(R (R Z1550 u86 86) u126 126),(R (R Z1550 u86 86) u126 126)⟩,⟨(R u113 Z2537 113),(R Z6718 u68 68),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3489,(R Z7247 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R Z7647 u92 92),(R u65 Z68 65)⟩,⟨Z1037,(R (R (R Z4984 u42 42) u76 76) u106 106),Z1037,Z1037⟩,⟨Z1897,Z5883,Z1897,Z1897⟩,⟨Z2859,(R Z6840 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R Z299 u86 86),(R (R (R Z4094 u42 42) u76 76) u106 106),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1282,(R (R Z5150 u42 42) u106 106),Z1282,Z1282⟩,⟨(R u40 Z2036 40),Z6139,(R u40 Z2036 40),(R u40 Z2036 40)⟩,⟨(R Z3097 u52 52),(R Z6978 u92 92),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4564 u42 42) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1420 u20 20),Z5434,(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2330,(R Z6479 u92 92),Z2330,Z2330⟩,⟨Z3317,Z7132,Z3317,Z3317⟩⟩,⟨⟨Z714,(R (R Z4831 u42 42) u106 106),Z714,Z714⟩,⟨Z1629,Z5670,Z1629,Z1629⟩,⟨Z2594,(R Z6737 u68 68),Z2594,Z2594⟩,⟨Z3553,(R Z7305 u83 83),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z156,Z3848,Z7688,Z156⟩,⟨Z1083,(R Z5015 u76 76),Z1083,Z1083⟩,⟨(R u40 Z1926 40),(R (R Z5982 u68 68) u92 92),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2943 113),(R Z6879 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4263 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1299,(R Z5316 u86 86),Z1299,Z1299⟩,⟨(R Z2108 u42 42),(R Z6195 u82 82),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3164 127),Z7029,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z579,(R (R Z4662 u42 42) u106 106),Z579,Z579⟩,⟨Z1495,Z5509,Z1495,Z1495⟩,⟨(R u112 Z2389 112),Z6550,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3359,(R (R Z7187 u82 82) u83 83),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z735 15),Z4868,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1734 u42 42),Z5723,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u116 (R u84 Z2691 84) 116),(R (R Z6756 u68 68) u82 82),(R u116 (R u84 Z2691 84) 116),(R u116 (R u84 Z2691 84) 116)⟩,⟨Z3613,(R Z7411 u92 92),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3661,Z7488,(R u1 Z11 1)⟩,⟨(R u15 Z764 15),(R Z4919 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1800,(R (R Z5772 u42 42) u106 106),Z1800,Z1800⟩,⟨Z2753,(R Z6792 u68 68),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z232 65),Z3883,Z7796,(R u65 Z232 65)⟩,⟨(R Z1181 u83 83),(R Z5075 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z1956,(R Z6034 u82 82),Z1956,Z1956⟩,⟨(R (R Z3014 u106 106) u126 126),(R Z6908 u82 82),(R (R Z3014 u106 106) u126 126),(R (R Z3014 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4395 u42 42) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1340 u82 82) u92 92),(R Z5363 u86 86),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2224,(R Z6274 u83 83),Z2224,Z2224⟩,⟨(R u63 Z3238 63),(R Z7070 u92 92),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4748 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u62 Z1516 62),Z5561,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u49 Z2524 49),Z6671,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3451,(R (R Z7232 u82 82) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z35,Z3719,Z7632,Z35⟩,⟨(R Z887 u20 20),(R Z4967 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,(R (R Z5821 u42 42) u106 106),Z1833,Z1833⟩,⟨(R u63 Z2811 63),(R (R Z6825 u68 68) u92 92),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z275,Z4014,Z275,Z275⟩,⟨Z1248,Z5118,Z1248,Z1248⟩,⟨(R u40 Z1978 40),Z6095,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3062 127),Z6944,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z483 u42 42),Z4520,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1397,(R Z5387 u86 86),Z1397,Z1397⟩,⟨(R u112 Z2274 112),Z6411,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7114 u92 92),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨Z696,(R Z4790 u86 86),Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5615,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2546 49),(R Z6722 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3496,(R Z7255 u82 82),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3810,(R Z7655 u92 92),(R u1 Z92 1)⟩,⟨Z1048,(R Z4991 u76 76),Z1048,Z1048⟩,⟨Z1905,Z5931,Z1905,Z1905⟩,⟨(R u116 Z2886 116),(R Z6847 u68 68),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u15 Z309 15),Z4134,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,(R (R Z5158 u42 42) u106 106),Z1287,Z1287⟩,⟨(R u40 Z2043 40),Z6154,(R u40 Z2043 40),(R u40 Z2043 40)⟩,⟨(R u116 Z3108 116),Z6987,(R u116 Z3108 116),(R u116 Z3108 116)⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4594 u42 42) u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1465,(R (R Z5457 u42 42) u106 106),Z1465,Z1465⟩,⟨(R Z2343 u111 111),(R Z6491 u92 92),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3321,Z7151,Z3321,Z3321⟩⟩,⟨⟨Z718,(R (R Z4842 u42 42) u106 106),Z718,Z718⟩,⟨(R u88 Z1647 88),(R (R Z5688 u42 42) u106 106),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6742 u68 68),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3561,(R (R Z7338 u83 83) u92 92),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3860,Z7700,(R Z164 u20 20)⟩,⟨Z1093,(R Z5021 u76 76),Z1093,Z1093⟩,⟨Z1930,(R Z5991 u68 68),Z1930,Z1930⟩,⟨(R u113 Z2953 113),Z6886,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u40 Z360 40),(R Z4278 u86 86),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1303,(R Z5329 u86 86),Z1303,Z1303⟩,⟨Z2125,(R Z6210 u82 82),Z2125,Z2125⟩,⟨(R u62 Z3182 62),(R Z7038 u82 82),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z585,(R (R Z4668 u42 42) u106 106),Z585,Z585⟩,⟨Z1500,Z5518,Z1500,Z1500⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6563,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3376,(R Z7192 u82 82),Z3376,Z3376⟩⟩,⟨⟨(R u15 Z741 15),Z4877,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1751,(R (R Z5732 u42 42) u106 106),Z1751,Z1751⟩,⟨Z2700,(R (R Z6762 u68 68) u82 82),Z2700,Z2700⟩,⟨Z3617,(R Z7423 u92 92),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3677,(R Z7576 u92 92),(R u65 Z20 65)⟩,⟨(R u112 (R u79 Z788 79) 112),(R (R Z4941 u76 76) u86 86),(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨Z1814,(R (R Z5789 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2769,(R Z6809 u68 68),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z239 65),Z3895,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 Z1216 88),(R Z5086 u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z1960,(R Z6054 u92 92),Z1960,Z1960⟩,⟨Z3018,(R Z6917 u83 83),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,(R Z5370 u86 86),Z1345,Z1345⟩,⟨(R Z2236 u111 111),(R Z6290 u83 83),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3244 63),Z7081,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z669,Z4756,Z669,Z669⟩,⟨(R u62 Z1520 62),(R (R Z5569 u42 42) u106 106),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u113 Z2528 113),Z6686,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3456,(R (R Z7237 u82 82) u92 92),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3726,(R Z7637 u92 92),(R u1 Z39 1)⟩,⟨Z935,(R (R (R Z4972 u42 42) u76 76) u106 106),Z935,Z935⟩,⟨(R u116 Z1852 116),(R (R Z5841 u42 42) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u127 Z2834 127),(R Z6830 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z286,Z4030,Z286,Z286⟩,⟨Z1260,Z5128,Z1260,Z1260⟩,⟨(R (R Z2024 u104 104) u111 111),Z6110,(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨Z3074,Z6961,Z3074,Z3074⟩⟩,⟨⟨Z502,(R (R Z4528 u42 42) u106 106),Z502,Z502⟩,⟨Z1404,(R (R (R Z5397 u42 42) u86 86) u106 106),Z1404,Z1404⟩,⟨Z2300,Z6442,Z2300,Z2300⟩,⟨(R u63 (R u62 Z3268 62) 63),Z7119,(R u63 (R u62 Z3268 62) 63),(R u63 (R u62 Z3268 62) 63)⟩⟩,⟨⟨Z704,(R Z4797 u86 86),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5635 u42 42) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),(R Z6727 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3506,(R Z7264 u82 82),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R Z7663 u92 92),(R u1 Z103 1)⟩,⟨Z1065,(R Z5003 u76 76),Z1065,Z1065⟩,⟨Z1913,(R Z5955 u68 68),Z1913,Z1913⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6854 u68 68),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u79 Z328 79),Z4158,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1291,Z5170,Z1291,Z1291⟩,⟨(R (R u40 Z2052 40) u48 48),Z6166,(R (R u40 Z2052 40) u48 48),(R (R u40 Z2052 40) u48 48)⟩,⟨(R Z3120 u92 92),Z6993,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4624 u42 42) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1471,Z5471,Z1471,Z1471⟩,⟨Z2348,Z6519,Z2348,Z2348⟩,⟨Z3326,Z7169,Z3326,Z3326⟩⟩,⟨⟨Z722,Z4851,Z722,Z722⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5708,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R Z6747 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3582,(R Z7344 u83 83),Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z194,Z3866,Z7732,Z194⟩,⟨(R Z1098 u24 24),(R (R (R Z5029 u42 42) u76 76) u106 106),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z1934,(R Z6006 u68 68),Z1934,Z1934⟩,⟨Z2961,Z6891,Z2961,Z2961⟩⟩,⟨⟨(R Z374 u24 24),(R Z4294 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1307,(R Z5341 u86 86),Z1307,Z1307⟩,⟨(R Z2134 u106 106),(R Z6219 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u62 Z3196 62),(R Z7043 u82 82),(R u62 Z3196 62),(R u62 Z3196 62)⟩⟩,⟨⟨Z618,Z4722,Z618,Z618⟩,⟨(R u62 Z1504 62),Z5532,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),Z6579,(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3394,(R Z7200 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4884 u42 42) u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1762 u106 106),Z5750,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2717 49),(R (R Z6773 u68 68) u83 83),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3632,(R Z7429 u92 92),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3691,Z7595,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4946 u76 76) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z1819 40),(R (R Z5797 u42 42) u106 106),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R Z2800 u126 126),(R Z6816 u68 68),(R Z2800 u126 126),(R Z2800 u126 126)⟩⟩,⟨⟨Z262,Z3979,Z262,Z262⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5102,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z1970,Z6067,Z1970,Z1970⟩,⟨(R u63 Z3037 63),(R Z6923 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z455,Z4478,Z455,Z455⟩,⟨Z1361,(R (R (R Z5375 u42 42) u86 86) u106 106),Z1361,Z1361⟩,⟨(R Z2241 u111 111),Z6310,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u127 Z3250 127),Z7098,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z688,(R (R Z4761 u42 42) u106 106),Z688,Z688⟩,⟨Z1538,Z5598,Z1538,Z1538⟩,⟨(R u113 Z2533 113),Z6711,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3463,(R Z7242 u82 82),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7642 u92 92),(R u1 Z43 1)⟩,⟨(R Z940 u20 20),(R Z4980 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1892,Z5854,Z1892,Z1892⟩,⟨(R u127 Z2849 127),(R Z6835 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z295,(R (R Z4058 u76 76) u86 86),Z295,Z295⟩,⟨Z1267,(R (R Z5141 u42 42) u106 106),Z1267,Z1267⟩,⟨(R Z2029 u111 111),Z6126,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R Z3093 u52 52),(R Z6971 u92 92),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4546,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1413,(R Z5410 u86 86),Z1413,Z1413⟩,⟨Z2318,(R Z6455 u92 92),Z2318,Z2318⟩,⟨(R u127 (R u112 Z3296 112) 127),Z7124,(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨Z709,(R (R Z4819 u42 42) u106 106),Z709,Z709⟩,⟨Z1606,Z5654,Z1606,Z1606⟩,⟨(R u116 (R u113 Z2570 113) 116),(R (R Z6732 u68 68) u83 83),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3531,(R Z7286 u82 82),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3830,(R Z7681 u92 92),(R (R Z139 u68 68) u83 83)⟩,⟨(R Z1074 u86 86),(R Z5010 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1922,(R (R Z5963 u68 68) u82 82),Z1922,Z1922⟩,⟨(R u49 Z2927 49),(R Z6862 u68 68),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z340 79),Z4178,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1295,(R (R Z5176 u42 42) u106 106),Z1295,Z1295⟩,⟨Z2096,(R Z6182 u82 82),Z2096,Z2096⟩,⟨(R u63 Z3136 63),Z6999,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z567,(R (R Z4652 u42 42) u106 106),Z567,Z567⟩,⟨Z1481,(R (R Z5489 u42 42) u106 106),Z1481,Z1481⟩,⟨(R (R Z2370 u42 42) u48 48),Z6538,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3352,(R (R Z7177 u82 82) u83 83),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z730 15),Z4859,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5714,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u116 (R u84 Z2686 84) 116),(R (R (R Z6752 u68 68) u82 82) u92 92),(R u116 (R u84 Z2686 84) 116),(R u116 (R u84 Z2686 84) 116)⟩,⟨Z3593,(R Z7360 u83 83),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3875,Z7757,(R u1 Z201 1)⟩,⟨Z1141,(R (R (R Z5037 u42 42) u76 76) u106 106),Z1141,Z1141⟩,⟨(R u40 Z1938 40),(R Z6013 u68 68),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u62 Z2976 62),Z6899,(R u62 Z2976 62),(R u62 Z2976 62)⟩⟩,⟨⟨Z406,(R (R Z4341 u42 42) u106 106),Z406,Z406⟩,⟨Z1320,(R Z5346 u86 86),Z1320,Z1320⟩,⟨Z2205,(R Z6231 u82 82),Z2205,Z2205⟩,⟨(R u62 Z3200 62),(R Z7049 u82 82),(R u62 Z3200 62),(R u62 Z3200 62)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4738 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1508,Z5540,Z1508,Z1508⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),Z6610,(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3413,(R Z7217 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z751 79),Z4901,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1786,Z5759,Z1786,Z1786⟩,⟨(R u113 Z2732 113),(R Z6782 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3639,Z7439,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7452,(R u1 Z5 1)⟩,⟨(R u15 Z760 15),(R Z4913 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1797,(R (R Z5768 u42 42) u106 106),Z1797,Z1797⟩,⟨(R u113 Z2744 113),(R Z6788 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3880,Z7785,(R u65 Z225 65)⟩,⟨(R u88 Z1159 88),(R Z5048 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z1943,(R Z6027 u68 68),Z1943,Z1943⟩,⟨Z3006,(R (R Z6905 u82 82) u92 92),Z3006,Z3006⟩⟩,⟨⟨(R u1 Z424 1),Z4386,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R (R Z5356 u42 42) u86 86) u106 106),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2218,(R Z6254 u83 83),Z2218,Z2218⟩,⟨(R u63 Z3233 63),(R Z7058 u83 83),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4743 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u62 Z1513 62),Z5548,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u49 Z2514 49),Z6654,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,(R (R Z7228 u82 82) u92 92),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3703,Z7622,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4956 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1827,(R (R Z5817 u42 42) u106 106),Z1827,Z1827⟩,⟨(R (R Z2805 u86 86) u126 126),(R (R Z6821 u68 68) u92 92),(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨Z271,Z4006,Z271,Z271⟩,⟨Z1241,(R (R Z5108 u42 42) u106 106),Z1241,Z1241⟩,⟨Z1975,Z6083,Z1975,Z1975⟩,⟨(R u127 Z3056 127),Z6936,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z471,Z4502,Z471,Z471⟩,⟨(R Z1390 u92 92),(R Z5382 u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2262,(R Z6402 u92 92),Z2262,Z2262⟩,⟨(R u127 Z3257 127),(R Z7110 u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z693,(R Z4787 u86 86),Z693,Z693⟩,⟨(R (R Z1551 u86 86) u126 126),Z5606,(R (R Z1551 u86 86) u126 126),(R (R Z1551 u86 86) u126 126)⟩,⟨(R u113 Z2538 113),(R (R Z6719 u68 68) u92 92),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3491,(R Z7248 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R Z7648 u92 92),(R u65 Z70 65)⟩,⟨Z1038,(R Z4985 u76 76),Z1038,Z1038⟩,⟨Z1899,(R Z5887 u82 82),Z1899,Z1899⟩,⟨(R u40 Z2862 40),(R Z6842 u68 68),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z300,(R (R (R Z4096 u42 42) u76 76) u106 106),Z300,Z300⟩,⟨Z1283,Z5154,Z1283,Z1283⟩,⟨(R u40 Z2037 40),Z6146,(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R u116 Z3099 116),(R Z6980 u92 92),(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨(R u15 Z517 15),Z4570,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,(R (R Z5436 u42 42) u106 106),Z1447,Z1447⟩,⟨Z2338,(R Z6486 u92 92),Z2338,Z2338⟩,⟨Z3318,Z7135,Z3318,Z3318⟩⟩,⟨⟨Z715,Z4836,Z715,Z715⟩,⟨(R Z1630 u24 24),(R (R Z5673 u42 42) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2607 49),(R Z6738 u68 68),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3555,(R (R Z7320 u83 83) u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z159,Z3849,Z7692,Z159⟩,⟨Z1084,(R Z5016 u76 76),Z1084,Z1084⟩,⟨(R u40 Z1927 40),(R Z5986 u68 68),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2946 113),(R Z6880 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z349,(R Z4266 u86 86),Z349,Z349⟩,⟨Z1300,(R (R (R Z5320 u42 42) u86 86) u106 106),Z1300,Z1300⟩,⟨Z2109,(R Z6198 u82 82),Z2109,Z2109⟩,⟨(R u127 Z3165 127),Z7032,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z580,(R (R Z4663 u42 42) u106 106),Z580,Z580⟩,⟨Z1496,Z5510,Z1496,Z1496⟩,⟨(R (R Z2399 u106 106) u126 126),Z6551,(R (R Z2399 u106 106) u126 126),(R (R Z2399 u106 106) u126 126)⟩,⟨Z3372,(R Z7189 u82 82),Z3372,Z3372⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4869 u42 42) u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1735,(R (R Z5725 u42 42) u106 106),Z1735,Z1735⟩,⟨(R u116 (R u84 Z2692 84) 116),(R (R Z6758 u68 68) u82 82),(R u116 (R u84 Z2692 84) 116),(R u116 (R u84 Z2692 84) 116)⟩,⟨Z3614,Z7412,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3663,(R Z7567 u92 92),(R u1 Z12 1)⟩,⟨(R u15 Z766 15),(R (R Z4938 u76 76) u86 86),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1808,Z5774,Z1808,Z1808⟩,⟨(R u62 Z2755 62),(R (R Z6806 u68 68) u92 92),(R u62 Z2755 62),(R u62 Z2755 62)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5077 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z1957,(R Z6035 u82 82),Z1957,Z1957⟩,⟨(R Z3015 u106 106),(R Z6912 u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4402,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R Z5364 u86 86),Z1341,Z1341⟩,⟨Z2225,(R Z6278 u83 83),Z2225,Z2225⟩,⟨(R u63 Z3239 63),Z7071,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4749 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1517,Z5563,Z1517,Z1517⟩,⟨(R u113 Z2525 113),Z6674,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,(R (R Z7233 u82 82) u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3722,(R Z7633 u92 92),(R u1 Z36 1)⟩,⟨(R Z888 u20 20),(R Z4968 u76 76),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 Z1836 40),Z5835,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u63 Z2814 63),(R (R Z6827 u68 68) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z277,Z4018,Z277,Z277⟩,⟨Z1256,(R (R Z5120 u42 42) u106 106),Z1256,Z1256⟩,⟨Z2003,Z6099,Z2003,Z2003⟩,⟨(R u127 Z3063 127),Z6945,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z484 u42 42),Z4522,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1398,(R Z5388 u86 86),Z1398,Z1398⟩,⟨(R u112 Z2285 112),Z6418,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3264,(R Z7116 u92 92),Z3264,Z3264⟩⟩,⟨⟨Z697,(R (R (R Z4792 u42 42) u86 86) u106 106),Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5623,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2547 49),(R Z6723 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R Z7256 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3813,(R Z7658 u92 92),(R u1 Z100 1)⟩,⟨Z1049,(R Z4992 u76 76),Z1049,Z1049⟩,⟨Z1906,Z5935,Z1906,Z1906⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6850 u68 68),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u15 Z314 15),Z4142,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1288,Z5162,Z1288,Z1288⟩,⟨(R u40 Z2046 40),Z6155,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3109,Z6990,Z3109,Z3109⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4596 u42 42) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1467,Z5464,Z1467,Z1467⟩,⟨(R Z2344 u111 111),Z6494,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3323,Z7162,Z3323,Z3323⟩⟩,⟨⟨Z719,Z4844,Z719,Z719⟩,⟨(R Z1655 u92 92),(R (R Z5690 u42 42) u106 106),(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z6743 u68 68),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3566,(R (R Z7339 u83 83) u92 92),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3861,Z7725,(R Z165 u20 20)⟩,⟨Z1094,(R (R (R Z5022 u42 42) u76 76) u106 106),Z1094,Z1094⟩,⟨Z1931,(R Z5995 u68 68),Z1931,Z1931⟩,⟨(R u113 Z2955 113),Z6888,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z364,(R Z4282 u86 86),Z364,Z364⟩,⟨Z1304,(R Z5330 u86 86),Z1304,Z1304⟩,⟨(R Z2130 u106 106),(R Z6211 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u62 Z3188 62),(R Z7040 u82 82),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z587,Z4676,Z587,Z587⟩,⟨Z1501,Z5519,Z1501,Z1501⟩,⟨(R u112 Z2492 112),Z6566,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3378,(R Z7193 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z742 79),Z4880,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1759 u106 106),(R (R Z5733 u42 42) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2706 49),(R (R Z6763 u68 68) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3618,(R Z7424 u92 92),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R Z7577 u92 92),(R u65 Z21 65)⟩,⟨(R u112 (R u79 Z793 79) 112),(R (R Z4942 u76 76) u86 86),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1815,Z5790,Z1815,Z1815⟩,⟨(R u62 Z2771 62),(R Z6810 u68 68),(R u62 Z2771 62),(R u62 Z2771 62)⟩⟩,⟨⟨Z247,(R Z3911 u86 86),Z247,Z247⟩,⟨(R u88 Z1218 88),Z5093,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z1967,Z6062,Z1967,Z1967⟩,⟨(R u63 Z3024 63),(R (R Z6920 u83 83) u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4444 u42 42) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1351,(R Z5371 u86 86),Z1351,Z1351⟩,⟨(R Z2237 u111 111),(R Z6291 u83 83),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3247 63),(R Z7095 u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z671,Z4757,Z671,Z671⟩,⟨Z1527,(R (R Z5570 u42 42) u106 106),Z1527,Z1527⟩,⟨(R u113 Z2529 113),Z6687,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3458,(R Z7238 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,(R Z7638 u92 92),(R u1 Z40 1)⟩,⟨Z936,(R Z4974 u76 76),Z936,Z936⟩,⟨(R u116 Z1858 116),(R (R Z5844 u42 42) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u127 Z2840 127),(R Z6831 u68 68),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z288,Z4038,Z288,Z288⟩,⟨Z1262,(R (R Z5131 u42 42) u106 106),Z1262,Z1262⟩,⟨(R (R Z2025 u104 104) u111 111),Z6118,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3075,Z6966,Z3075,Z3075⟩⟩,⟨⟨(R Z506 u76 76),Z4534,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1406,(R (R (R Z5398 u42 42) u86 86) u106 106),Z1406,Z1406⟩,⟨Z2312,Z6446,Z2312,Z2312⟩,⟨(R u63 Z3269 63),Z7120,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z705,(R (R Z4806 u42 42) u106 106),Z705,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5636 u42 42) u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),(R Z6729 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3517,(R Z7270 u82 82),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3827,(R Z7665 u92 92),(R u1 Z104 1)⟩,⟨(R Z1070 u86 86),(R Z5004 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1918,(R Z5958 u68 68),Z1918,Z1918⟩,⟨Z2912,(R Z6855 u68 68),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4162 u42 42) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1292,(R (R Z5172 u42 42) u106 106),Z1292,Z1292⟩,⟨(R u40 Z2053 40),Z6167,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨Z3124,Z6995,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4630,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1478,(R (R Z5474 u42 42) u106 106),Z1478,Z1478⟩,⟨(R u62 Z2356 62),Z6531,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3327,Z7172,Z3327,Z3327⟩⟩,⟨⟨Z723,(R (R Z4852 u42 42) u106 106),Z723,Z723⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5709,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u116 (R u84 Z2680 84) 116),(R (R (R Z6748 u68 68) u82 82) u83 83),(R u116 (R u84 Z2680 84) 116),(R u116 (R u84 Z2680 84) 116)⟩,⟨Z3585,(R Z7351 u83 83),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3868,Z7736,(R u1 Z195 1)⟩,⟨(R Z1100 u24 24),(R Z5033 u76 76),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 Z1935 40),(R Z6007 u68 68),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2965,Z6892,Z2965,Z2965⟩⟩,⟨⟨(R u88 Z382 88),(R Z4302 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1308,(R Z5342 u86 86),Z1308,Z1308⟩,⟨Z2135,(R Z6226 u82 82),Z2135,Z2135⟩,⟨(R u62 Z3197 62),(R Z7044 u82 82),(R u62 Z3197 62),(R u62 Z3197 62)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4733 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1505,Z5533,Z1505,Z1505⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),Z6594,(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3395,(R Z7201 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4886 u42 42) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1763 u106 106),Z5753,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2719 49),(R (R Z6775 u68 68) u83 83),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R Z7432 u92 92),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,Z7596,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4947 u76 76) u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1820,(R (R Z5799 u42 42) u106 106),Z1820,Z1820⟩,⟨(R (R Z2801 u86 86) u126 126),(R Z6817 u68 68),(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩⟩,⟨⟨Z263,(R Z3986 u86 86),Z263,Z263⟩,⟨(R u88 Z1228 88),Z5103,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R Z1971 u104 104),Z6071,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u127 Z3045 127),(R Z6927 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z459,Z4482,Z459,Z459⟩,⟨Z1362,(R Z5376 u86 86),Z1362,Z1362⟩,⟨Z2242,Z6311,Z2242,Z2242⟩,⟨(R u127 Z3252 127),Z7106,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z689,Z4765,Z689,Z689⟩,⟨(R Z1547 u86 86),Z5599,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u113 Z2534 113),(R Z6713 u68 68),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3465,(R Z7243 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3746,(R Z7643 u92 92),(R u1 Z44 1)⟩,⟨(R Z941 u20 20),(R Z4981 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1893,Z5866,Z1893,Z1893⟩,⟨(R u127 Z2850 127),(R Z6837 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4070 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1268,Z5146,Z1268,Z1268⟩,⟨(R u40 Z2031 40),Z6130,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨Z3094,(R Z6972 u92 92),Z3094,Z3094⟩⟩,⟨⟨(R Z510 u106 106),Z4554,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R Z1415 u20 20),(R Z5415 u86 86),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2319,(R Z6470 u92 92),Z2319,Z2319⟩,⟨(R u127 Z3297 127),Z7126,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z710,Z4823,Z710,Z710⟩,⟨Z1625,(R (R Z5656 u42 42) u106 106),Z1625,Z1625⟩,⟨(R u113 Z2572 113),(R Z6733 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3536,(R Z7292 u82 82),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z146,Z3832,(R Z7683 u92 92),Z146⟩,⟨Z1075,(R Z5012 u76 76),Z1075,Z1075⟩,⟨Z1923,(R (R Z5966 u68 68) u83 83),Z1923,Z1923⟩,⟨(R u49 Z2929 49),(R Z6870 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4258 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1296,Z5190,Z1296,Z1296⟩,⟨(R Z2104 u42 42),(R (R Z6186 u82 82) u92 92),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3140 63),Z7000,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z568,(R (R Z4654 u42 42) u106 106),Z568,Z568⟩,⟨Z1482,(R (R Z5491 u42 42) u106 106),Z1482,Z1482⟩,⟨(R u112 Z2376 112),Z6539,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3353,(R (R Z7178 u82 82) u83 83),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z731 15),Z4860,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5715,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u116 (R u84 Z2688 84) 116),(R (R Z6753 u68 68) u82 82),(R u116 (R u84 Z2688 84) 116),(R u116 (R u84 Z2688 84) 116)⟩,⟨Z3594,(R Z7368 u83 83),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3876,Z7761,(R u1 Z207 1)⟩,⟨Z1142,(R (R (R Z5039 u42 42) u76 76) u106 106),Z1142,Z1142⟩,⟨(R u40 Z1939 40),(R Z6015 u68 68),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u62 Z2978 62),Z6900,(R u62 Z2978 62),(R u62 Z2978 62)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4342 u42 42) u106 106),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1321,(R Z5350 u86 86),Z1321,Z1321⟩,⟨Z2211,(R Z6234 u83 83),Z2211,Z2211⟩,⟨(R u62 Z3201 62),(R Z7051 u82 82),(R u62 Z3201 62),(R u62 Z3201 62)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4739 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u62 Z1509 62),Z5542,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u49 Z2509 49),Z6615,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3417,(R Z7218 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z752 79),(R Z4907 u76 76),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1787,(R (R Z5761 u42 42) u106 106),Z1787,Z1787⟩,⟨(R u113 Z2733 113),(R Z6783 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3641,Z7440,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,Z7459,(R u1 Z8 1)⟩,⟨(R u15 Z761 15),(R (R (R Z4914 u42 42) u76 76) u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1798,(R (R Z5769 u42 42) u106 106),Z1798,Z1798⟩,⟨(R u113 Z2745 113),(R Z6789 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3881,Z7789,(R u65 Z226 65)⟩,⟨(R u88 Z1165 88),(R Z5054 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z1949,Z6030,Z1949,Z1949⟩,⟨(R (R Z3012 u106 106) u126 126),(R Z6906 u82 82),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u1 Z426 1),Z4390,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1338 u82 82) u92 92),(R Z5358 u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2219,(R Z6262 u83 83),Z2219,Z2219⟩,⟨(R u63 Z3235 63),(R Z7067 u83 83),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1514,(R (R Z5552 u42 42) u106 106),Z1514,Z1514⟩,⟨(R u49 Z2515 49),Z6667,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,(R (R Z7229 u82 82) u92 92),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,Z7626,(R u65 Z31 65)⟩,⟨(R Z885 u20 20),(R (R (R Z4959 u42 42) u76 76) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 Z1829 40),(R (R Z5818 u42 42) u106 106),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2806,(R (R Z6823 u68 68) u92 92),Z2806,Z2806⟩⟩,⟨⟨Z272,Z4008,Z272,Z272⟩,⟨Z1242,Z5109,Z1242,Z1242⟩,⟨(R Z1976 u104 104),Z6087,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u127 Z3057 127),Z6937,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z480,Z4506,Z480,Z480⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R (R Z5383 u42 42) u86 86) u106 106),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨(R (R Z2264 u42 42) u48 48),Z6406,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u127 Z3259 127),(R Z7112 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z694,(R Z4788 u86 86),Z694,Z694⟩,⟨(R (R Z1552 u86 86) u126 126),Z5608,(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u113 Z2540 113),(R Z6720 u68 68),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3493,(R Z7249 u82 82),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3773,(R Z7650 u92 92),(R (R Z87 u68 68) u82 82)⟩,⟨Z1045,(R Z4988 u76 76),Z1045,Z1045⟩,⟨Z1900,(R Z5891 u83 83),Z1900,Z1900⟩,⟨(R u40 Z2873 40),(R Z6843 u68 68),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4114 u76 76),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1285,Z5155,Z1285,Z1285⟩,⟨(R u40 Z2040 40),Z6147,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z3100,(R Z6981 u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u15 Z518 15),Z4578,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R (R Z5447 u42 42) u106 106),Z1452,Z1452⟩,⟨Z2340,(R Z6487 u92 92),Z2340,Z2340⟩,⟨Z3319,Z7136,Z3319,Z3319⟩⟩,⟨⟨Z716,Z4838,Z716,Z716⟩,⟨(R Z1631 u24 24),(R (R Z5680 u42 42) u106 106),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2609 49),(R Z6739 u68 68),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3557,(R Z7331 u83 83),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,Z7695,(R Z162 u20 20)⟩,⟨Z1085,(R Z5018 u76 76),Z1085,Z1085⟩,⟨(R u40 Z1928 40),(R Z5989 u68 68),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u113 Z2947 113),(R Z6883 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z353,(R Z4270 u86 86),Z353,Z353⟩,⟨Z1301,(R Z5327 u86 86),Z1301,Z1301⟩,⟨Z2121,(R Z6202 u82 82),Z2121,Z2121⟩,⟨(R u127 Z3166 127),Z7036,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z581,(R (R Z4664 u42 42) u106 106),Z581,Z581⟩,⟨Z1497,Z5511,Z1497,Z1497⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6555,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3373,(R (R Z7190 u82 82) u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u15 Z738 15),Z4873,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R Z1736 u42 42),Z5729,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u116 (R u84 Z2693 84) 116),(R (R Z6759 u68 68) u82 82),(R u116 (R u84 Z2693 84) 116),(R u116 (R u84 Z2693 84) 116)⟩,⟨Z3615,Z7413,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3665,(R Z7568 u92 92),(R u1 Z18 1)⟩,⟨(R u79 Z786 79),(R (R Z4939 u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1812,Z5781,Z1812,Z1812⟩,⟨(R u62 Z2767 62),(R Z6807 u68 68),(R u62 Z2767 62),(R u62 Z2767 62)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5078 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z1958,(R Z6038 u83 83),Z1958,Z1958⟩,⟨(R (R Z3016 u106 106) u126 126),(R Z6915 u82 82),(R (R Z3016 u106 106) u126 126),(R (R Z3016 u106 106) u126 126)⟩⟩,⟨⟨(R u65 Z441 65),Z4410,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R Z5365 u86 86),Z1343,Z1343⟩,⟨Z2230,(R Z6286 u83 83),Z2230,Z2230⟩,⟨(R u63 Z3241 63),Z7072,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4753,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u62 Z1518 62),(R (R Z5566 u42 42) u106 106),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u113 Z2526 113),Z6682,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3454,(R (R Z7234 u82 82) u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,(R Z7634 u92 92),(R u1 Z37 1)⟩,⟨Z889,(R Z4969 u76 76),Z889,Z889⟩,⟨Z1846,(R (R Z5838 u42 42) u106 106),Z1846,Z1846⟩,⟨(R u63 Z2815 63),(R (R Z6828 u68 68) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z282,(R (R Z4022 u42 42) u106 106),Z282,Z282⟩,⟨Z1257,Z5125,Z1257,Z1257⟩,⟨Z2015,(R Z6102 u82 82),Z2015,Z2015⟩,⟨Z3068,(R Z6959 u92 92),Z3068,Z3068⟩⟩,⟨⟨(R Z485 u42 42),Z4524,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1400,(R (R (R Z5390 u42 42) u86 86) u106 106),Z1400,Z1400⟩,⟨(R (R Z2292 u76 76) u106 106),Z6430,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 (R u62 Z3265 62) 63),(R Z7117 u92 92),(R u63 (R u62 Z3265 62) 63),(R u63 (R u62 Z3265 62) 63)⟩⟩,⟨⟨Z702,(R Z4794 u86 86),Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5630,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2548 49),(R Z6725 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3500,(R Z7260 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3817,(R Z7659 u92 92),(R u1 Z101 1)⟩,⟨Z1063,(R (R (R Z4995 u42 42) u76 76) u106 106),Z1063,Z1063⟩,⟨Z1911,Z5947,Z1911,Z1911⟩,⟨(R u116 Z2896 116),(R Z6851 u68 68),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u15 Z317 15),Z4146,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1289,(R (R Z5165 u42 42) u106 106),Z1289,Z1289⟩,⟨(R u40 Z2049 40),Z6162,(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u116 Z3111 116),Z6991,(R u116 Z3111 116),(R u116 Z3111 116)⟩⟩,⟨⟨(R u79 Z550 79),Z4610,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1469,Z5465,Z1469,Z1469⟩,⟨(R Z2345 u111 111),Z6495,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3324,Z7165,Z3324,Z3324⟩⟩,⟨⟨Z720,Z4847,Z720,Z720⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5691 u42 42) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6744 u68 68),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3572,(R (R Z7341 u83 83) u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3863,Z7726,(R Z166 u20 20)⟩,⟨Z1095,(R Z5026 u76 76),Z1095,Z1095⟩,⟨Z1932,(R Z5998 u68 68),Z1932,Z1932⟩,⟨(R u113 Z2956 113),(R Z6889 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u40 Z366 40),(R (R (R Z4286 u42 42) u86 86) u106 106),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1305,(R (R (R Z5333 u42 42) u86 86) u106 106),Z1305,Z1305⟩,⟨(R Z2131 u106 106),(R Z6214 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u62 Z3194 62),(R (R Z7041 u82 82) u92 92),(R u62 Z3194 62),(R u62 Z3194 62)⟩⟩,⟨⟨Z588,Z4698,Z588,Z588⟩,⟨Z1502,Z5521,Z1502,Z1502⟩,⟨(R u112 Z2493 112),Z6567,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3380,(R Z7194 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z743 79),Z4881,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1760 u106 106),(R (R Z5735 u42 42) u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2707 49),(R (R (R Z6767 u68 68) u83 83) u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3619,(R Z7425 u92 92),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3689,Z7586,(R u65 Z22 65)⟩,⟨(R u112 (R u79 Z794 79) 112),(R (R Z4943 u76 76) u86 86),(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨Z1817,Z5793,Z1817,Z1817⟩,⟨(R u62 Z2773 62),(R Z6812 u68 68),(R u62 Z2773 62),(R u62 Z2773 62)⟩⟩,⟨⟨Z256,(R Z3974 u76 76),Z256,Z256⟩,⟨(R u88 (R u84 Z1225 84) 88),Z5094,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z1968,Z6063,Z1968,Z1968⟩,⟨(R u63 Z3025 63),(R Z6921 u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4458,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1355,(R Z5373 u86 86),Z1355,Z1355⟩,⟨(R Z2238 u111 111),Z6298,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u127 Z3248 127),Z7096,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z676,Z4758,Z676,Z676⟩,⟨Z1529,Z5572,Z1529,Z1529⟩,⟨(R u113 Z2530 113),Z6695,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3460,(R Z7239 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3733,(R Z7639 u92 92),(R u1 Z41 1)⟩,⟨Z937,(R Z4976 u76 76),Z937,Z937⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5845 u42 42) u106 106),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u127 Z2846 127),(R Z6833 u68 68),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z291,Z4042,Z291,Z291⟩,⟨Z1264,Z5136,Z1264,Z1264⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6121 u92 92),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3084,Z6969,Z3084,Z3084⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4542,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1407,(R (R (R Z5400 u42 42) u86 86) u106 106),Z1407,Z1407⟩,⟨Z2313,(R Z6450 u92 92),Z2313,Z2313⟩,⟨(R u63 Z3271 63),Z7122,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z707,Z4816,Z707,Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5650,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u116 (R u113 Z2568 113) 116),(R Z6730 u68 68),(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3521,(R Z7271 u82 82),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R Z7676 u92 92),(R u65 Z127 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5005 u42 42) u76 76) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1919,(R Z5959 u68 68),Z1919,Z1919⟩,⟨(R u49 Z2920 49),(R Z6857 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4164 u42 42) u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1293,(R (R Z5173 u42 42) u106 106),Z1293,Z1293⟩,⟨(R (R u40 Z2055 40) u48 48),(R (R Z6170 u82 82) u83 83),(R (R u40 Z2055 40) u48 48),(R (R u40 Z2055 40) u48 48)⟩,⟨(R u63 (R u62 Z3127 62) 63),Z6996,(R u63 (R u62 Z3127 62) 63),(R u63 (R u62 Z3127 62) 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4638,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1479,(R (R Z5481 u42 42) u106 106),Z1479,Z1479⟩,⟨(R u62 Z2358 62),Z6534,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3328,(R (R Z7173 u82 82) u83 83),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z726 15),Z4856,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5710 u42 42) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u116 (R u84 Z2682 84) 116),(R (R Z6749 u68 68) u82 82),(R u116 (R u84 Z2682 84) 116),(R u116 (R u84 Z2682 84) 116)⟩,⟨Z3589,(R Z7352 u83 83),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3873,Z7739,(R u1 Z199 1)⟩,⟨(R Z1102 u24 24),(R Z5034 u76 76),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u40 Z1936 40),(R Z6010 u68 68),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u62 Z2966 62),Z6895,(R u62 Z2966 62),(R u62 Z2966 62)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4306 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1309,(R Z5343 u86 86),Z1309,Z1309⟩,⟨Z2189,(R Z6227 u82 82),Z2189,Z2189⟩,⟨(R u62 Z3198 62),(R Z7045 u82 82),(R u62 Z3198 62),(R u62 Z3198 62)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4735 u76 76) u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1506,(R (R Z5535 u42 42) u106 106),Z1506,Z1506⟩,⟨(R u112 (R Z2503 u111 111) 112),Z6595,(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3397,(R (R Z7215 u82 82) u92 92),Z3397,Z3397⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4887 u42 42) u106 106),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1765,(R (R Z5754 u42 42) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2727 113),(R Z6780 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3635,(R Z7433 u92 92),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3697,Z7603,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4949 u76 76) u86 86),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1822,(R (R Z5800 u42 42) u106 106),Z1822,Z1822⟩,⟨(R Z2802 u86 86),(R (R Z6818 u68 68) u92 92),(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨Z264,Z3994,Z264,Z264⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5104,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z1972 u104 104),Z6078,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u127 Z3049 127),(R Z6930 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z460,(R (R Z4486 u42 42) u106 106),Z460,Z460⟩,⟨Z1364,(R Z5377 u86 86),Z1364,Z1364⟩,⟨Z2250,Z6319,Z2250,Z2250⟩,⟨(R u127 Z3253 127),(R Z7107 u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,Z4766,Z690,Z690⟩,⟨(R (R Z1548 u86 86) u126 126),Z5600,(R (R Z1548 u86 86) u126 126),(R (R Z1548 u86 86) u126 126)⟩,⟨(R u113 Z2535 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3467,(R Z7244 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3747,(R Z7644 u92 92),(R u1 Z45 1)⟩,⟨Z1023,(R Z4982 u76 76),Z1023,Z1023⟩,⟨Z1894,(R Z5875 u68 68),Z1894,Z1894⟩,⟨(R u127 Z2852 127),(R Z6838 u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z297 u86 86),(R Z4074 u76 76),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1271,Z5148,Z1271,Z1271⟩,⟨(R u40 Z2033 40),Z6131,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R Z3095 u52 52),(R Z6974 u92 92),(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4558,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1416 u20 20),Z5420,(R Z1416 u20 20),(R Z1416 u20 20)⟩,⟨Z2326,(R Z6474 u92 92),Z2326,Z2326⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7127,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z711,Z4827,Z711,Z711⟩,⟨(R Z1627 u24 24),Z5661,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2573 113),(R Z6735 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3538,(R Z7296 u83 83),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z150,Z3842,(R Z7684 u92 92),Z150⟩,⟨Z1081,(R Z5013 u76 76),Z1081,Z1081⟩,⟨Z1924,(R Z5970 u68 68),Z1924,Z1924⟩,⟨(R u49 Z2932 49),(R Z6873 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4259 u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1297,(R Z5313 u86 86),Z1297,Z1297⟩,⟨(R Z2105 u42 42),(R Z6190 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3162 127),Z7007,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z573,(R (R Z4656 u42 42) u106 106),Z573,Z573⟩,⟨Z1491,(R (R Z5492 u42 42) u106 106),Z1491,Z1491⟩,⟨(R u112 Z2378 112),Z6546,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3355,(R (R Z7179 u82 82) u83 83),Z3355,Z3355⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4861 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1712,(R (R Z5718 u42 42) u106 106),Z1712,Z1712⟩,⟨(R u116 (R u84 Z2689 84) 116),(R (R Z6754 u68 68) u82 82),(R u116 (R u84 Z2689 84) 116),(R u116 (R u84 Z2689 84) 116)⟩,⟨Z3595,(R Z7390 u83 83),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3877,Z7764,(R u1 Z211 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5040 u42 42) u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u40 Z1940 40),(R Z6022 u68 68),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u62 Z2983 62),(R (R Z6901 u82 82) u83 83),(R u62 Z2983 62),(R u62 Z2983 62)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4344 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1324,(R Z5352 u86 86),Z1324,Z1324⟩,⟨Z2212,(R Z6242 u83 83),Z2212,Z2212⟩,⟨(R u62 Z3202 62),(R Z7052 u82 82),(R u62 Z3202 62),(R u62 Z3202 62)⟩⟩,⟨⟨Z643,(R Z4740 u76 76),Z643,Z643⟩,⟨(R u62 Z1510 62),Z5543,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u49 Z2510 49),Z6622,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3418,(R Z7225 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z754 79),(R Z4908 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1788,Z5762,Z1788,Z1788⟩,⟨(R u113 Z2738 113),(R Z6784 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,Z7442,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31437 ok31437)
