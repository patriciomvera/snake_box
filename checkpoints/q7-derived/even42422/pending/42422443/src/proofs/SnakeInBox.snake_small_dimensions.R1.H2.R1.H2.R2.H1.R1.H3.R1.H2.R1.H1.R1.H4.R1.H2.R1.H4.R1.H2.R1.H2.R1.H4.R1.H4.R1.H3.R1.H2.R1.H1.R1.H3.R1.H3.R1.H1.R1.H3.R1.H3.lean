import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s23564 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9150666008041444212760) (lf 57349) (lf 57349)) (node (lf 12282355879) (lf 127550328922204) (lf 12282355879) (lf 12282355879)) (lf 14295916693) (lf 16846119099)) (node (node (lf 85771571798154) (lf 7822284280641524072506) (lf 85771571798154) (lf 85771571798154)) (node (lf 16443138197) (lf 93468420816916) (lf 16443138197) (lf 16443138197)) (lf 70925010313297) (lf 3162371)) (node (node (lf 10182981046450943836164) (lf 136354072559706) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 8389107741) (lf 108864268189756) (lf 8389107741) (lf 8389107741)) (lf 15772246187) (lf 3178821)) (node (node (lf 51131384569877) (lf 860288695306485802) (lf 51131384569877) (lf 51131384569877)) (node (lf 131405666967755) (lf 1099005860212703324) (lf 131405666967755) (lf 131405666967755)) (lf 68727597867109) (lf 3539321))) (node (node (node (lf 1105927) (lf 1277980) (lf 1105927) (lf 1105927)) (node (lf 15637880969) (lf 765686708007419912) (lf 15637880969) (lf 15637880969)) (lf 16711868629) (lf 141304224653501)) (node (node (lf 13892706443) (lf 116561118134336) (lf 13892706443) (lf 13892706443)) (node (lf 7010591510958326464662) (lf 81370035027988) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1990891) (lf 3490065)) (node (node (lf 10268893331) (lf 747672311309844488) (lf 10268893331) (lf 10268893331)) (node (lf 1564855) (lf 115462009143366) (lf 1564855) (lf 1564855)) (lf 110620845065368920025317422) (lf 3178833)) (node (node (lf 846763051944411276) (lf 14094426194) (lf 846763051944411276) (lf 846763051944411276)) (lf 62127843434513) (lf 16980549845) (lf 7822104113566684741648))) (node (node (node (lf 9739988966106397196292) (lf 1425454) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315365901) (lf 9002857859474782650376) (lf 7315365901) (lf 7315365901)) (lf 138003407855819) (lf 2105583)) (node (node (lf 114908697059465) (lf 1753174) (lf 114908697059465) (lf 114908697059465)) (node (lf 136901614297241) (lf 1062940778772856870) (lf 136901614297241) (lf 136901614297241)) (lf 15638257863) (lf 3408159)) (node (node (lf 31337759285257) (lf 747674510333100044) (lf 31337759285257) (lf 31337759285257)) (node (lf 1459221260487139332) (lf 134154512400466) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 13577312605488510992464) (lf 3342685)) (node (node (lf 1564827) (lf 1044940129259290680) (lf 1564827) (lf 1564827)) (lf 50033618231379) (lf 9150697582724241866934) (lf 7084252369413516525592))) (node (node (node (lf 5033517067) (lf 7822284278442500816950) (lf 5033517067) (lf 5033517067)) (node (lf 12550856883) (lf 108861046964236) (lf 12550856883) (lf 12550856883)) (lf 68725718556701) (lf 8658034801)) (node (node (lf 5570453523) (lf 123159664394326) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393259) (lf 114361155321906) (lf 138001394393259) (lf 138001394393259)) (lf 136355549880550) (lf 3326259)) (node (node (lf 6107389979) (lf 81370236354580) (lf 6107389979) (lf 6107389979)) (node (lf 58829174300683) (lf 945857082992246840) (lf 58829174300683) (lf 58829174300683)) (lf 1153054011597586640) (lf 3195245)) (node (node (lf 10805813401) (lf 108864469696582) (lf 10805813401) (lf 10805813401)) (lf 1089988771796639890) (lf 16712016057) (lf 9298023787849274884120)))) (node (node (node (node (lf 155655) (lf 6863008536317934354460) (lf 155655) (lf 155655)) (node (lf 15503646887) (lf 1099005865245966440) (lf 15503646887) (lf 15503646887)) (lf 1761367) (lf 70926889558125)) (node (node (lf 10470162573) (lf 116560715481146) (lf 10470162573) (lf 10470162573)) (node (lf 2007225) (lf 9932668948) (lf 2007225) (lf 2007225)) (lf 106390194929471084095471648) (lf 3260675)) (node (node (lf 10537312403) (lf 136355548954736) (lf 10537312403) (lf 10537312403)) (node (lf 139100906021021) (lf 12617220156) (lf 139100906021021) (lf 139100906021021)) (lf 13429788193594314408036) (lf 3293509)) (node (node (lf 85837127663780156267462668) (lf 1044940128319766570) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 131405666967695) (lf 13724918087124272316500) (lf 3391869))) (node (node (node (lf 4765048839) (lf 131951865233436) (lf 4765048839) (lf 4765048839)) (node (lf 3154468875) (lf 103363220307976) (lf 3154468875) (lf 3154468875)) (lf 16711868569) (lf 1153060609606975676)) (node (node (lf 7600842263877932630150) (lf 138551351017536) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653868811560468630) (lf 93469628776486) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7047258181) (lf 3277077)) (node (node (lf 12282159251) (lf 860285394489851912) (lf 12282159251) (lf 12282159251)) (node (lf 96718788228421268288241696) (lf 134153707094086) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 16175194287) (lf 3162451)) (node (node (lf 778273) (lf 1826908) (lf 778273) (lf 778273)) (lf 1513271052884099088) (lf 8121147447) (lf 100065222246416))) (node (node (node (lf 1188963496839159812) (lf 136351119769646) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11142328850567594852366) (lf 1062924286098636808) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 1126021967331868826) (lf 2056431)) (node (node (lf 114909770817673) (lf 2031736) (lf 114909770817673) (lf 114909770817673)) (node (lf 2039993) (lf 11409063978) (lf 2039993) (lf 2039993)) (lf 16577781959) (lf 3211559)) (node (node (lf 10268893333) (lf 891789698409218060) (lf 10268893333) (lf 10268893333)) (node (lf 1468229558850871302) (lf 129757942218856) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 132507192107241) (lf 3490145)) (node (node (lf 1564815) (lf 1044940129527726140) (lf 1564815) (lf 1564815)) (lf 12470512453668972421138) (lf 66528306077753) (lf 9150287705672744402968))) (node (node (node (lf 13624254603) (lf 116560447045686) (lf 13624254603) (lf 13624254603)) (node (lf 16308986035) (lf 127552744914956) (lf 16308986035) (lf 16308986035)) (lf 12839492374438441861148) (lf 8657969217)) (node (node (lf 14161191059) (lf 136355548954736) (lf 14161191059) (lf 14161191059)) (node (lf 9224227824150620029082) (lf 134152364916786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 7315742763) (lf 3440955)) (node (node (lf 14698127515) (lf 81370236551188) (lf 14698127515) (lf 14698127515)) (node (lf 12175328519692063694858) (lf 1098981670956597308) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 7718199347) (lf 3375473)) (node (node (lf 10805780625) (lf 1062958370959122502) (lf 10805780625) (lf 10805780625)) (lf 51132995625029) (lf 8389615723) (lf 117657945423896)))) (node (node (node (node (lf 1204363) (lf 9297978754052024352796) (lf 1204363) (lf 1204363)) (node (lf 1515687) (lf 630578720796672008) (lf 1515687) (lf 1515687)) (lf 14430134471) (lf 68727329235005)) (node (node (lf 5301723147) (lf 136351925076026) (lf 5301723147) (lf 5301723147)) (node (lf 1098981675520901268) (lf 115458653700116) (lf 1098981675520901268) (lf 1098981675520901268)) (lf 1153045214564843680) (lf 3350935)) (node (node (lf 117108525703317) (lf 8043744299713359953998) (lf 117108525703317) (lf 117108525703317)) (node (lf 16980091037) (lf 13288128580) (lf 16980091037) (lf 16980091037)) (lf 16108069098) (lf 3227975)) (node (node (lf 103914386186381) (lf 12819333180) (lf 103914386186381) (lf 103914386186381)) (lf 8781650092566125297862) (lf 136905641320661) (lf 3383707))) (node (node (node (lf 13355786375) (lf 116558702215196) (lf 13355786375) (lf 13355786375)) (node (lf 102266259726474) (lf 115457848393736) (lf 102266259726474) (lf 102266259726474)) (lf 16711950489) (lf 1056879)) (node (node (lf 44531361882121) (lf 123158187999296) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279136281) (lf 11140628518) (lf 66524279136281) (lf 66524279136281)) (lf 1892455) (lf 3424537)) (node (node (lf 14429905047) (lf 74773166587912) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231151800) (lf 134153975529546) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 16040911023) (lf 3293523)) (node (node (lf 86441664369572614215221262) (lf 15839256684) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (lf 132505178595473) (lf 16712130791) (lf 1179664))) (node (node (node (lf 83572548509830) (lf 138550143057966) (lf 83572548509830) (lf 83572548509830)) (node (lf 855780147877691534) (lf 6789068428839538032652) (lf 855780147877691534) (lf 855780147877691534)) (lf 68725987057755) (lf 2023615)) (node (node (lf 936836693155233932) (lf 119860592590926) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 16711622809) (lf 129753781469226) (lf 16711622809) (lf 16711622809)) (lf 1908841) (lf 3457325)) (node (node (lf 10268876937) (lf 76972190040076) (lf 10268876937) (lf 10268876937)) (node (lf 118211393151111) (lf 8707709977384637136946) (lf 118211393151111) (lf 118211393151111)) (lf 132507057856721) (lf 3195235)) (node (node (lf 4362346525) (lf 111057050353732) (lf 4362346525) (lf 4362346525)) (lf 133605361361107) (lf 136905775554793) (lf 100065759117336))) (node (node (node (lf 13624369291) (lf 136351656640566) (lf 13624369291) (lf 13624369291)) (node (lf 1089973376620322962) (lf 828739303424589836) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 778331) (lf 17249050849)) (node (node (lf 14161240211) (lf 119860592590926) (lf 14161240211) (lf 14161240211)) (node (lf 4362575931) (lf 111063023042616) (lf 4362575931) (lf 4362575931)) (lf 16040960235) (lf 3350935)) (node (node (lf 14698111115) (lf 12819152934) (lf 14698111115) (lf 14698111115)) (node (lf 128657491869899) (lf 1062958370958917700) (lf 128657491869899) (lf 128657491869899)) (lf 16577880275) (lf 3539313)) (node (node (lf 15100813457) (lf 111057050501194) (lf 15100813457) (lf 15100813457)) (lf 46734814781461) (lf 16980599027) (lf 136349643374616)))) (node (node (node (node (lf 4630585349) (lf 105563585773596) (lf 4630585349) (lf 4630585349)) (node (lf 15637733513) (lf 6936642379230459625480) (lf 15637733513) (lf 15637733513)) (lf 14430036119) (lf 114852675792889672121417788)) (node (node (lf 9731956871) (lf 9150566947541339553850) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 134150351650836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 942183) (lf 3326217)) (node (node (lf 1677910023) (lf 9298167937122211463254) (lf 1677910023) (lf 1677910023)) (node (lf 516151) (lf 15570108484) (lf 516151) (lf 516151)) (lf 7584211023) (lf 3195211)) (node (node (lf 6936696433977169445004) (lf 13289119814) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 8781650092016033906830) (lf 16443662549) (lf 5756068777307456864272))) (node (node (node (lf 13355901063) (lf 8855392004271011168284) (lf 13355901063) (lf 13355901063)) (node (lf 1053944579064422538) (lf 801715506637062152) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 136353804877976) (lf 974943)) (node (node (lf 10035389081661512728584) (lf 9298113881832055013440) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16711622839) (lf 134151559610406) (lf 16711622839) (lf 16711622839)) (lf 7449927719) (lf 3440925)) (node (node (lf 31337759301653) (lf 1044909887320743944) (lf 31337759301653) (lf 31337759301653)) (node (lf 178127595274309) (lf 134154378182736) (lf 178127595274309) (lf 178127595274309)) (lf 62129856946281) (lf 3178845)) (node (node (lf 1564833) (lf 97862910771250) (lf 1564833) (lf 1564833)) (lf 131955422773392) (lf 16577880247) (lf 136349106503696))) (node (node (node (lf 2885787659) (lf 102266795671606) (lf 2885787659) (lf 2885787659)) (node (lf 8781505959233624260750) (lf 97865930522636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 68725718605853) (lf 8658067577)) (node (node (lf 3422724115) (lf 131955623329876) (lf 3422724115) (lf 3422724115)) (node (lf 67623924949035) (lf 1062942977796112426) (lf 67623924949035) (lf 67623924949035)) (lf 136905372803303) (lf 3162419)) (node (node (lf 6789122479188201341064) (lf 860280997248581652) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 117661570228358) (lf 8560136028093227171896) (lf 117661570228358) (lf 117661570228358)) (lf 1153054011731837160) (lf 3178857)) (node (node (lf 6509830169) (lf 127556167467076) (lf 6509830169) (lf 6509830169)) (lf 120410953375891) (lf 17249018101) (lf 102264782405656))) (node (node (node (lf 1140957195) (lf 8855446061760190873654) (lf 1140957195) (lf 1140957195)) (node (lf 12685041813) (lf 1044912086343778316) (lf 12685041813) (lf 12685041813)) (lf 1827035) (lf 17249018049)) (node (node (lf 46731190542357) (lf 123159530176596) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860061) (lf 127555697705016) (lf 68723570860061) (lf 68723570860061)) (lf 16040943819) (lf 3473729)) (node (node (lf 15944730714125) (lf 1044926379995160614) (lf 15944730714125) (lf 15944730714125)) (node (lf 1053962173398212746) (lf 129749620588612) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 16309182643) (lf 3252619)) (node (node (lf 56628540203047) (lf 1044949469739343952) (lf 56628540203047) (lf 56628540203047)) (lf 64327672045589) (lf 16846315739) (lf 131951596797976))))) (node (node (node (node (node (lf 90117) (lf 95667980976156) (lf 90117) (lf 90117)) (node (lf 11745419399) (lf 129749620613212) (lf 11745419399) (lf 11745419399)) (lf 134704470319253) (lf 9298289549712696230074)) (node (node (lf 85771571798154) (lf 9150449853951027707962) (lf 85771571798154) (lf 85771571798154)) (node (lf 1548473) (lf 97866467393556) (lf 1548473) (lf 1548473)) (lf 53332555735073) (lf 3187075)) (node (node (lf 10182981046451145187332) (lf 138553095848026) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 12953559227) (lf 111063291478076) (lf 12953559227) (lf 12953559227)) (lf 9224444023324234301610) (lf 3195205)) (node (node (lf 51131384569869) (lf 860290894329774122) (lf 51131384569869) (lf 51131384569869)) (node (lf 114912858300559) (lf 9003074085033454960744) (lf 114912858300559) (lf 114912858300559)) (lf 68727597867093) (lf 3187075))) (node (node (node (lf 1006706695) (lf 113260167282716) (lf 1006706695) (lf 1006706695)) (node (lf 127555698213000) (lf 8707628889501600137224) (lf 127555698213000) (lf 127555698213000)) (lf 14430150809) (lf 139104664527037)) (node (node (lf 11745222791) (lf 123158187999296) (lf 11745222791) (lf 11745222791)) (node (lf 9076653869361651925158) (lf 1044916484390289428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16242262246) (lf 3522833)) (node (node (lf 10268893319) (lf 860280996443275272) (lf 10268893319) (lf 10268893319)) (node (lf 1564847) (lf 13288308806) (lf 1564847) (lf 1564847)) (lf 16175194347) (lf 3211601)) (node (node (lf 846764701413179532) (lf 14093639762) (lf 846764701413179532) (lf 846764701413179532)) (lf 62128917192721) (lf 1135043461982863572) (lf 7084252365015470014480))) (node (node (node (lf 1188959098322862084) (lf 113261375242286) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1351139265865924620) (lf 74772965261320) (lf 1351139265865924620) (lf 1351139265865924620)) (lf 120410684874907) (lf 2105567)) (node (node (lf 88520417976457) (lf 1785946) (lf 88520417976457) (lf 88520417976457)) (node (lf 1581241) (lf 97867943788586) (lf 1581241) (lf 1581241)) (lf 15638257831) (lf 3490079)) (node (node (lf 10330428900450345598996) (lf 12818939916) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630279) (lf 15570108508) (lf 1630279) (lf 1630279)) (lf 13577380161132323242064) (lf 3318163)) (node (node (lf 1826971) (lf 103360468910140) (lf 1826971) (lf 1826971)) (lf 12470512453668972429395) (lf 2039929) (lf 85772107743256))) (node (node (node (lf 9597722763) (lf 9298023804341949300790) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 111060070252556) (lf 12282388627) (lf 12282388627)) (lf 12839492374438441861204) (lf 8658034785)) (node (node (lf 10134659219) (lf 123159932829786) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109979) (lf 11946131506) (lf 138001260109979) (lf 138001260109979)) (lf 1925227) (lf 3424567)) (node (node (lf 10537361555) (lf 891794096455729172) (lf 10537361555) (lf 10537361555)) (node (lf 1486246157188972619) (lf 8707908139066776682552) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 7852679251) (lf 3244397)) (node (node (lf 10805813393) (lf 108858027245638) (lf 10805813393) (lf 10805813393)) (lf 1089990970819895442) (lf 9445854497302812360888) (lf 1245208)))) (node (node (node (node (lf 1161938600137375748) (lf 7084369465202851627036) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15503515783) (lf 5460866824533992112136) (lf 15503515783) (lf 15503515783)) (lf 12617996332616565440534) (lf 70926889558077)) (node (node (lf 1171471) (lf 136351925076026) (lf 1171471) (lf 1171471)) (node (lf 1548437) (lf 108861583835156) (lf 1548437) (lf 1548437)) (lf 12987084341976450596896) (lf 3285391)) (node (node (lf 117108525670547) (lf 138555109113976) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559197) (lf 127555966140476) (lf 12953559197) (lf 12953559197)) (lf 139104396091627) (lf 3342661)) (node (node (lf 85837127663781805736230924) (lf 12819251250) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 131405532717255) (lf 13724936101522781798484) (lf 3416479))) (node (node (node (lf 9597689991) (lf 136349911810076) (lf 9597689991) (lf 9597689991)) (node (lf 7181033515) (lf 9127362568) (lf 7181033515) (lf 7181033515)) (lf 16711950549) (lf 1153060609606910140)) (node (node (lf 1187857) (lf 113262583201856) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 8707628905994274553894) (lf 1515577) (lf 1515577)) (lf 7852630117) (lf 3293461)) (node (node (lf 14429642899) (lf 846751500964691976) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705601568) (lf 114362765934666) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16040943823) (lf 3195219)) (node (node (lf 221199) (lf 15570821224) (lf 221199) (lf 221199)) (lf 1513271053890756624) (lf 7986798647) (lf 102264245534736))) (node (node (node (lf 9731907719) (lf 116559910174766) (lf 9731907719) (lf 9731907719)) (node (lf 11142328850567594819598) (lf 1098953083654471688) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 1126021967331803290) (lf 2056415)) (node (node (lf 720655664502898824) (lf 2064508) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622809) (lf 114360618450986) (lf 16711622809) (lf 16711622809)) (lf 16577781927) (lf 3309863)) (node (node (lf 10268893321) (lf 909804096918732812) (lf 10268893321) (lf 10268893321)) (node (lf 1468229559387742214) (lf 134155988795496) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 132507192107217) (lf 3514795)) (node (node (lf 8191210140627507527822) (lf 1062952873400721468) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 120410953392339) (lf 13872528070710259515496) (lf 6715398552731947221016))) (node (node (node (lf 11476787339) (lf 117659958689846) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 129751768203276) (lf 16308920467) (lf 16308920467)) (lf 12839492374438441811996) (lf 8657838145)) (node (node (lf 12013723795) (lf 138554572243056) (lf 12013723795) (lf 12013723795)) (node (lf 9224227824150619963546) (lf 103366441533496) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 7449960491) (lf 3473723)) (node (node (lf 12550627475) (lf 1044940126843371540) (lf 12550627475) (lf 12550627475)) (node (lf 129207314800843) (lf 9002956967253887303740) (lf 129207314800843) (lf 129207314800843)) (lf 16577896691) (lf 3457393)) (node (node (lf 12953329817) (lf 1098987173548294214) (lf 12953329817) (lf 12953329817)) (lf 64327672045651) (lf 8389615707) (lf 119856968712216)))) (node (node (node (node (lf 9799024774) (lf 102265050841116) (lf 9799024774) (lf 9799024774)) (node (lf 1368201) (lf 8707493781512778776584) (lf 1368201) (lf 1368201)) (lf 16577650899) (lf 68726792364093)) (node (node (lf 5301723143) (lf 138550948364346) (lf 5301723143) (lf 5301723143)) (node (lf 1499191) (lf 9932865556) (lf 1499191) (lf 1499191)) (lf 843877) (lf 3178761)) (node (node (lf 14295441557) (lf 8265105228598277226574) (lf 14295441557) (lf 14295441557)) (node (lf 1135012671898730652) (lf 13959299140) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16913375466) (lf 3260743)) (node (node (lf 88521223348365) (lf 12617244732) (lf 88521223348365) (lf 88521223348365)) (lf 8191291231262545068174) (lf 16712114419) (lf 3408255))) (node (node (node (lf 11208351879) (lf 119857237147676) (lf 11208351879) (lf 11208351879)) (node (lf 128655344124075) (lf 127552476479496) (lf 128655344124075) (lf 128655344124075)) (lf 136354475983060) (lf 1056863)) (node (node (lf 10035172900632860393480) (lf 131954281152576) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 66524816023577) (lf 108862791794726) (lf 66524816023577) (lf 66524816023577)) (lf 7449944167) (lf 3490073)) (node (node (lf 7896026202252887867526) (lf 909801897895477256) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9445602264933595545760) (lf 13959397456) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040714415) (lf 3490133)) (node (node (lf 1319067) (lf 15838576735) (lf 1319067) (lf 1319067)) (lf 132506252353681) (lf 16712130775) (lf 113259361976336))) (node (node (node (lf 1138699) (lf 9298113871936450363438) (lf 1138699) (lf 1138699)) (node (lf 1071961176664260774) (lf 666609715228344332) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 53332555816989) (lf 1958111)) (node (node (lf 936836693155233928) (lf 123159127523406) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1531963) (lf 134151828045866) (lf 1531963) (lf 1531963)) (lf 66528037642341) (lf 3359023)) (node (node (lf 10805780617) (lf 1044912086343999500) (lf 10805780617) (lf 10805780617)) (node (lf 127007486173319) (lf 1062947375842820146) (lf 127007486173319) (lf 127007486173319)) (lf 141303419347153) (lf 3260771)) (node (node (lf 6509830173) (lf 114355585286212) (lf 6509830173) (lf 6509830173)) (lf 120410819158163) (lf 16712130805) (lf 100065759117336))) (node (node (node (lf 13624500363) (lf 138550679928886) (lf 13624500363) (lf 13624500363)) (node (lf 12685090995) (lf 846753701934104588) (lf 12685090995) (lf 12685090995)) (lf 778327) (lf 17249050817)) (node (node (lf 14161436819) (lf 136353267253326) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311931) (lf 114361557975096) (lf 68723839311931) (lf 68723839311931)) (lf 16846266603) (lf 3375425)) (node (node (lf 14698373275) (lf 91265841004582) (lf 14698373275) (lf 14698373275)) (node (lf 119860593516682) (lf 1062960569982206020) (lf 119860593516682) (lf 119860593516682)) (lf 16577880243) (lf 3178869)) (node (node (lf 15101075617) (lf 1044946171204460618) (lf 15101075617) (lf 15101075617)) (lf 64327135158293) (lf 16980599019) (lf 138548666662936)))) (node (node (node (node (lf 1409392645) (lf 7822284264148849655836) (lf 1409392645) (lf 1409392645)) (node (lf 1515657) (lf 666607517815701512) (lf 1515657) (lf 1515657)) (lf 118211661586583) (lf 139105067245805)) (node (node (lf 11745239183) (lf 8855446063959214129210) (lf 11745239183) (lf 11745239183)) (node (lf 100617327796375) (lf 6936804515414115024916) (lf 100617327796375) (lf 100617327796375)) (lf 1594336947366314084) (lf 3326221)) (node (node (lf 3691192343) (lf 9150666047623862812768) (lf 3691192343) (lf 3691192343)) (node (lf 516143) (lf 15838576708) (lf 516143) (lf 516143)) (lf 7584210991) (lf 3244363)) (node (node (lf 720662262378037388) (lf 13288333382) (lf 720662262378037388) (lf 720662262378037388)) (lf 1712209) (lf 139104933028053) (lf 7084234350616960499728))) (node (node (node (lf 13356032135) (lf 9298113862040845713436) (lf 13356032135) (lf 13356032135)) (node (lf 4093992973) (lf 846751501300236296) (lf 4093992973) (lf 4093992973)) (lf 136354475983000) (lf 115457138689183988937637950)) (node (node (lf 10035389081661512712200) (lf 9298276011418640646208) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 12953526455) (lf 6936804525309719674918) (lf 12953526455) (lf 12953526455)) (lf 6912794663) (lf 3490077)) (node (node (lf 31337759301641) (lf 1062924286098661384) (lf 31337759301641) (lf 31337759301641)) (node (lf 178126521409540) (lf 14093615186) (lf 178126521409540) (lf 178126521409540)) (lf 70926084186217) (lf 3244381)) (node (node (lf 1826977) (lf 97862910967858) (lf 1826977) (lf 1826977)) (lf 1080987069898670224) (lf 16577781975) (lf 138548129792016))) (node (node (node (lf 5033271307) (lf 9297996782744185028662) (lf 5033271307) (lf 5033271307)) (node (lf 1378133375436873746) (lf 101164465455116) (lf 1378133375436873746) (lf 1378133375436873746)) (lf 68725987057749) (lf 8658067569)) (node (node (lf 5570207763) (lf 136353669906516) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 101167015591986) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 16175145191) (lf 3195187)) (node (node (lf 1269787) (lf 12819005460) (lf 1269787) (lf 1269787)) (node (lf 126457663250566) (lf 8707755016679445807160) (lf 126457663250566) (lf 126457663250566)) (lf 1085498367919587536) (lf 3211625)) (node (node (lf 4362346513) (lf 127550328922180) (lf 4362346513) (lf 4362346513)) (lf 133605092909203) (lf 16712114409) (lf 8264979098121896673304))) (node (node (node (lf 1946296333) (lf 9298276005921082507318) (lf 1946296333) (lf 1946296333)) (node (lf 16443220147) (lf 1062926485121695756) (lf 16443220147) (lf 16443220147)) (lf 1827031) (lf 17248952545)) (node (node (lf 10182728842672787832836) (lf 131955623329876) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362575901) (lf 129754720993336) (lf 4362575901) (lf 4362575901)) (lf 16040943787) (lf 3506497)) (node (node (lf 33537319477269) (lf 1062940778773078054) (lf 33537319477269) (lf 33537319477269)) (node (lf 1695823) (lf 1062977062656868420) (lf 1695823) (lf 1695823)) (lf 9224480056519836713138) (lf 3424633)) (node (node (lf 56628540137479) (lf 1062963868517261392) (lf 56628540137479) (lf 56628540137479)) (lf 64327135043605) (lf 16846315707) (lf 136349643374616))))) (node (node (node (node (node (lf 155653) (lf 95667980976156) (lf 155653) (lf 155653)) (node (lf 15503581351) (lf 1062977068226936936) (lf 15503581351) (lf 15503581351)) (lf 16443416725) (lf 2072701)) (node (node (lf 9664831626) (lf 9298023806540972556346) (lf 9664831626) (lf 9664831626)) (node (lf 16443220153) (lf 101165002326036) (lf 16443220153) (lf 16443220153)) (lf 12986944728738600452128) (lf 3195139)) (node (node (lf 86321931657363) (lf 131956428636256) (lf 86321931657363) (lf 86321931657363)) (node (lf 12685107357) (lf 114361826410556) (lf 12685107357) (lf 12685107357)) (lf 1941613) (lf 3227973)) (node (node (lf 85837127663781805736280084) (lf 936842187357421610) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 131405666967751) (lf 66528306045013) (lf 3219847))) (node (node (node (lf 2617319431) (lf 116558702215196) (lf 2617319431) (lf 2617319431)) (node (lf 1400875) (lf 97865662087176) (lf 1400875) (lf 1400875)) (lf 16711950551) (lf 1153060609606975724)) (node (node (lf 13892706439) (lf 131954281152576) (lf 13892706439) (lf 13892706439)) (node (lf 9076653869361651925142) (lf 1044916484390486036) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7315726437) (lf 3178773)) (node (node (lf 12282175639) (lf 12818907144) (lf 12282175639) (lf 12282175639)) (node (lf 1581121) (lf 127556637229126) (lf 1581121) (lf 1581121)) (lf 16175194343) (lf 3244369)) (node (node (lf 270363) (lf 1564764) (lf 270363) (lf 270363)) (lf 1513271053890756686) (lf 2023543) (lf 85771570872336))) (node (node (node (lf 1188963496369373188) (lf 116559910174766) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 61026049777679) (lf 1062924286098440200) (lf 61026049777679) (lf 61026049777679)) (lf 1126021967331868874) (lf 2105535)) (node (node (lf 114908697043081) (lf 1835104) (lf 114908697043081) (lf 114908697043081)) (node (lf 16711688377) (lf 101166478721066) (lf 16711688377) (lf 16711688377)) (lf 16040911047) (lf 3522847)) (node (node (lf 10330428900450345598984) (lf 9396019212) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1468229559387799623) (lf 15838576732) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 13577380161132323209296) (lf 3408225)) (node (node (lf 1237135) (lf 891816086688284732) (lf 1237135) (lf 1237135)) (lf 12470404365078758055954) (lf 66528440393833) (lf 7822122132363240767512))) (node (node (node (lf 10403029131) (lf 1490998) (lf 10403029131) (lf 10403029131)) (node (lf 16308953267) (lf 114358605185036) (lf 16308953267) (lf 16308953267)) (lf 12839366271999406669852) (lf 8658034753)) (node (node (lf 10403094675) (lf 136354475212896) (lf 10403094675) (lf 10403094675)) (node (lf 7010609527555859234970) (lf 127555295051826) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7449976939) (lf 3359035)) (node (node (lf 10537361547) (lf 909808494965243924) (lf 10537361547) (lf 10537361547)) (node (lf 1486237360290619402) (lf 945859281344299068) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 7852679219) (lf 3211631)) (node (node (lf 12953329821) (lf 1044943978019749958) (lf 12953329821) (lf 12953329821)) (lf 1089990970954113170) (lf 2056315) (lf 113259898847256)))) (node (node (node (node (lf 1138823) (lf 7822239228152575868956) (lf 1138823) (lf 1138823)) (node (lf 100617059360903) (lf 76974940848136) (lf 100617059360903) (lf 100617059360903)) (lf 12618104422856248672278) (lf 68727329366109)) (node (node (lf 3154255887) (lf 116560715481146) (lf 3154255887) (lf 3154255887)) (node (lf 2007229) (lf 111060607123476) (lf 2007229) (lf 2007229)) (lf 17248821457) (lf 3318163)) (node (node (lf 14295408787) (lf 8043735292514105196622) (lf 14295408787) (lf 14295408787)) (node (lf 16980123837) (lf 129754989428796) (lf 16980123837) (lf 16980123837)) (lf 138554573168874) (lf 3162439)) (node (node (lf 86322065875085) (lf 12819300408) (lf 86322065875085) (lf 86322065875085)) (lf 113813078204559) (lf 13724936103172250566740) (lf 3539325))) (node (node (node (lf 10134560903) (lf 138548935098396) (lf 10134560903) (lf 10134560903)) (node (lf 102816082649227) (lf 108860778528776) (lf 102816082649227) (lf 102816082649227)) (lf 15101239449) (lf 1139548161054703804)) (node (node (lf 9346855575561) (lf 116561118134336) (lf 9346855575561) (lf 9346855575561)) (node (lf 35737953558553) (lf 101166210285606) (lf 35737953558553) (lf 35737953558553)) (lf 7315693637) (lf 3326229)) (node (node (lf 12282159239) (lf 860290892048072712) (lf 12282159239) (lf 12282159239)) (node (lf 11806492703664705568800) (lf 13556744266) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 16040943791) (lf 3227987)) (node (node (lf 778267) (lf 15570108511) (lf 778267) (lf 778267)) (lf 132506252353743) (lf 7986667575) (lf 105562780467216))) (node (node (node (lf 10268778631) (lf 123156980039726) (lf 10268778631) (lf 10268778631)) (node (lf 96218744414351) (lf 9003074032256896827400) (lf 96218744414351) (lf 96218744414351)) (lf 9224371956382669815962) (lf 2056383)) (node (node (lf 7674566190327676371080) (lf 116562057658446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12953526425) (lf 11409260586) (lf 12953526425) (lf 12953526425)) (lf 15503777959) (lf 3326247)) (node (node (lf 12416393367) (lf 936825694683004940) (lf 12416393367) (lf 12416393367)) (node (lf 12027736550504854511622) (lf 134156257230956) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 132507192074449) (lf 3539297)) (node (node (lf 2214830105) (lf 1062952873400983612) (lf 2214830105) (lf 2214830105)) (lf 133605092925651) (lf 13872528070710259515448) (lf 7084333434206809341976))) (node (node (node (lf 13624270987) (lf 123157516910646) (lf 13624270987) (lf 13624270987)) (node (lf 102816619585683) (lf 134149814779916) (lf 102816619585683) (lf 102816619585683)) (lf 1826911) (lf 17249050873)) (node (node (lf 14161207443) (lf 138555109113976) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 12348588088) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8255266859) (lf 3506491)) (node (node (lf 14698111123) (lf 1044916484390510612) (lf 14698111123) (lf 14698111123)) (node (lf 120410416439435) (lf 1062952873400959036) (lf 120410416439435) (lf 120410416439435)) (lf 16846332147) (lf 3482023)) (node (node (lf 15100813465) (lf 936859779543466058) (lf 15100813465) (lf 15100813465)) (lf 51132995624981) (lf 8389615675) (lf 123155503644696)))) (node (node (node (node (lf 872488965) (lf 7822257242551085383708) (lf 872488965) (lf 872488965)) (node (lf 1908903) (lf 81372987424776) (lf 1908903) (lf 1908903)) (lf 14430134423) (lf 114852675792889672658419772)) (node (node (lf 5301985295) (lf 9298113878533520130106) (lf 5301985295) (lf 5301985295)) (node (lf 31339772796967) (lf 127553281785876) (lf 31339772796967) (lf 31339772796967)) (lf 942181) (lf 3211529)) (node (node (lf 14295474325) (lf 8265123242996786741326) (lf 14295474325) (lf 14295474325)) (node (lf 532543) (lf 14093533252) (lf 532543) (lf 532543)) (lf 16913400045) (lf 3342663)) (node (node (lf 103914654638221) (lf 1564740) (lf 103914654638221) (lf 103914654638221)) (lf 8781650092566125297806) (lf 139104664576213) (lf 3506559))) (node (node (node (lf 13355835527) (lf 123155772080156) (lf 13355835527) (lf 13355835527)) (node (lf 128654538793098) (lf 129751499767816) (lf 128654538793098) (lf 128654538793098)) (lf 123159665344664) (lf 1007727)) (node (node (lf 10035389073414974177288) (lf 136352327729216) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1515703) (lf 114360350015526) (lf 1515703) (lf 1515703)) (lf 7047274567) (lf 3375389)) (node (node (lf 1253401) (lf 74773166784520) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151776) (lf 127557308317776) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 8855513644349823500462) (lf 3424599)) (node (node (lf 1319063) (lf 16376127604) (lf 1319063) (lf 1319063)) (lf 131956429430990) (lf 16712130743) (lf 116557896908816))) (node (node (node (lf 1006739467) (lf 8855446057362144362542) (lf 1006739467) (lf 1006739467)) (node (lf 1071961176664260750) (lf 91268860657676) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 68725718605909) (lf 1958079)) (node (node (lf 936836693155217544) (lf 138552290541646) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 33539064487979) (lf 8707691958588081111082) (lf 33539064487979) (lf 33539064487979)) (lf 1621357445551800420) (lf 3408175)) (node (node (lf 12416458905) (lf 1062926485121916940) (lf 12416458905) (lf 12416458905)) (node (lf 127008023044231) (lf 846777889579302968) (lf 127008023044231) (lf 127008023044231)) (lf 141303419314385) (lf 3309923)) (node (node (lf 2214797329) (lf 115455096930372) (lf 2214797329) (lf 2214797329)) (lf 133604958691475) (lf 16712130793) (lf 9297978751853001097240))) (node (node (node (lf 7453250302387237781643) (lf 136351656640566) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1515699) (lf 8707709956493916209164) (lf 1515699) (lf 1515699)) (lf 778319) (lf 17249018097)) (node (node (lf 7748434236364146507923) (lf 138552290541646) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124061) (lf 115461069619256) (lf 4094124061) (lf 4094124061)) (lf 15906726091) (lf 3408193)) (node (node (lf 8043618171440365453450) (lf 936839988334166054) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 128656686538890) (lf 1062963868517138500) (lf 128656686538890) (lf 128656686538890)) (lf 16846315731) (lf 3277173)) (node (node (lf 8265006124671490523280) (lf 1062960569982378058) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 64327672045637) (lf 16980599003) (lf 113259898847256)))) (node (node (node (node (lf 4630618117) (lf 8855301932278463594524) (lf 4630618117) (lf 4630618117)) (node (lf 1908921) (lf 93467615510536) (lf 1908921) (lf 1908921)) (lf 9076798001593970114710) (lf 139105067180221)) (node (node (lf 13892722831) (lf 1572928) (lf 13892722831) (lf 13892722831)) (node (lf 135801968418983) (lf 828743701471100948) (lf 135801968418983) (lf 135801968418983)) (lf 1925351) (lf 3375377)) (node (node (lf 5838675991) (lf 630578720997998600) (lf 5838675991) (lf 5838675991)) (node (lf 1581247) (lf 16375513156) (lf 1581247) (lf 1581247)) (lf 7449960527) (lf 3260747)) (node (node (lf 846764701413228692) (lf 13556768842) (lf 846764701413228692) (lf 846764701413228692)) (lf 62128917192783) (lf 16980582645) (lf 83572547584016))) (node (node (node (lf 7305658333200028598407) (lf 9150422825756193669166) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7315365931) (lf 846751502910849032) (lf 7315365931) (lf 7315365931)) (lf 136354475966616) (lf 2105595)) (node (node (lf 79724190736521) (lf 1687630) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416639129) (lf 7305739406784581795878) (lf 12416639129) (lf 12416639129)) (lf 16040927463) (lf 3522845)) (node (node (lf 18143619751945) (lf 1098983321566609416) (lf 18143619751945) (lf 18143619751945)) (node (lf 178127595151364) (lf 127557442535506) (lf 178127595151364) (lf 178127595151364)) (lf 62129722695761) (lf 3277149)) (node (node (lf 1269911) (lf 1044940128856637490) (lf 1269911) (lf 1269911)) (lf 131956429430928) (lf 16577781943) (lf 116557896908816))) (node (node (node (lf 2885804043) (lf 105565330604086) (lf 2885804043) (lf 2885804043)) (node (lf 1378164161762451474) (lf 103363488743436) (lf 1378164161762451474) (lf 1378164161762451474)) (lf 53332555767837) (lf 8658067553)) (node (node (lf 3422773267) (lf 138552693194836) (lf 3422773267) (lf 3422773267)) (node (lf 103916399648939) (lf 103366038880306) (lf 103916399648939) (lf 103916399648939)) (lf 16712016103) (lf 3277107)) (node (node (lf 3959660571) (lf 9932890132) (lf 3959660571) (lf 3959660571)) (node (lf 126458200121478) (lf 8707773031077955321912) (lf 126458200121478) (lf 126458200121478)) (lf 1153054011731837136) (lf 3309929)) (node (node (lf 6509830161) (lf 129749620613188) (lf 6509830161) (lf 6509830161)) (lf 1089990970954121427) (lf 16712114361) (lf 105563317338136))) (node (node (node (lf 9887580933094851559428) (lf 105565599039546) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1466517) (lf 8707908114877520871436) (lf 1466517) (lf 1466517)) (lf 1827023) (lf 17248952513)) (node (node (lf 10182981046451145187346) (lf 138552693194836) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 8389140541) (lf 134152767569976) (lf 8389140541) (lf 8389140541)) (lf 16846250187) (lf 3522881)) (node (node (lf 33537050976269) (lf 12819185706) (lf 33537050976269) (lf 33537050976269)) (node (lf 44535523139655) (lf 1099005860212703300) (lf 44535523139655) (lf 44535523139655)) (lf 2007157) (lf 3449251)) (node (node (lf 1324087980348203014) (lf 115455097012306) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 12544308438262509879316) (lf 16846250203) (lf 138548666662936))))) (node (node (node (node (node (lf 90119) (lf 7822203199355556839452) (lf 90119) (lf 90119)) (node (lf 12282290311) (lf 1062977062656868447) (lf 12282290311) (lf 12282290311)) (lf 134154714497172) (lf 68727732084845)) (node (node (lf 10470137994) (lf 1523770) (lf 10470137994) (lf 10470137994)) (node (lf 1515669) (lf 103364025614356) (lf 1515669) (lf 1515669)) (lf 12987084341976450695200) (lf 3219847)) (node (node (lf 10268876947) (lf 138553498501216) (lf 10268876947) (lf 10268876947)) (node (lf 16980091067) (lf 115461338054716) (lf 16980091067) (lf 16980091067)) (lf 8389533805) (lf 3260741)) (node (node (lf 85837127663781805736280076) (lf 945860936517435434) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 114912858267791) (lf 13724936103172250681428) (lf 3375485))) (node (node (node (lf 4764803079) (lf 123155772080156) (lf 4764803079) (lf 4764803079)) (node (lf 3959808043) (lf 101164197019656) (lf 3959808043) (lf 3959808043)) (lf 15101255833) (lf 9445872513900345131196)) (node (node (lf 13892968591) (lf 136352327729216) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651826838) (lf 9003056024455457079316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7852597349) (lf 3195157)) (node (node (lf 14429659287) (lf 9127583752) (lf 14429659287) (lf 14429659287)) (node (lf 11806208975238779568160) (lf 129755660517446) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16175194319) (lf 3293521)) (node (node (lf 270351) (lf 778332) (lf 270351) (lf 270351)) (lf 1513262256791076880) (lf 8121147479) (lf 95667175669776))) (node (node (node (lf 1188963496839159814) (lf 123156980039726) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11142112669538808283150) (lf 1098953083654275080) (lf 11142112669538808283150) (lf 11142112669538808283150)) (lf 999919527894007962) (lf 2056439)) (node (node (lf 114909770817677) (lf 1966192) (lf 114909770817677) (lf 114909770817677)) (node (lf 1515673) (lf 103365502009386) (lf 1515673) (lf 1515673)) (lf 16040911015) (lf 3162407)) (node (node (lf 84122774184073) (lf 76972189843468) (lf 84122774184073) (lf 84122774184073)) (node (lf 1468220762757849094) (lf 16375513180) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 13577380161132188991568) (lf 3473761)) (node (node (lf 1564823) (lf 103360469106748) (lf 1564823) (lf 1564823)) (lf 12470512451469814947858) (lf 66528440295481) (lf 8264843990133075312664))) (node (node (node (lf 11476770955) (lf 113261912113206) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 9395994636) (lf 12550824083) (lf 12550824083)) (lf 105181121531399715726983196) (lf 8657969249)) (node (node (lf 12013707411) (lf 138553498501216) (lf 12013707411) (lf 12013707411)) (node (lf 9224227824150620029098) (lf 129754318340146) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 7315742795) (lf 3391803)) (node (node (lf 12550643867) (lf 945837291984273428) (lf 12550643867) (lf 12550643867)) (node (lf 1486246156383641610) (lf 1062952873400762428) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 8255332403) (lf 3285391)) (node (node (lf 15100813469) (lf 1044943972181205062) (lf 15100813469) (lf 15100813469)) (lf 1744981) (lf 8389615731) (lf 116558433779736)))) (node (node (node (node (lf 1204359) (lf 9150404801462079504412) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 6936606350433440595976) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 12618104422856248573974) (lf 68727329366077)) (node (node (lf 5301739535) (lf 131953878499386) (lf 5301739535) (lf 5301739535)) (node (lf 2007189) (lf 114359142055956) (lf 2007189) (lf 2007189)) (lf 15101206689) (lf 3326211)) (node (node (lf 10537345173) (lf 8265096221399022469198) (lf 10537345173) (lf 10537345173)) (node (lf 139101174472861) (lf 134153036005436) (lf 139101174472861) (lf 139101174472861)) (lf 138554573168874) (lf 3211591)) (node (node (lf 103914386186389) (lf 12348809272) (lf 103914386186389) (lf 103914386186389)) (lf 131405532717199) (lf 139104933028083) (lf 3359103))) (node (node (node (lf 11208302727) (lf 113260167282716) (lf 11208302727) (lf 11208302727)) (node (lf 129205167055019) (lf 114358336749576) (lf 129205167055019) (lf 129205167055019)) (lf 16711852185) (lf 1153060609204256956)) (node (node (lf 44531361898509) (lf 119859653066816) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524816023607) (lf 103365233573926) (lf 66524816023607) (lf 66524816023607)) (lf 7852564549) (lf 3375385)) (node (node (lf 14429642887) (lf 846751503112175624) (lf 14429642887) (lf 14429642887)) (node (lf 869299194305118368) (lf 127556905664586) (lf 869299194305118368) (lf 869299194305118368)) (lf 16040911055) (lf 3277139)) (node (node (lf 778263) (lf 15838576703) (lf 778263) (lf 778263)) (lf 123709085573265) (lf 16712130803) (lf 105562780467216))) (node (node (node (lf 10268844169) (lf 136351119769646) (lf 10268844169) (lf 10268844169)) (node (lf 131403384971407) (lf 81373255860236) (lf 131403384971407) (lf 131403384971407)) (lf 53332555817045) (lf 2023663)) (node (node (lf 936828446616682632) (lf 117661569302606) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 136902151184537) (lf 127554758180906) (lf 136902151184537) (lf 136902151184537)) (lf 9076870068535266164902) (lf 3375405)) (node (node (lf 88520954912905) (lf 945832893937762316) (lf 88520954912905) (lf 88520954912905)) (node (lf 127008023109831) (lf 846774592655032370) (lf 127008023109831) (lf 127008023109831)) (lf 141303419347177) (lf 3162467)) (node (node (lf 2214830097) (lf 108858027065412) (lf 2214830097) (lf 2214830097)) (lf 118211795902611) (lf 13872528070710259417144) (lf 95667712540696))) (node (node (node (lf 11476885643) (lf 131953610063926) (lf 11476885643) (lf 11476885643)) (node (lf 133603213598867) (lf 6936804511016068513804) (lf 133603213598867) (lf 133603213598867)) (lf 794719) (lf 17249050865)) (node (node (lf 12013756563) (lf 116562057658446) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 108863999754296) (lf 1548349) (lf 1548349)) (lf 7181262891) (lf 3522875)) (node (node (lf 12550627467) (lf 1062930883168428052) (lf 12550627467) (lf 12550627467)) (node (lf 129206509461643) (lf 8707908141265799938108) (lf 129206509461643) (lf 129206509461643)) (lf 16443662547) (lf 3506545)) (node (node (lf 12953329809) (lf 945866978798223434) (lf 12953329809) (lf 12953329809)) (lf 64327135158341) (lf 8255135803) (lf 131951596797976)))) (node (node (node (node (lf 1409359877) (lf 105563585773596) (lf 1409359877) (lf 1409359877)) (node (lf 12416508041) (lf 6789068426640514777096) (lf 12416508041) (lf 12416508041)) (lf 16577650887) (lf 114852675792889672658288700)) (node (node (lf 9731956875) (lf 8265105217603160948794) (lf 9731956875) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 129752305074196) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 876647) (lf 3293449)) (node (node (lf 954848893111279762) (lf 8265123247394833252438) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 516155) (lf 753732) (lf 516155) (lf 516155)) (lf 1957999) (lf 3162443)) (node (node (lf 103914386137229) (lf 778308) (lf 103914386137229) (lf 103914386137229)) (lf 8781650092566125265038) (lf 16980549875) (lf 3539327))) (node (node (node (lf 11208417415) (lf 138548935098396) (lf 11208417415) (lf 11208417415)) (node (lf 128655344099466) (lf 134149546344456) (lf 128655344099466) (lf 128655344099466)) (lf 1117015867253227672) (lf 1007711)) (node (node (lf 10035389081661512728588) (lf 138551351017536) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12416639129) (lf 129753513033766) (lf 12416639129) (lf 12416639129)) (lf 7047274535) (lf 3391773)) (node (node (lf 13745439023113) (lf 1044940126038065160) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620231119008) (lf 129756331606096) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1974385) (lf 3490135)) (node (node (lf 1319055) (lf 16375513183) (lf 1319055) (lf 1319055)) (lf 123159329751184) (lf 16577880279) (lf 123154966773776))) (node (node (node (lf 1812045835) (lf 7084387493895012302902) (lf 1812045835) (lf 1812045835)) (node (lf 1071961176664227982) (lf 93467883945996) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 51133398294557) (lf 9445859000902036996286)) (node (node (lf 1204243) (lf 123159530176596) (lf 1204243) (lf 1204243)) (node (lf 32439015923739) (lf 8707709972986590625834) (lf 32439015923739) (lf 32439015923739)) (lf 1621361843598311524) (lf 3457327)) (node (node (lf 12416393353) (lf 747678908379611156) (lf 12416393353) (lf 12416393353)) (node (lf 126458200178887) (lf 846777891189915704) (lf 126458200178887) (lf 126458200178887)) (lf 9445818464107210014928) (lf 3342691)) (node (node (lf 4362346521) (lf 6376095812) (lf 4362346521) (lf 4362346521)) (lf 133605361377491) (lf 141303956283625) (lf 7084387477402337886232))) (node (node (node (lf 1155085) (lf 9298113876334496874550) (lf 1155085) (lf 1155085)) (node (lf 1548467) (lf 76971988516876) (lf 1548467) (lf 1548467)) (lf 1843423) (lf 17249018081)) (node (node (lf 1220629) (lf 119860995244116) (lf 1220629) (lf 1220629)) (node (lf 8389107771) (lf 12348784696) (lf 8389107771) (lf 8389107771)) (lf 15906726059) (lf 3440961)) (node (node (lf 1286173) (lf 91265841201190) (lf 1286173) (lf 1286173)) (node (lf 128657491845258) (lf 127550328897604) (lf 128657491845258) (lf 128657491845258)) (lf 16846315699) (lf 3309941)) (node (node (lf 1368103) (lf 114355585384528) (lf 1368103) (lf 1368103)) (lf 51132995510293) (lf 16980598971) (lf 119856968712216)))) (node (node (node (node (lf 4630683653) (lf 9150449837458353291292) (lf 4630683653) (lf 4630683653)) (node (lf 1908873) (lf 6936741458422261956616) (lf 1908873) (lf 1908873)) (lf 15101255893) (lf 141304224719085)) (node (node (lf 11745222795) (lf 113262583201856) (lf 11745222795) (lf 11745222795)) (node (lf 135801968320663) (lf 9002857866071852417044) (lf 135801968320663) (lf 135801968320663)) (lf 1990887) (lf 3457297)) (node (node (lf 5838921751) (lf 666607518017028104) (lf 5838921751) (lf 5838921751)) (node (lf 1564859) (lf 114362497499206) (lf 1564859) (lf 1564859)) (lf 7449731119) (lf 3293515)) (node (node (lf 846764701413228684) (lf 13959422032) (lf 846764701413228684) (lf 846764701413228684)) (lf 53331750412305) (lf 16712114389) (lf 83572547584016))) (node (node (node (lf 1122313) (lf 105564793733166) (lf 1122313) (lf 1122313)) (node (lf 7315218445) (lf 8707709954294892953608) (lf 7315218445) (lf 7315218445)) (lf 51133398278219) (lf 2105591)) (node (node (lf 114908697059469) (lf 1736788) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622839) (lf 8707691956389057855526) (lf 16711622839) (lf 16711622839)) (lf 16577798375) (lf 3359007)) (node (node (lf 31338296188949) (lf 666609717040283660) (lf 31338296188949) (lf 31338296188949)) (node (lf 1459221260487139332) (lf 129756465823826) (lf 1459221260487139332) (lf 1459221260487139332)) (lf 13577380161132323242088) (lf 3293533)) (node (node (lf 1269903) (lf 891813887665029176) (lf 1269903) (lf 1269903)) (lf 1728595) (lf 16577650871) (lf 6715317487938654404632))) (node (node (node (lf 2885902347) (lf 105565330604086) (lf 2885902347) (lf 2885902347)) (node (lf 1378164162030886930) (lf 9395798028) (lf 1378164162030886930) (lf 1378164162030886930)) (lf 68725987057693) (lf 8658067521)) (node (node (lf 5570256915) (lf 119861129461846) (lf 5570256915) (lf 5570256915)) (node (lf 103916399583387) (lf 11945934898) (lf 103916399583387) (lf 103916399583387)) (lf 16712081641) (lf 3309875)) (node (node (lf 6107144219) (lf 846758100181942292) (lf 6107144219) (lf 6107144219)) (node (lf 1035945575865442438) (lf 8707800052675719594040) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1153054011731804368) (lf 3342697)) (node (node (lf 6510092321) (lf 909835982755938374) (lf 6510092321) (lf 6510092321)) (lf 981902380739747986) (lf 17249018089) (lf 105563317338136))) (node (node (node (lf 86321394720907) (lf 105565599039546) (lf 86321394720907) (lf 86321394720907)) (node (lf 2007219) (lf 91269397528596) (lf 2007219) (lf 2007219)) (lf 1843297) (lf 17248821441)) (node (node (lf 10182981044251920580612) (lf 123159932829786) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311901) (lf 12617023548) (lf 68723839311901) (lf 68723839311901)) (lf 16846250155) (lf 3547567)) (node (node (lf 51129237020685) (lf 11409285162) (lf 51129237020685) (lf 51129237020685)) (node (lf 114912858300615) (lf 1099008059235991620) (lf 114912858300615) (lf 114912858300615)) (lf 68727597867123) (lf 3506553)) (node (node (lf 1324114369164140550) (lf 1062964968028889170) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 16443416787) (lf 16846250171) (lf 8855446045267516456984))))))
set_option maxRecDepth 524288 in
private def p23564 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xcb2124c31b04911226237848885330c6414c424b8636092a123c31b048d0ca618a8328864f0c5419346bf8dfe1afa37ec6ff0df91bbe37f86ee8d471bfc35141b18e9606c2378c74b0e651aee3a586ba8d431d2c35046b38e961aca005c6f100151a6e378869a8d331bc434c46e18de21b8239fc7430e7d1c9e3a187268e631d0c398476b8eda1daa36bc76d0dad1b463b686d08e6b1df439a47678f161e22373c78b0dcd1d4e3c887528d1f1e4434746e58f221b923b2c7670ee91cf63b3873c8e771de439d47258ef21c9238dc7790e3514863c285208e471e14391474f8f061d3a340c7830d011ca63c187288c771e5c31d47578f2618ea3aac7950c751d4e3c7863a8a431d94290449b8ea6126a3a8c75109351d3e3a7849a8d8b1d5c24d46c38eaa126a0d8c6c303611afe36281b08d1f1afc0d8400b8d1e002a344c68900151a16342800a8d031a0400542db862e0b6a206c4730819102e239840a881f11cc207448788de121a242c46f090931be23c8c6e98d3077c6344a1b863e286a5e1c47917850cce18e8332866f07cc19b4c4d863e31325f7c66b17dd0f4623c83d0978b0c8c5e24bbd863e2ef2129c32304a50e6623e8398888b11e4222439388fa0e4a1c8c47d07210e5e23e839685470c8415142a786420a9a154c32105510bb618f82ec85cf0c7c17342e5863e0b925cac06b1729107623d841c85430c8415042a586420a92198c31d06610cbe18e832e889b11e4226444988f21122223c479088d112e23c844a892311dc248430f83ca0c3a5e8c32117a11ac63be86b08d831b040d84c81803e0cfa63fcb6b02011cde3a587368dc71df43714c7d8a52156263dc1e901a531e62c4833f18ef1c243bb4c7581b23092639c6ab0eed132e26584c30bc531c628584a298df05c45e14c6d8bee17c41384c6b8146027c0094c6988de19ac2434c6795262c240be8a6698cb17d43144c618646026c5e246bd8dfe1af262fc1df18bd28f60f48158943717dc173448b88de122a50cc5250a46128a508c321024a0a823bdc77d0ef5282e50c8a110302060c5054a11943605f45084a199432283c0bf8a3c984b007c07f8b6b984a0cfa5b4c57918c12a7e54f8b6b07e22da2631cb1d15320fc45a04c6181e60f8262fc46f0cd6121c5f8832a98bb140425142e9863e0ba262dc1b3037a056262ccc5103c206f40ce4c5781d20f8a62ac47b08ee10da629c47908f60f72263c4cb098e195a628c1e102b1220e17a82fb1105313e07483e0989b17dc1744be98cde2fa2199c6730665312e25a802709ae0114624c75d0d2f1d0c34b4bad89820d6a369cbad0da5311e046824a85d70c7c1754c45863e17dc1754c438a0201cc11b42578646095a620c31d03ca0cba61fca5714ba08f45354c3d8952135a61dc253187314c429684a2986f1ec403d8820866f19fc19b4c3589520cfa619c211054a083a618ca270162296a617c65b0c2d30b600e8c2b895a0d02384c7430e111aae3a186aa985305fc613cbcd17ca309638586ad8de21ab2301c49d093e180a611c31d0cfe07cc1994c218cfe07cc19a4c1f8a360c6c0468248861f0c3c60ec6730669306e28d85070a8530660f78334982f12b419e4c158db21a92609cc030cda195a483c1f117fd096612c806d014e0dd236cc7830db103562838906819f03540db80ce819b0274066429786320a5a608c6950e052fbe18a8bee981f006419e4c0d80d20dca605c16902ca0dca604c47b1742004c0b181ca980f1e443694c058e8a1ade3c586b6980717cc600c5f109452ffe04d80d297fb01a41ba4bfb89fa0dc42fc84a297f30c7419b4bf78bea18aa1cac47d014e0e525fac06906ed0f462fc83d108912fce27a851097e31bec3a4c74b0e912fbe0ef832c97db2edc0094beb863e17fc5f4c5230cad2f9e0f983368347026c0f780ca834306840d981a297cb0fec06c810097c712ec014834a8d2b1e1434a4be18a5215725efc5f70cad2f76337862497b71a0c3804bd98c1a0fe42c54bd7810206340c981ca8ec71de43b14bd5832a030c0404bd38c1e162a345c68b0eea162a5e8c5bf02620a9238bc7170f061c025e7c00d00c60314028814f028e072a5e6c4af003e0fec1a04bcb8a9e152432b46a987e6036c08045d78ece1aa22e8c5d10bae195a5e4c6b30e961dfa5e3c5270ab92f162948256978717d42244bc180ce02022efc4e10ac317542ef86568ab7156c3208560977f14040398374977b17fc1734bbb892e13525dcc00517612ede07280e303952ed636c87830ee52ea626b86c797521b1a1cac5330729095619182548c5f11f429983988c5b18b431e862e976700e40094bb18aca09725d7c125056e0562366c47d07291a4634886cc975b1e443b4470d8f061c5a341c6830e192eae3868ba98f061d625d3c70f0e312e9609381ca8e5f1a2c397475b896a0d22343c6870eb51c7e2b2825e8dbb1a2c36e470f8d0e1c3a364c7850d91094619182508d1b1a3438f4ba38f061b1a34fc76d0d3d2e86095812f00252e7e096812900252e76091812100250cd618e8334973717d40b484489733023405c432b862a0caa5cbc04b00252e561268230972706d40de819e972305940b48376971f06dc0df819e971b2c3429e8b0a97172b9c29e8ae49713231c46283a30f612e1e019803703952e16120823d14ad) (q (ReplayFast.packedGroup 6 0x25c410a822a90e30ab415988709393065c04349c18bb613824ccc5510a2125ae00c833f1822010a115c22b12e11d7e1ff83e084b7006438587030d321a1c02282b1187908ae4d5896b132a08444c68d5304b608443af89bd045520f62b28ce08457006418f86450ca20c8c4cc897d096a356c0a0895b051e178c4da85c904fa0a2c61e898b13221a1c2b282d50ea208ac41e475f8426249212dc21304b60064492425b9aa608444e0898d04221a643af86930db226f410981c703723564697828d051e09fc0ac897d124a256c4c8898b02820b5406c87cd055e096a4e0c6990e160cfc4e089eb07ea27824e0c699131a1d7c69785c9136926f618f8321064608cc6a7823092d735c44ec84af095a2824502828912d634d44c4496b9ae227642578a091aa627941098937003212544e0893704fe0a3414789bd139225ac16a814101b2097c36f86971ab535c625489949adf12742864d6d8b4635ae250850c9ad312742884d67818a35960a8805097932f240a14d279a4e1b4c3b64d6389ea2ff26b0c7650b11357e24e85129abb0fec63a4d5b804e01126accd53133108e628080730471355e27783669aab1fec45ac875055a0ac445a4d5386420c8c6a8c4cd0076083a6a7c49d001a083a6a6c4f517e9352e028800d01053526087843c9a8f0dfc5df4d45896a0d126a1c4111a8300c41ae47d782ee1f5a69fc56f0b4534f618f83211a7703cc2bc82708faf181418947cd863e0c8c18e87d7044e1f3269cc31f064634c269bc141189534d618f8323197134ce15782ad01fe31cc2c44d3180ce08c21a5c4b5004e0d2a697c4b5187934b62088c4e878f15a407083c69a5715942c44d298ade315a693c51b0a851e461d887909a4b0c5c2f687529a4719a464fc1db193d348637e863a9a3f19f416645778cea137c2ac45738aee15ca68ec67b03e20ecc2484d1b89ee143224dc72f0935346631f864f0ab1103e2d3811d081d345e0f5832e9a2b009400c804518220cea5d9c1cb01da2eca689c1730c021122675c0970132004a645cc8b065907ce0f98cea9a0307bc6884cbf8602089c65f41a383de026c0d18d009a230b1433c8bf88c330be430c4d0f973e004c13182a497db019c5f641a383de0b0c19781a306163016033808690530e74414448783a6057c2298c05090d068e04d81ef03460b0c5fc86410426095a482c2b1023616a414c40d581aa2412686c1310839342e0ec81449a13169c2e640ed81e203b40e54d07879610ea682c415080d340e1cc83b48ff31ff428387f89a030954161864117f130be1868c1c8bd7003404344558bd611546174cff863e059c0e54cfd82ce0baa66ac2350a563352677c533014e0e5a665c11f19dd321e16d8ccb0655058611382f10bde058464382db19971b9c37a46d180ce1b3e27b82348c630c246654243844e0bc412186cf0da2301c37c82490c620caa351c66703ba1a8a67dc02503fd33ce2998cf299f304a41504cf787ca101a5f2c65d17c933d6635825699e7029c12b4cf182ce0672677c5ad052d0e561ca8c43183533b60b681ca99d719fc2484ce98c7a1904673c44b19cb06fc3664cdf8c7e190466f461982ba17b430c81868d7b1af430b4ce3837e112a670c6870ea1337e1008257038a0a9a60dc0a718353376343870299b7079c65d4cc5863e331266cc7970025335e0df80d299ab14043664cd380721064264835c9907077c6414cd18656061c35d86fa8d47146404786a284db19c464c420d841a09b40094c198cfa3062667c16302ca2e5a65ec15d197933360b18165002532f617c8cbc983b07bc60e4ccb82ce3112664c63f0c8e18aa663c5b70cad33162fd82e90ae715cc32b433583ca19f419a4cc38a3e0922361c64104ad1a3634686c29983023405b448988be19742444cbf82ba32f62f682da997719ec2484cb989ee08ca65bc1df0cd6122a5d2c47b174932d633e855e820b04140094cb3844e0b6a658c67f059932b603d8cac995f094412b852d046d32b60468227016e307c34ecc070d3932ae02781e9194632a60e28158994f2e7c15342cd83d60b345fc4ca58b5a047c2074ca3809e07a40654ca1824a0a9264fc32b191602da137c5fb04dd1e3604c80d284df05ac13782ec8c33186435ec6bd0f19327609282a697cb2f942444c9b823a051264cc1e70921325e0b4844a992b13341ae411183c204440cd4c47988e150a32dc5ed0cb6146c1138c3b8ed2301c3728c3b0491151e0b986010895061607c81848a83151c3188540992707446464c91990e323e37d874909153236334832a99171a8437d4c8981360952643c66b065530166028186990b026c6144c838cd60cac5f8848898f305740c34c6980d2021a3b8c6fd0ee1311e61a848a8d671acc37d4c3b83560b6a61ac7490edd30a62948254983714cc12a4be98a3e092a5f3c72f0e0d2f9630c87670e890cde18e833697b31bec3a48c68979f1c243614a0d83ca2fe23cbc02b005a072a3cac1eb17f11e4e0d887548d4702dc2a186a30ee11e4629383968f1f12bc63c45578a4e155a3c5c3ef15111e265068a35047e28723a6ca69169208fc56746ef8dde1d323c2c32318751e0e0328bce8cb7196c60d477d89562f623bcc01918691dd62f98be88edb0c6c623474b803e30a23a1c67d0ab91cce33d8be68dff007c5f2432d862a) (ReplayFast.packedGroup 6 0x3a6e09384329d333a341114e9781f2399a74ac0430d2f1a5c36f4e9389e2143a748c167060a09841744e8f89f636da746c4bd09c13a2e27885109b9714bc6e54e8984d20ba22e6c6590b061732743c16710513a0e15a82011d051666324864f079a16642bd4e85850637d2741c265054539e6320864f059239e2740c579094539fe161830d066139f613282a49cf70adc6504e798b26178a73bc3cd087939d62d385ce9ce705a40cd4e719cc6156a737c06b04691b0637386c09cdb00bc0284e6b856a397a734c2c30e65399e5e485cc9ccb0b741194e638a4e0eda402c07b10093986008800f0151397e1308bd09cbb04c41544e5b86160cd270ece1d195d36d6013834b1b6a010a72cc30d0a29395e18785149cab078c23e4e5384c220a214bc11b052d394602186858d2a1a1263cc1d305ea31e2727c44b088a05b41f04e4d8586385a624c02718922792725c8a5055a21ba724cbb70265391e2d482b10b9d341e683843c9c8b12ec1a64e4382e605ac1f14e4182620a9a71fc3370779389e00780508317032c71380ce831306240d2818a9c7b1f8c44e8e3b8566232271cc409087538de452886f055a1fba71ac16b172d38ce18280869c4701947114e3180d20212717c02d083938b628388b69c57141c4654e2982e60bb2608cc110091387604f8e1c954f00e420c835c95472a8c5528aa69c4f07c41da4e258b52046c3c941d98cc6076424546918d223202711c191010138860328191010d09e613c8bd09c3f0b7c11b4329865236866d086f69c3b019c1284e1b97f207940444e19838a032a624cc490085385e0f78bf89c2b009c7064e1381da0f92706c0191c1938465e78bcc9c1f00c45d64e0d8086382e6088c0e9c13059c1744e0783c6034a702c06701091f2e3e581009c0700340284e01836606fc0654dff85d633f40b780869bfb03140424dfb83c606621c0c38117f937e6018835a84bf159406c825e9bef365419e4df584ea0ba26f9c09b1be3078c0654def81b22ec2629c06f0469162625485888ebf314c3af4d53894e354a670c4a519c1349e28d8d268d470e84351465b85ee196a12cc32304b1375e25e8dd6990312a46404bdf863e2f7a6e8c01d0681353e2528d4e9983076c6604d2d8cfa2fe2694c12d1ba1324e17d8c9297371004696448983a61222399c31d0e65100e2018d288f2302743c8447988f22e6a6f6c2c3062537ae0d981bf01a137a62548c0e9bcf32bc1184de5897a12fc32b42978b520a5a6f1c06700c609526f0c3cb1bbf05a42244ddd8c9e19242bd8a189bb700e41ac4dd9837a06d40cd4dd789e2128a6eac4c506b5374e01a81ca9ba3081c1534dcf83c602640e54aa587ea0fec552447d88fa02740e5414383ae050a6e6c4cd18051e660e881db03ae1e62396c73b0e59372e29584a29b9312440d981b7089619243664dc780ce08da6e2c6410c921892676c47919d907ae33c81ea9b8707c41d980d09b830784655804f00fe2e740ac4dbf8cc6342269bc4a70b9234da243c663090d36f618880889b77007c19f87010db2036412e890518491d8e38287630a1136e625085129b6f019c11a4db58d321c526c9c3e91b2536ce3418be29b6304540444c5387fe314a66eccdd187936be1be83489b5b13dc11b4bd983be19ac5ec832c8d5f1abc0a24dab88ee231261acc350a850d2601484bb069136a623c88c29b4f0f9c21a4da58bc610ea21fc43f11851a2e34587069b4712bc612409389420f92048c09101261a026d0c77b0b9d03fe07f8c7398e6162a6cfc2a5054e09946cec2090945330e04a8cc28a8b30d42a24c538ade314a6cdc0e907bd0dc627a83709b3300c41ac4d978c0205cc17542cf8ace17b412f41eb83d60b3c5fc4c9580763252414c3071899208e414882297bf19bc5ef4c15982a097a6caccdd09a91d7e076875e8e631cc436f4d93887e23da6c8c4f70a25363e27b85109b1b16ec2514d8b89ea0dd26c4c50106ed037e164843c80af037c02b86809b0f10f46c186750cad05560aa814d039536160b4844c9b0710f42d984349b0319b421e436780b6139c1b34d7f896a009c1a449eb896a27aa6bec4b719f535ee25a84d69a1b16fc6864d33801a0dd2668c25f0dfe0be42c54bd383a233424d5c4f50a25262632686450c55261e33289838b9a0cb44c0c6fd0f011b8612f86c58dc21b124acc6650659249625085a28d231a443854883893209723e6c177010d1f2e34086a48d5312dc5e742299af609dc114827d1afa34f44ca895b1342264400f8bd30eee1aac3548181134916260a08c24845309fc4da8995136235f469a857d1a7a0c7c3228651063a09f413b8275045225644c389811306007c1fd80db0b121aa407f81411246087c2f189890b92220a2c4c5d70e0e2f32114c98d132215f418f86450ca20c744ad89a1003e0fec2b180db0452087c2f189ab0b92220c2c48c73020108a64ad822b038e06e4190832302b22494012814101fe1f343528d330d0208a43e54d7d9af612bc4ca4d7b84fe26d26bcc011010935de00680849aeb00440414d7382ee02226b8c011010d0106012814100812f4e1f9856317a535664da83ef1341354e2e4858893d7009c4f54d4f896a338629e84d49413010c502cc4909a927ae1be834893cb12d426a49e1805e35924eccba706cd25c62b783e08457))) (q (ReplayFast.packedGroup 6 0x370e00a804284b712dc012870104b62e8c67d439f8f6223141cf88bc97c30c842da8656920f19ec64283b31b862f844838de31e8a36426c4c0731b113e261d8809b178a3e0e01d8f829f0f0c443164f858b66178a5c3cb87041d3e0e266835a813f14a45e2809f04a515c62ba85710cad3e062db86570aea1072392c2c3066d027e04f82368e0b2eb42608ed700762f121d5c3ab0e4a1c127bfc56d0ad6195a21bc1db0cca10dc1964ea785fa0caa5f4c10918d52eae04a8be88e931bdc37d87350e92103c75389e517561d6a7bec5b10b5e128a162c679058a28327bdc67518e216bc2c785e28a8714641d085429917076c64542c185823272645cc8b01711ace3598f149c0f199c7034f7986da0e627bbc66d0c49381e0ee83a309152fbe1598bee8093078c1d8809d01a201241d8809d0f22149c366866f0aba157c6a684c11a8611e2024c3b1013a381a023c41b00720d72000c0490002011a7bac4af0dfe15946394f73860a33f26e1c09b1b853dc61ab8ee71edf132432b4f6d9bca13827b5cc9504ae14cc773402f802631ac01782568da7146c2a186d304953da609281589ecf15bc1ee4f6596262ccc1fb8a8e9ec7127c2704f61893e3b5a7a1cf43162e2d1c1fd8a929ebf0fdc58a41a58bda06927aecb3d16320fc454a4da19b420cb27adcb1716760fc45494f598c9218f42ac4c8f8c9218f47ab8558990f077c64746d58c9218f42ae41a585e2089c334851b034a09240d381ab190d069636a8c070dce1bcc16d81a519193d5e26d8c029eab137c081c6750abd03f6081800501f93d4e69681b71789270625e89c09ea305fc0c18a868083005c020416183be05823e4c5f70f910f6e0ea83da9e9f17d42254f4d8a923a3273fc6731cfd39f62dc8e7c9d0716e4741429785620a5a757c5fb1d5d3d2e2fa8c969c8316fc720438189f20e02717c0311c5d3d160628f449e930e146ea4f47806200b47894f4584da021a798c0c50ab50c9e0188dd4828b051435983269b67118c39dc73b0e09318e6d987008f173cc43c58c629e873d0c54c83f515113d0e1fc83f716393d062a680ce9e7f152c0674f098136032a3b8c7711e29121633384849d5b3ab478a440b823a102a3b8c7711e113cf67568c8c9e233c444634ead8ee23ab26abc0611aad31be6378d8a866707bc18683329e772e7451e4f3981b60fc46124f37969a0fec54b4c75895231d2778c4011de13cd629e8a349e633cc46314f33951a2a4c5448d9315213cc61f983fb16293cbe2b1858a9e5b0adc0928a3c9e573a7c66b80d308fa3b5a794c6490c82189c793c59714313c962958bf51ddd3046607801918213c8e00f83fb0f1d3c16013802515653b3e2bc8f04988f14f4463487f988e3b3a409c81310fe205a790cac7047e2c325c2c23b170a2b42767c6490c823b3a78fc45311ed204e17d82f110253c760e88efe9d373a6c0ac4ea581f21fda3e4c30705d51efe1588ea48dd71efc3e446d78dd61b5c661487f85ea21fa329c6550ca63c6e07683de8653169c19447bf85661efa78cc28304453c5e29485109e2b19a41964f13883a10ea788c39d11791f4e15782b30fa53c3653485c914d93ab63348542988f3a2c7568f0d1d1615246238a191e2210f421d82770b313c4650c85971e1f192432086289e1b3a2c2a586411e1707c4248478b8f162a42647cc8f17dd311e320864f05923a8261ac667188d121661a84849923077c3358c909e1319a429f4f078c82193c750c59d0bc5367e15a8d9e9b3b0ad40988e411cfa3672684ca1b1d423132407c43d079e10ea3e4c80f055a1f22377c4890dde32f24c0c415026500a601481fe8f4704540d0418588c2061221bc9811a110f6e0eb81cd0f450f561ea83db086d3c1607983e29e073b5c20e4eeb824a3baa780c10f18a13b061308ec105d13bfe2d482af065139160148e449dfb06cc2484efb86a200f23dfc7c1055e1efa77cc407087938d60b78e349def07c404e83af01a13bd610d8213054d0aa6152821705513bce0778b969de303a408b42f385e6204a777c09d07250ca633283289ddb026401e4eeb806e3b42774cd291a1d3b9e26283569c3306d470c4ee5801a081c5cf803c986730cc1114e778c9e39dc6e5486b823a046c4354e9f836a3a7a771c6650cd223a244cc8a511460e74455415f82be057444c4ee188b223fa76fc4ad1c193b4632a86490ca619047684edd89f20dd276dc09d07693b66032806303953b5e01a835a9dab13ec11a4ed380de072a768c4c7041d3aa65ce8ea900253b3e312828d0c553b3613b82ec9d8f078408782c718b206740268ccc9d5b193c0f4804f1d5a3b1a765c11308653b1e02781e9058e14942948ec70a9a088c107800d02460564765809919453b2e32a8653017e072c764c18d010d3b1e02781e9058e3b1663d8ec3838a05640838cea99af06cc66b4ec1837a0a9275fc4f917f93af60438011022d3aee1e6843a9d3b06d474e4eb9801a0d6a75bc2c306613ad627d82329d671cdc37d4caf801a028c6574bc98a523a2a2e7cbc90b9d3ac601681329cef39dc20e4eaf860a09a47044ead824a0af4650827d02b13aae32486410a961892754c10702b13a9e0ee839f091514d624f84a10a693a9608d85a91ccd314e1738c5305d13a8e289855a9d4305bc11a4e9f838a034a74ec1c501a1) (q (ReplayFast.packedGroup 6 0x1b32769c09b04ad397627b8dc683ff15940ff4b6b96d603f25c2c2ef170a30fa66ec5bf1cb92b4e66e8de894db2d34536823f15a53a5e2ff82ec9d130a2413f8bd09ccf0dfc7c14e498402095a160c5b50581381e1568eac998f15442864bb187ea37420fdc6d90aca03643a7868103f62ec223dc47b198d37262b982709b7f0e8479e416d82da0f4c2234bcf8ad22f3a0d3cac515b60b5457540bb83c6067205ac0b5034e02ea35fc31902361afa6d0c1bd05d1342e33e833099d317ec7444ce58cfa385a647c61d191d32b61818be785860cba5c1c025138712a44b54667846201ac76945458a36199c70383a30a89260e0e78cac92bf03847c548f589ea0dda478c4dd094523be72481ca91bf0bf4178889291a312b425484af170522ae24e84e0905f0c8c33d85290cad1ff62da82a48ec3098c15047498c920ba2391cccd033118de50c85588b9f0eb466d45919e6201420d7c6f70ef61cd435882b303be06bc331840f023a39d46df8d0b094e009c3a444d79ea2293c0c08a5c871f20c447e845f11f1097619c8c771aa507fe25b829509ae1d645d186d903fe002412e43658aa214520f9c67d0ab106be7038bf11e2906b60b481e7033906a62c884a2830b28642af400388ea000c1c7847111a103e6260835680070d94001841f0e45000e2e7836500060e6c07c826d17ce168a07cc5cf07360d940f9838f000615f431c8475035206bc31981850ce212440f6882f0fea23bc45580f911e506161cd836503e60e3c001857d0c6e11d40d681a90c661c8c21381848e470e3c7d545cf86ca0e3c2128faa830b20bc45588f50fea0614477417182e2173a38cc9c713860fdc4af467f84fe0ba21b2c365071f11bc4628003071e19dc33f8fa9084e15f431c81a90c66232444e8e3d13051af60f7832e88db1d841cb438f88de0e3c35e847111c50e3e391839b071e1ff420888de871f1c8c23681bf071e23c43238413089111b61b5872300060e6c3fb846d0ada128a236c46d00061c8c38c839b0fee0dac25147198ade11240de81c10e323dfa671c5f909460dac22547238e461af67d4841f0d7a22fa5f3c56d0ade377a35ec6bd1f51061617f818491e307240e2846d0736195c478894f869e17e2478c41d08820e4235ec8f11775061623086bd030923c64788003084a109c1cd8c990afa18e40d481af0c6607cc71e88211d2e1f8a07cc0f91ccd23c621288c88fef14bc1a783968b9f05b400940cd83c60332001c00308e211bc2e788e28ec3071420e45cf8fee173c00188f1129e1d84391494f88e611bc1cd839108222382478c7f70b9e0e6c3fe48df87220e4c3248ce28ffb1114223864919c91fde00183648ec30f5c6e54003800611c423988df0b9e0e6c3b08ce91b911d867d58003884a173c1cd87fd0ce2000c4a787611dfa3d3a3b0c47508e211b447883910d9a105c1a781c91806195a001c7f700061d844db494f9e9a37123fec7f7084a26dc4648583119517e62fc85fd09451fde2128427083e000c1cd81f30fed1fee29386cc8fef236c31c81a90c661f9c4a788a08b9f3ea45dd841f084e10941cd81f3000626dc45f89490fee173c46447f788ea11c423687f70fea1fec1b585830ffa19c42fa84910c4a06e47db45cf88ea11c42e782b1056622ac457885f06d624325ddc46f1189253e1598da092930fec1fc89d6921b16fc6ce45cf8c7206a40d786330b9d234e04e83968ec328041fa89da8e4f12bc5f3472388e611bc470472180e20dda38cc64f07161072284c47508e211bc48a841f12190e9e25f85b709450e9623788d686cb11d423788d286c7107c4714003936e000c1b189d7136e000c306853d094e11d423783a50e461c9c3b0875d177614221b1c53d094e3eb47d987210e461a0c3818d45179a0ce460b8c0f07ea0fbc00e893f13e20ce41f783f51f3e27f4034833907ea303c5e68969126a03a401880128007265c00189b2809300747cb87170679000e4db847508de0e6c7dc8003074e0e9405585370a22138c25084f506c6022461b804886c711c4237826d1e9623fa024c4a708ea11c44a583630e321c3438787011f4d000e253847508e21c8439186830e1a1c0c6a2833d181e2f3419c8003003a0fd41f783651f7614444f88049127f24fc4a7404998d201a45fe8049010924fe49f8949123a127c6a14fbb894213d44f789df173625927dcc9b7094e11d4238846f0a26145427184a109ea14dc1d287210e461a0c38687031a8a0d8c5e6833913be25941f78b9b13dd246623a847100c213bc1b4489788e611bc44b82f712313ede28885130a4e19bc2fa86571f6b16dc6c64f8d9f323e347d04fb388ea11bc7cc83a51f631c8c38c4faf801e045a7d6c47508de14f41d24fab88ea11cc4674fa988e623027d3cd45179a0ce41f7893e9f2f11d42388f96927f253c49f8b9b12913e86238846f1f412f9e1f7833f17ce3e9623884730ac60f0a396c47108e6158c1f58fa50e5a0f0a7d2c47108de18341f584629f4701a40094f9d88e211cc1f785631f3a30aa7d0c60d08c53e7e1fa89e29f3b2f9c1e14f9b80c601a43664f9988ea11c427383629a8b11d42398d449f2f016c1b24f9582fe3e4439684649f2705fc2324f9188e211cc06d83c49f1f0d947c6c70d0e71399e1598e66868f009c1a34f8b8ad209727a2c6730661) (ReplayFast.packedGroup 6 0xc7c1338e13002541be3d487b9055e1eb2836c87f182541ae2fc8444a0d318fc327855ca0cf03ac09950658ea20a9c25f84e0a0c7108420e863f0c8e193c328855d1db1418644f83a1114940be8178312a0bf17e4225505d8bf2358282dc16f029f05ac0094147985e1f244094105828e053c7098105010606343cb50599b5617aa654c1b71951415e190812503952fc633a84df18f907660ec8bf117dd3fae6cb8ece9fcf07a404d81ca9fc70adc78041059c2604140414c3d806e00cc0e5478fa0361c0c3438c3d09321e3a7efc18d03953f5e30e85129f9b01bc0e54e2b9c56231a774c2b51dd10dce1ba837309fa11222b6c0c717d915ae2d18dd30ad615b42a685550cad374e7b185a2837706ec6e944c5837613123c1c1bb0f053f260dd8fd68ec706ec3b14f8183763f327bfc1bb1fc53dc60dd8fde9edb06ec7f34f1f83763f22477c1bb11dd15860dd856082ab06ec0aa46678376199a6e4c1bb1b913c6e0dd8f1a9dc306ec7c04ed983763db2709c1bb1db115c60dd85709bcb06ec7bf4dcf83763dc25c3c1bb170d2f860dd8be09b5706ec6e74da9837637925efc1bb17bd361e0dd8d868ae706ec2b94bb383762eca67fc1bb19fd2fb60dd8bec81db06ec0764cd983763362662c1bb19891e5e0dd87968eeb06ec3ba44c78376131a609c1bb182517460dd85d0979706ec5e54beb83762faa2efc1bb0bbd2ede0dd8bb68caf06ec32b41cb8376072a6b0c1bb0ae2384a6aec66f09be167475086470b623dec3134cb38376374c1ad4c5586fa22f25dac565052a37bc5da8d5296d733a425149a9895e3572360c2bf057a10ea348c691005106ee0dd89a88c972f3438086d901b215946f784af179a368c38382b11ac1190e03385028127024c1bc4317803e2daa179c2f31059096e12d8de8837706ec6d541c3862e02543608cb28377192c6d481bb03863154321905288a3232c22888c29b53192c0e18feb18a922be4578451116d315646584511b51192e41084531b51190e325864306220454314859d18a923de47e845111ed240e7708903106e1144419490388a6117c481444f889e117478f444f9066113c418505589421442829c31103390f8e1f1856f0be218a2179c2f3102d41461008e830ec230e467a467f851a19fa827c593094541367aa904b89be39e450c5049895e0fd4306868b1855092612486351965051608d8144997f0ef41cb46d7844e1b5c65f4dd38072374a823c07b193d4116666819aa08701cc2808234a083059c18480baa07f0bc4648503d9a9a0ddc27e862aa077078462d8198a0730294009503790fe40aa81ac4c3098200f40094ec980ca3b227b7c64f0c82178a262c4c51edd40ce06c85650dc105160eb8144a06319242af4ffb83823fea78ac5f50c4939262948e48976312bc5d8482f83b63c5223bc477105d1d86094876086df14ac1b7499f8006267a4e9c00313a527e600189f893ef000c4fb4975800625d24c2c00313092536001894c93f7000c4fd49ed800627b2712c3191c493c9679288d28dd70c94375475f8ade1d7a817c115033540b658383e915fd40ae04e86cca0530eb4136502783da124266eccdd08752f9e0f78be6a04b2b8416a8aca9fd70c447f54c8b811e322a0efc1df073a12126dfc1db1b7d408e3328c8a9de7027419081310b7e0aa423e8ef300ca0342810c1e7033530ee113851b187614fa80fc04f1e751b2e2578019052a00a43658709067940762088c9497af0ba417284ff1b6d1d8e2e985d90cad125e24b87628f07359c0628783005a00ac5eb4fd78a96154c7bf4ee191ce3b844134c679fae32725b0c3f707e22d82359c5b1099d135e26b8c668287075c3598142a03712bc19f4c878cd6321a80cc67509be178a80bc677092140567c284349d4319b4750501380f6089c52b4e118e1a355a3a8c5b5054d17a600c84ba8bcf17a42f387508b0316042bf8e109d2317dc74850118c8e18a2807c87f0ab91a163428044a01b075c78a500b90fe3b4a804c87f0ab1401e2938558a00b04740a1448780f6121a801c09b1c91400633e8a0c99e30c146784fff8bee18a26dfc5191b7d3ff61da83bd013a0e625e9c07b17a53fee0e186568db716d415146c9852a257c36d86c900513fe60b382e4879311cc23883c89c1721fc64446798cf20cc26d0c26105460a843238da0981f12b460744bb9c160112014c4bb00513fde2d0862c920f14a44834ff5861a3d127f9c2c31f553fc628c8c349fdf06f40da819c9fdb149c1c8462f814e18ba7f5c1e1021e067226cc49f09b218da7f4c163021206727f3c1e119fd39ce0f08e729fcb33cc6ea82569fc7195c2208fde9fc30dfc6c54fdf8ae20f8a7eecfd7054d3f6e1f3843c9fb310442034fd7899216fc6a04fd58c3a357a5f2c45f03a62f927e9c4c90b6635027e8c61b0a193f3e2208406864f149c1934fcd89e213cc32b4f8b8a523e2a7e5cc39094613dc12a4fc9999a078c0e580d100fe2e7a7e3c4f109ee32227e2c56f07c50dbe050836e9f87163c2514fc183e203427dfccf3177d3ef611a82311f7713fc1744fb9867212dc6ca4fb7803a0cf27d9c67503093bf627b8efc9f5b007c19e4fab861631027d4c09d012e0dd27d3c01d1f3f12a425b8df69f1719bc2af4f519bc6021a7a6c63f0c9e157a77ecdad046601ac12b436f86de)))) (q (q (ReplayFast.packedGroup 6 0x128c1cf84f50d9932862dc8ca09d9b3b341895167a2ce10ca70fc06f1c3d3bfe0eb8efe9c3719f470d4da387f6368a8b3c4230b8244666f29118a2cb140c2515163858e32a28b0c1b9038e05628afc0971d51457605e8bb7172d456e33e8e4ca2b33584203511785da17ec88b51578c46187489e515580d20e628a9ce9f227145460a491389d87013c0f48ec3194531ee0f4804f1d3e43bc7098c7b139232a28a7cf810a21417682e8656a29b0a841518b9f0c8e16e403485029c67019c7198d30a28317ec2ff88f0a1ef0c7c32b8beb21ed0e9e87e8bcb074e16fc107822f1909418e08680128e631cc41e34f2b843e43bc66b8e9f20b23cac0f18bad1f36021a6c3c2a31a0b191c8a046438f22137c21e843b042a087c26d8e211a0a43bc74f86d520c63bb46838d872296303432184a29a0b38841458215043e0a3426f8d05225a3bb418f864d229601fc5ee8dec9a0b10f4682843a9faf087c2a890ef1d3e335c68e854f09be10ec8a6841717963e047eb514d89be10ec10a8ed30da2153c13b821f09b63bb4770914b18e201fc898514b84ee0a2c8838012a2931b3c16f8d35012e072a2dbc66f0b6e195a7c5cd5f1b2243f489d43cd887a188c109828b080e3e2c20883cd099e31c28a3d13b1bd94266145804b213240c489d8ded03c6451284cc2770516084c06480c1076242648a28deca1cf19d42c9859d21ce18da80ad13b062519467b790150bc63e1420386470ca23df46b084f522194516667819a8a1f3e0428744cb8996178c2da820ea28701fc60442e189fe0b828a0c5030b71434603f90d0a27f34ec2035099863e38d40e582ed0c8e17fc2fd84a32132133a714c6011c5144f67c58656957b12dc25a8abca27709dc82d82eca273384c04351378a46433a87dc00d21f516de262835d0b6e31c2170c2e1046544d62b883e0a01319bc8045133a2223f541ad41c98372072406551319bda357c87e82ec9bdb0c4c6f68ce4a06318f4818512f83760d72893c1f7045618743108e21098e2e1a4dec9bd036e449a896c0c7017e072a895ce4f07b944a64de8e011be2078c893ce6f093a2e1a892c5b90cad448e15c904f0bc500be006802ea24306ec1ac511f8b6a0ae4750511d8cda2f8288dc5bf087543f627990f78bf6128a6c6c47b1b19405680a843c91771f8445d4f8b9b06101c209843a972b19bc63e84f70a520c8c30e86571efa16e47c58283060e088c5ca820504063f2c23d90fd091e10ea75dc32303c643421eac28304460934101828d051631f433d863d0c7e14a41ea831321ee10f21eac2830446080c102828d04ee0f526c3cebb1b0d2f0672e830517810f56117822d0946004c1ea857aa1ef0c8c6f881e31bc643dc00940df858e037a87cc48f083e43e288cc571080d445e2ff84a2a22b127488251138ae234de07683e090e3005c69b485f90e20ac442f5111898a0d6a2dcc5bd0b72128a887c5f9221b05c4225510b894209c2884c4fd0cad43d687a843aa20f203c07a5105894217025bcc3fb07f22de2881d04f09e61d8a129cefd04a5440627b84a2a1ff11ec21d50fd8646093416f8dad039643ee0088132a1f3072c21c88ef026643de0768406a1eb0c8c11b8ba121e90b7e16f806f1b5943d616f81ca9fcf0c8c5ce8fe6a1e7155405f80c70cae021c2e08ba119fd3abe2968c391d5e08da878c87f1d2543be0dc81c901a5304e7c0850f10fe304a876c06b015143ae720843aa1d306f471a8666a1cf3e0428950e59d421452871cdf1219237ea841c79721060142870c6450caa156286fc37f181543760f390da9fb33f6421d50db88763f6421e4c7398e6040286cce3505d536761088d51192a3e0c01d8bd10b7e36742958f9b04c6004a86bc01909523122600cc010a25435646f889ca1a723a43f782b110dd3c4e4078f12a1a3302421d50cf8cea413c866cf7d0bc5432e03d88168d870cbc19881b70d8543260848cea83ff172425381fea18f18a432384cf1805431617585ff16d542c685886471d41430e0338bd70461430650d8bbd0a2542fe2e08f80a17b3dbc2bb48638b6a178a3f0c86305621f8285dc66f1e521562609cc130a1d42a62a981f70456083c24e8d5f098e42a4636cc6d052142e60fb822b0ae60a747c084a2a16f01a41ba8087093a302c85950b59dd2128c323864f0a0542ce0fb822b03962e7c5c350b18b3a19b431350af845e2daa017c00f005d42b60df81b70339427620b86569173191c31e85e2905b20b484e8816905b0bf417d882c907722e417e82fb1075083604d832302ce3a1c67f820d187a2e845ce9066917322e4180881aa15704cc0e550a99f92144a83ec1e117493f263378fc90c3641f2853c4b51bed304e7be8c12a14b187c6f250a39bca128a850c79700a1427e1078b8702ce17aa84ec3011151426e20c83589bef12a46fb4d95895236547db507b8a921b3c27b8efd00de41ea84cc4191b31425e6af8df8983b307428a5095804a12dc50450939c0642460a581530395423e41f87cf05662122708c01900863844349508d89e6177a845cd6909c142268278f6ea10f131c10750859f360212841c14b2103384c042507f8bee131c638507d898e128a83dc4db0a9e331425150798642078c03f80c5017e2e7c01e9077999a072a073c0e7002541d63068613161d41ce6018624a0e3) (q (ReplayFast.packedGroup 6 0x136c7ab86270a06428a1d3cc610a9a34e40338db71a62128427f8da121e50ce619383b307620e541178c190a6e38643c886510d8e13541088eed074e0b1c19c44d599561352328ce19043a085426a8eed043a07a48af8ca289ab135471e8a5a89ab090471e8afa864f0ec41ca822f1832013c10d8213018a13541938df91b321324720880f1abe2f7c77e86510fa6296a328c23b0fa62b1226ac21318c2030406480c5043e086c02783b307620e541178c190a6e203c2a58a0909aa297c4ca823b159213dc65c851317be368432844d58096084c1d380c5009e12a426a87590d061d7452a8ded14c11d7625484d50eba1c2400e8fdb067d282671e8af8901f084c062821f0096013c1d983b1072a14dc36383a706721e4652f824116350ce669a84d50eba1c2421e83e706711b1e534824116910e561ca904d045e0e5426f8b0b132202ac29b83b107662bfc25486c716023e0c55787911452006484a479189be086c7e990e720311b1e58584a90b8602ac69790d70eb21d7451486830e12013c10980c5155e29745f1801d0812369c19f4395845e2bfc504879119ae033c1178a290d8e02ac29b8019101e2c2c2549095155e36747c184cd190a42bc1ca480f845e1e445148a09019e1b1c05584db042a2abc0128edf161a152479547918d8e08bc5048c190a6e013c10d8213043e0c9c2af863f16162abc25b8aff101e36547208ca714ba3e6c6cc46c7845e282405585370f222c043638a29019e33945858daba1ae2bfa672c22f160a009c055821518c233946b1907b16062bfc6d58ac699cb009c0558b0d1dbe2bfa363c22f183214dc027821b0426087c5578b0b15fe203c254829313ca1b1c0144a09845e3064055853707620ecc57f8ce5161612a46f98b011f062abc25b8a091f06013c10d8d9915d6384672087d29be712a405590d713ca28a43ac804f04261a0c5578ded9c722f8a504ca29003200945044ce5845e02ac10a821f0aa233926d5c37d1c213476416826703c633ac67f4ce5955e2c345148aff1967009476f4c7b902620b4674907e901f1f4c57546518a16012c02790e91972072c6748d0920ce16ec63844f18a16300c892422f845e13c402782d10ca231ec06744f1845e4134278822f0592194633a84df044607dc11586510a9630cc32b8be11efa3f1c4074c338c3a241e2798512901f137c11181f7045619d4483800d006e082c3678f7b1a3a388470046518cea137c321c57709b244da278c22f0cea137c0258283051a3dbc85e8f5505160ecc06480c10ca10f366f99128826716cc099422f845e32141e684f1009e07a43218e21101e0a2c5d782c71e3209dc6e091272261203e710855b21c23d648968123173a01fc80491468c8713c402781e91a3e0bbc268828305163da46548dc101a60e6c1d9889d192223944368f1d104d13c61e6822f190a203c3218e2109e243bc74f855b20b20a0c13b8f310a26357c2508c330c7e0612278c3cd045e321440786431c420ecc05f80c71966154c2a58f1904ee13c46af913100fe42ca659c2830c863d6465990e1045e0f3440780c7076638841118c3d228e3b0c21d4cb3a012190e1e6880f045e09dc3218cd7196633942a48fd699cb1b541ea82ed1bd932ce74f90ef19ae01fc66d8dab2295190e1e682770506339410a84db045e15441d880c70a9a38848a6864319663be63e9898c8c870f342a685510766190a0b0c8c31082231444e8161110d13c60fb822b09e13b0e0fb822b00fe064445acba12259203e1e6822f00960314146821f20620a2c89d8f311bda01fc66d8013101e3be21eac66f201d0f3676183d5045e0f340678e191c023cfc0e485510766154c14588b50a263e0421d85bf050634766af8c850446083c13b8dab226122d60e4915689e3187426388b4879b347410f83d5079a3cc4117851309e24262798c66f10fe157a1e6c3d5043e08bc2a590990a960f3421d4ebb8cde0612483c1f70456083c7ea908687ab0f5465589069aab2b2452f823f1635281650280009a6b12a42528b1a995707a46518099012e2e561638ea8920f0a0c4834ab399d637c2483c9071a3208bc1ea8e1919ca0b7c3a68277051a0a9453685c91aa9241e1ea822f05060854672828b19560b7c70c827705421f4a1eac22f009e0a0c10f821319ca346416f827705461f4a1d3c4b1096e12d41ad8ab285bf2b1457d823f14b508be11783d50da2019c16f8fe707aa08bc36889071d7613dc1d38b950a250e9e1ea822f0da231844838203040a397469a83a708753aee368809b00ce13dc02780c321e922d687f8c7087ab08bc45a828307a922d602781e91946386404d914887ab33941ea916b019d0f561ea821318c10f56025822f19720c1c7c5422f916a318410888b518c208bc1ea80670406026c48383231e62156c2b68f3b1d76021a798c8b5042a31821eac2191e6108be45a8c610422339445a809b194631841178215172a0f52117c8b50136328c63089070432156c0649145045e08b487a51458ab60324804843d1bda04548a248b5a2b622d48b682c700ce0a2c80f516d916a3b0e1638ec2916b22d42ad916b87660e6c71e915d913a3d0664388c48fa7355442f87d30fbd22d61458f4090bf217c45a513d818645727a0c28d043e0b8471980cf03923d041d98555227945a626d85490aa2) (ReplayFast.packedGroup 6 0x3f1e29e8a969f63256c4da8c2713153e2e0ca8191039533e619080eb19f1355e3278d0498ff007c63f40eb81d6355a7c4c0370a293dee71c85149eeb14f457d4f558a4a133a7a8cf811fa12a4654483e915212dde27c8376954b19b42f14aa395462a945bb4f3f89863b4a27cc4f922113cc66e588d29d533aa400f801d149d3cae6cc8d410a5e40aa5c0c3210b6a3e02552caa3154a0fdc5c048398cda433240dc66d0c51201e19091248f8b203440d87c5107214644034f2192b6262c325c3fb0c953c6660d8c430c5d3c462da8d0e9e172a3c1fc8b389dfb2c3c54383fb15fd3b5e78888c49d872bf454283fb15d9208e41188268bb3174c2ec850e96c32bb45b08a849cf739ec5824eb9893e0f9275acc3904ad3aa652f801b151139ee5328a8f02fa381a5bbcb7d07f22dda71cc61f229d38a626384a29c0f2c4c5708b39184e2a3a26acaf3155a2bbc56284d515e137e62dc8ca68adb02fc2b64df585f6411a4dec2b520a114660eb85188f230b1c3c8424d849a26f26f9c03721e1309e00f8c2694330fec7ba45fb8bf628626f6c1251fc537063388f0a898f07dc263425d895e097228cc51b1c0d062e01b818a83bf14640ef4bd385f62f4a69fc3ff1a7d36be16a90328f2b19f43ca4da78f1622fa6cec54d0aaa3fea6c6c701067d23b647687f3056622a21e7c4bf098210f421d8ba1083a0f3c81a4d5d915e072a6abc0ef0395353609784349a3b19d42f14cff88be232a672ccd705d5328e13382e4943309a417345998b322862642c4a109fe00f432b4c83943245921c7c47f071d31c60768f70871f0e3c22d845d106d11ee3378c71180611ea3bac87f2239136626f8abf0cde438468c84d9217a1dd47e14c7b9f06130472083568f1b2eb4707878c84cb099450c4c6d819203040e54a698cea29a42af40398cde07dc115803898c3363432b4c3f80fe004a60ccd5f0ab1302e097914297f707441964b9f8c9218aa5b2c10900250fce1fd83f316c92d76083801296b7186c2894643999a190a55fcf7b0b623a82534c5230a4a4222263c22b098d220644082f5103529565638b05155e2c0426a8b02941320b486a81e31bf6432467f49d9999a067a47fc171088d01d60de8075173d22d6666819c91633f3c6a648af82e21c8241ac7972155115e1308e7a889f113c47f88f908ae20d2442c4531189203e6f285a28b7716ec26743ab87563eda328c82d02ce4352321d05b062516462e481410fe10ea624f85a286fb0df41d48fb11aad13c655f8b5b16ba1356277806106fa27646d743d58e162f32179c4ff0465083610682f2879b19d432143b38376426c0e543b184ee38a21d3c8c51196208422f8395918a320c44e43399e0244e2193cac515f608f457542e384ee0a0c152422f94b62bec1208aea82df2e147908c3e807b12fc2e04037806e00f474f8cd705c608bc60c8395064e144c279816e864f0b8c01b822f0cde3cc426d8f5718e2165c31442e3845e0e5460c8037007a3a7c66b86d507aa05be86a8d1d05d100f601e821f006e012c0278591045e30641ca8f312062084c63086d102dd083617d830105ea221201ec037019e087c2ad8f311bd608bc60c83950a26357c86a84f7218900de1178c19072a00dc01e80c705c6152c10682c91aba144c2798dff21a90b8e26f86751eb2156463e8e8f1bfe42ec86a403d845e0e5401b803d0a96137c33a8c1905c6380419c82c91aba357c86290d485c708bc1ca8037007a306410d8d5d0a2613dc279816fa1b2435201ec4df0cea2e142ac84d918fa13ec76a8eb502de2daa01bc3b3076208bc60c8395006e0c9c2a88553007a3e247c18223074e031c6b186d1058e09d414482872182204c86a8f4b087a3fa431484070be210441f2403d806e152c2a88327045e30641ca83a7018e02fc1068c85007a07dc108822b079a43046ff826704c209f41718c3d21510f361178395183200dc1938551074e02fc2a580c7041a00f40fb822b0422154c40990d50a163f241e68163199a06341038c6d0c510f3603f81f7045602fc0638c3d225a30247548b9f20ce23bc148403d844609d414390c1102602ec7f7803d1999083672e84f70da2019c2898f51041a31821d3c327006e15442a58553067238040e4822f18320e541d3822321c631ea1d3c275050e43046fd8812867313dc2898e01045e0ce41118efd04ea313219cc1c91c020e541178c1918f60f3401cc20909e100de193803700720ec47c1822307660b1c143828921b500e619380370672031c05f83b11f060ecc1ca822f1832136c10e854d0aaa2eb41ab83a7007217ac72086c7225a33fc78090df02d2135446f87d3116222bc57b433987623e0c7c48395045e38045c283391eb2088c6fa82330462127475c433987620e545c28f8309b615342aa8bad1dae0d5c0068de7082e43da01bc327072a08bc60c8339017e031c3288d191eb242ec416807f21aa3ba40b38cff05d22e745d0827520ce00dc111475d8cde189a328c22f0a9a155419c84db043a08541d383950d8e0ec43ae84d5183219444168791821e37023aecbfd00d22fec25080870cae41e460588b50b8119461ca8327045e0ce426d821d042a0e9c36383b30ca23bb4097843a8d8f25f411e89b08ca308bc26d821d042a0e9c2aa854d018e02fc1d9839518321354868882c89ab))) (q (ReplayFast.packedGroup 6 0x153c0b787950a9a113c21383ad06ad113e8218433082e104487b906b21aa113c584403d875607948b0854d0aaa00f41468573084e07b42168159024244d46d34573875600dc0f285550aa21e546548bc5007a0a3413b8a1122c2316c2a684db076e15cc6018bdc8ae70c4c87b911720860e6420b9166807b07941d585550aa23f9c8b0854d0ae6136c251816f09fe195c2c2842703da3da401e45859fce0eac2a881e519522f140b79043006e1e5425d854d09b637541db8a1104c216641cc455d83da3da225dc3ab0aa212ec1458fe7045d153e601862689770eac2a881e5026a2bec5428aed144e2ab400f84ad004a12ea1d5c54f03ca0eac147827d020e0a2c50887f5021e044c3ca8135006e161401b906f0daa204c416855d0a1634222c2d03315fa2bb451387b90f6a161460843ab8a9e07943ca83ab16d637fe6f68dd496d707945b582771422153c1d587951bab219444e82af11912dae26d81e50a9e0eac62d8b6a8abb19bc794855c96d71e5401b8b6b142209845e0cc37102629725b5c03720de1b54409882d218a17dc33f8b6b0cde13dc31346d594ba2c140588a28875707941d5817720760a3413b8a8515da2bf46138ada875707943ca86d505de0a3481980370a6e2a1452d83ab0f5a1e940bf8c5e8dab00dc8198a8514b62bac0be87a48a9f136c0f28795006e1b542a4854f1c623754145828d04ee388c5e08dbd1952458470d4dd5806e1b540f28e111ba91b5626d81e5006e1b54145828d04ee32a47f381771e02336c5ce8aa700d229561c9875d873e381a36ac1e50daa136c3ca80371fce3c045ce8aa71c0a37fc034875d21aa295270dd117204e417c18981e120fa456474d4e11821e02226eac54f0a92136c01b8c5b195245842b984a301123e046f6907d007934ce2dc8c9c981f2e74628406b80d63f325e3c4171fb522561ab8359093a34ca429c42506b1099642982271129079611181e509be099419b8e3c84cb09942a881e5006e2f1c81987b0978f154473843aba0662bb45798afd14b612bc1d5426589be2f1c1328e1b1c2210e25e3c2651c3613445e384391c82303c177822e981f1f8c44e88c91dfe21925e3c26503ca00dc26d8085001a2f1c1d6835b181e10e25e3c1e50cf615745e384391baa303e2048c0e8653104c7bf426584ca079470d80371c7a0ca26c3c08d1be90ca61f384d1083e08bc5768a27155a0bbc68a87b1113a232446081d50651099613281e51c36136c2a6867b006e0224702841f03ce0454042800d00ca018c034910f033a0a3413b84071b0e3be46b042659c363bec0f2867b20d215745e3841f04ca3b9c5768a2715f640cc7828ede9df70794738ccdb1fcd386e19b81e49b8719d401b8d2d9ce215620f2c1e5044534a62d88ff09a0b0d3c21a4cf7a1961eb2454c6cd045a02941ae487391521fcc156887298f71fcc17e87dc83cb137c0f244f9961e2c343068b0883e713e45fa412f825e07ca210c421223233da50bc06322a916667208c7b06ba0e1c1bf800d1a52379c682448794be08fc56441e58446079424390eb0fa5121e24385991a5a06dc0da8d0b20020c742a785490aa200dc21d8a171dc245a45e5cc3714c9285e21d841718662f2a2ccd0011fcd121e26d8a170b3215542a681e5006e10f421d8e410fa60c746858f531a5a4004177828b036a06dc6e187891df63b8425183b707320dac24381410fd7386c54b44878f3a1fc43f687eb090e1f0a77dc28b0822398e14684069c372a0411f8a4e9b870c7482182e10cae105c8264c639456050454445998b32079250bc1e5006e10ec7208e1b0fa5166621e843b1c821f4c685867d04ee16642ae41e5844607942a88a1720662bb45138aad14b610f400c802507ce0cec38586991b85285e0f285490aa200dc5799085073d1c1652d8ac504762baa0f2c1e5044507ce0528efa83cb285c0f9854d0aaa0794576898d155a2bec52d843d087642241f3840919e61c146168c6315dd285e0f2822e83e707948198aed144e2ab46598afa83cb07cc13b828b03ca0a345768afb15b62bf450b856520923f420f9c03720f1079601b81e50ab6398c0f941e5a10e153433e8bf9036e2f140f28d0b063a00dc21d80892113102416f82e1213a303e5768a27155a2bec5778c63181d421e33e8037178e0e7c579481f8f720acc3ce46eb8dd6202c3e082b1103d41fe1b6801280eb0a8c15085b9038a13d403a48bb86020bec45d507b80da072a2b9c5731bca0a42641c4cf21ed09963e9826505451d766018c830b2e1d726fbc3d31bbd125e19e84971bed33162ca84a2906315c41ee47f58a5233d23decc5d198a310a3cfc79f07421fd203dc83100f61ef2264cf83099141e67028326a0cf0bec440505989820e62828c037076d41361cc83b6a08f1304897503398622bca807cda90945132672083571bb61324153500986ba00347f14ff18b660d727f3c03701113f8e01b80849fb7195c26285c09faf16e41514e2d96362bfc1208a5e96c712a42568b62942f006400f8a16916738b4459458d81d609c22c3c58d092a161a7eac51515f530d628d8c34845b372c1c8414f85ce0ba4116814e9fa323145ec889c95433f441ae4a77873a3fc2529caa114ee06045294aa1830605f45504fd18c0613127e7c8ad11f240fc4464f759eea2be20b8c1710899) (q (ReplayFast.packedGroup 6 0xdc7b480cf009e35a42888ee7103613d42fe83b5087606dc20883989033184483a8b4c8fd32d143078b468fa30b2c14188eb07ce0844055862d09ae270c3e8883705fa20623e8c1ef184217f23c8c01718951b1e0138e50867312ac2528b4a823f21ac3f4811f0fa10b2e01b82c9050609d419c8515019e00dc262848d0596144219cce191c0213140f880cb1e120ce40b744c5887a013e3c8804e867339bc7dd866685971c847c042c1898a0d720f5c98d1e4226d20f4cacf047a2d220a4c09d03d1013e027814883d300dc1da414983d232ac0a490ef22a505261658cab0d8e07ac218842903d228f42ed85d509ba0854160888502920a2c13e83391d922e544c84885817e07ac44281e922c2316c80f906d00ce01a4681905f1e863d443298fb0947b0b2c65586c7086210a40f4822303ee08ac8a88baf03ee08ac0f48037147a316c80f806700d20ed46818c1b1dd50b2e16586c783d20b1c7628cb1006e138426088ab195602fc10a8f631d6a36dc28882c703d23ccc0a4810705163bb40098e130d8e2642799c0bf110a07a48b08a3d18b63cec09380691a6e111c7998dfb117d236e3c588da9f6320ec5814cb1858e088c0fb822b195607a48a982c704463ec42138cb1110a07dc1158cab03d202fc2f59139010e06f40a480691fb60a3413f875f11fe2e54581cb0716122bfc6c98b029fb73d0c45f4fb183d232ac163822303ee08ac4428433024e44e278ec4d71049236e4508869104a3c7446d4f6d914221a415788da9e5b39e46e5437580e20dd246ec28b0c592366422888911b2196c46e4e4f8bea393a40dcc031035386e7da841c989b028c70d4b7f9f622652442c791009e044c796804f11092df67ed8a3491a323445bf8b7d09562dea5bfc4a5094e2dfa4e1ca29155e009457f8a2913862c2a5decbbd20712e564098c4d1059221608982c7147a3a7c4428113058e17ac217842d084600dc1da8c5b22c228f40f48b9500ce01a460d8d031dd63a62795ce2b16193b6e0628fa31e55340e01b8edb1a053d46324887f1d993b6e8238785044539967af8d1a988744fc1484885809e310a345d04310fe0c1c1cc8233093a2a9a1cac3951042221446140f1895e1a2a049c0f10125310e21681e90bfb00dc76d80ce888b191c31e8f50812701c4221809285bb0b748858e6484e73db4139819d02c60adc13842379a26310c11b85fd08891b2e28a8d690d953b6e76d80caa07317ec251446b82fe11aa819cb1b169a2b9c6138a96a04b05945c8911516ed4046564823d1635401e0e280f517b92aa655b823d15512b365848b45047a2b327f8cd611cc20f927f5c28302dd3f6e50e823d14513e9e1008cf2886f160c21b47a183ae076c3d044bb897602226ffc373088d32861fa83e9168102a603180a896af2d5c2034bc789e62f1c7c04b599bfe0e623ccc7990f81244e237847308ea244a5aacca11a652aee263820e94df2d645aa8a6f1f4e2aea7e4c1f70456154c2a58fc91b913f4632b84cf0bf1328685c8ca09f93082485c48f996760fbc5a348f791ee23e22ecc5d91ad93c462858fc89d4f00dc28845bb85723c42297c52f0b7513ee32f8ea6849b06fc126424f89f6093a7e6c42b21f1304e01b8c1294130bbc5044fbf83c243727bfc31f213d070e23a81c29e3f0c8478f4c8589f632127b5c5b522453abe7578ed49b7b01a481e4145855a051245dc0371b79053e134814e8b0f1d942c3481591761baa11dcb0514ca08ec56542f185e220527b4cf0f1d25294654d81830302294253fc25704a606fc62644ef951229fc5408a8d152a12bc2778de89ec3042c0094b57833a058c0b483e495372a6c5ab817f14dd3d7e27b8d0919713d4e6bc80890c6209c227ec4fd21f623d2794c67118c93c2e7df9042849f093c73744fd89fa41ec47a4f05a04a2c126cfd0fd05d516e62dc8d9e9dff1b341c9852f06b93bee7858b329df32f746e586cc94af287452b80b115953b9e33886ca989f366c0b48c4e9dc32f741cb4edf96322a545a589a915c93b2e20c843a9d6711f4890412f825e10ea3c2cd5d1aa1028e7b580a3014e0d62137c78504de0942681c0bf1a053a6e30d861f1db1094663582509ce32c5458e83eb162d38b66798ed30771386e60d8d890c5d38467998dfb9eb60fb47af48eb9c0223ac6fd4dff814a083a627cc4f1b36127c82f4d5d98363e0c3c28f6104a131be2ba878a956728545158a25184e28da475c10b156523566358254873b23ac473839d11a91d5628d875497bb028481c403380660e5a5b5c397014223d23cac0eb1b911c8631f90108dab31bc1b845bb869e16ea365cc030c511aa62b88c4e8c4f3acc20745738c7e15ca2cccc6507c515d66cb8ecf05ce0b942ba8e428b0b05a422345738c8e193c63044ef89de1aa227ec4f50e41137e7f58d3a870713d41c18d5c874f20b41d344db89fa2ff225dc193210100f611184df007911362fc844c875719bc01b83aa889f3b2c62d43aba00e0eda01ec03d044507960938ee0838f34ec3008ece807b079401e8f01038e0eac2aa854d1bda0484087844f060a37243ca81351bfe2b6c5428aed051a26a457e444f9e02043c7f7403d807a0a2c7f383ab007a079408387f5022612ec3ca85510aaa38b4147827d09b6153c227882d16022b745148aaf0d962c3a227c5550aa2) (ReplayFast.packedGroup 6 0x204c57542af895e162a001c65b0006141c330851b05ee17b415785c718750abe2f686611a4a1da43c3853f0b9218520b9c669062a0abc2d48d21105d027e191850b0a96027c2b980a30aa6306c6798c4d11523c641028173060e1ef25b5cc9519de00ca1b8cb6b06e12e4e53286290a2529962798c0094af089c52b440d82a23bc202bc7370362015c2064a0d88ee1b3a4c4c21b025d1e0e03890928c5717b417c8be485db43f488090b905d90d56074843c84db19b426e854e8167076c059419d837e058c81a418f86223b1a074c19d04da123c074803706aa063c1888fef21010d56074835487c7003c6bc9044833b03a40ce8355862206820c7c18f07c626220cec26d06aa03a418881ad0ce2063c3158a651b7a123c0ce81bf07322834601834f1d8e1e0a506c18f1f0d067e6e3819e86ab09b41aa83b88f0716845c9435581d209b42478311033a058c338818f0c5618b47f781a1018a30fc1aa8f8304da03a4027848f033a06fc0c78a65131218b40d686710b422834638878286ab013c776859d0b4210e41aa8c029817123c062908296ef17cc2f888f087c7063c338864d051a18920c7c311031d067e70f819a831f03a4136848f03423fbc0ce81c1031e00dc840418f8ce21b2c074826d16ee395c247819d031e058c0e0819f1e9619c430d8e390ec6168402783e3087216fc14488bf0fa62d825bbc26d0772100e074826d091e0c440ce81c103423fbc1d79080833f03a4136848f09ea2e4482940e981d209b420184f51722123c5bb8d63033d2dde074902917e6100a0cfc311033d11e63e881ca880719c47c3847908060c445fb447981d219c423c8b77032e36f25bbc47901d209b424786710622067c4c48cc902ca2dda5f7c73b068123e67388ca111f1038e071912c979322e43124b938b3a10e2506c3110ce200dc21c859d0d963e1a3c1c26d091e33244c4841d0b33302c5c9418f8c9e19547878e3914c903a67a58115031e03a41888598831f0c440c7828f04da3d2c2478671033e18b478786290e420a1c32685f31d8e144450687831332347401e80390fa62bb457b8af11b262bd20c7c28f04da19c40e0818f199a18b478786290e423e041438c031332144410590c7205200f41aa8d988b3319c420084030b3106be0d78bee815f06ac057818690530c0c0ba45498cde186c2858549214a403a137c6571eae203a129c26f1792094a165caf7150a296c5768adb0e962bf2137c26f09ee3c5c13784f719ea05ac16588290a25053e6398c6b1cba13dc03385f7060e053c8058084829f080c102814f094531ce6398de31fc61452639c5291d2531ae7058d7917922352625d0610f5904ce5f08132876b41441da4bdf83ee091a5e3c2bd040239243b08c6a978b142c2dc409f864619bc32b8bdf1806081404f4bc18aca03646394557875a155a2f7c1d70b4e0acc4c341c38bde070a5cfce93211a143253fc0371c5529963208b9e9303087410a821f007922a6051862e8ad7176c2b544779b1e084410e84f7006e2f1404f81bf08f640c4742423b88f611dc4548b890a2a299461b83111b1e08ea454c47705920b1c23d828705120a0c13a8e7b073e149c2af866f1abe36e428984f506de22a43fd8ef9174206fc88340339aa200cc1074477858611ec23b851504da30dc1418275042229747458a7f13012e0e46387b1074222f223bc2c308f640c47a6867b08ee3e0414182750a2634241368bc088f72e0c044817708f608a4143828916fd2e0e23d831f0372070418e8287050606644098990955326440be8b7e88f711ec2a882c92115270e86a8b028a5f0c1c7ff447b85120ad4143852f077a09d416382c9042211ea297c2870a5e0a0c044848f116b35dc45a452f84220a1c4e182c7056a0b241418275155211ee21d854b0aa60edc297847b0a2636e427a8f81178e0e642098b7d837e401a554c54b0aa6123c1d68aa903423d0c78e4aa9883e44642038aa914fe3ca47f84aa98a26357c85f4a3d8a5e11ea4e1c3bd091a0a0c365485d86320c5442e4981905a204c7af90c091fb3864065809b0ccd23ee79b8b1a915b08d411884ff1c1122360f1819e825f0a1c09748858ce2153a097c21d025d21ae86181671a61212e0338cd4906f0bec44c482591420bec41247c59ade346c6cf44c591fa22b447d884b034a223206fc2c91fb2037a23ecc6108750b2e00882671b5907a64858507121104be10882cb03d20ad416482c3050609d46f9812f19ae11f405d8ed319ae2f5c1f380ab1026270a23ec2cb03d20a0c13a8211056a0b24161812f19ae02ec74f913903e21312097cdf31da61b4401b8515218235a423e8ee7018e013c3e280bb025e33323e2cd71106e101a23ec0370a2213cc28a8df31da6141423e80bb199a18a4338812e88fb0e6c027803710d63d0c83387c483d30b2c141827503d2335c44290c308f92216108809b1da638743248e8488fb07a474f8cd704ea0b0c141821105ca22140bb81e308fa21ac70388eb04da4352475c0371dad221666b82e5102621aa0f4c27505060b2c1088fdb017e22141f380ab03d2270a442c0671bce021c0b38eaf1da62f5a435cefd10d507a680881e915522e0c5be412f809e00dc09783b490d702ac4e148378bd6260489c47d1882a34da2fec0d90d8d0b2e3e880370a2a1f441658283080e))))) (q (q (q (ReplayFast.packedGroup 6 0x51c141827505120a1c718808505920b1c03180df06aa061428a40df88f605dc3b882c701be29523b8ccdb083e079c0748d6b16ad1dae0a3817704ea0a241438b7f1311051e0a381c881e303c480d41c9807e1264141827505120a1c10e81c904762aa44a1476989523ee23aed0ef1311051e23b82830512022404380371312019428a8147132107260e4898888ef08741418275094a283423b847b00de399465c903105d11d265a5856515c913be253874889330a1c24c84ef152d1d4650d8d6f17791d2630883f50dad13be10d8211043a0a241438a9904ea1d24129895b04761b447188a83142a1594277474985120a1c4ad89888e6712ac2c58c7718591b861448e051a72262224cc2870506126454346d78b1631dc3bc449985120a1c12084990436256c527812f1c091266141828709322a1a351c017189119ce3e787e50fe61f0c36b87d885730ae43a8466b887a10e419b8bd10fa5126611e8a8081ff0d3424c877c81c7038c08b40e581b2159407f40e381ca038c6ba464d8c9a44f225dc64d097515b6326856c8cc719345f6465d8ce23c5232ac0a11ef105ae0b58ca28c3b3814252c0371b1d064e0c9864d1fbd125e25284968aef19445044329865244d22b3c1e32285150e2da8ee889db26042af4335a09615da11ac06b04690a5e01b839e84730aac7eb87d283f307340e781d10f35077e5288a9b14e205f454e41c19f6a07020b9cd13047223fa06ec0dd061a227446387b103b614144628b89077a05cc61a884082e70c3444e8af3118a076c282817319e629dc45e4173918a0c3444e8505040221946ea82ad0fc605cc45e86a303be36fc17781831d8e20820b9c205040214cc2148b6a81bb0b1c186889d118e19a428287b103b60aac19686f90ed6150c45e86f3180e1bdc37186fb062a1f8c23d82b505922194464811b052e24140fb899f19e62104046851b183e07e40d8877102e60b5c06e84d309da159c370430d861a0cd428a86731d6d0cd61868c210cba18741868655066a02245e5465d8cfa1874186847b0661195630e839b073e149c322c9811969187601b8c1d061b0c3401b8e58861b0c3428a85050c3a0c0c443461d8f62347c3f181d51196396c7348821186e231422f865d0c31173e6e5902a86170c2c414457b83c2411229dc7ed0f3a0e8c3f744d989b2198c33288a289b3239433588a6899f0ab40a144c780a2088a23ec305110d108667984cd19dd100e0128019095a37a425b87011f3e38342f48ad3174614ec0ea87bf1af90ede28a83b9077a100c0444395811229721c1cd5f1b72144c88084f50f0a306c5ac42cd806e260423d823b0c8a0b320c2c037130211ec6dc851305120a1c13a818509ea191433d823b1af2022477c81770eb906e60df8b911dfd00e601c81b90cde260401b823b08f60b3632a855e83833df421d4039838217c42fb861b0c3a00dc60186470842152c28589810072084c267803100a21da40898c42807306e40e0861d0f46142c210854b0bee186c16684d9007a00e462181130fa614fa0e0c5a10cde18a41458277038207ac4ca41c18cde142c210854b0c520a2c13b8807059a13640dc81c10fa60b2a0e0c0370a1619bc314828b0842152c0e0898104460c4417782cd073610b40a58153009a0edc1c1910d07290b36210854b0a161364337831d059a342c3998c8f08f900ce263803289b33df42cd9018884306e4210850b0cde260401b84d90abe061429285950b9e23247868311186d10863378981006e157c5798a5b0a4e30dc074839e838307dc115861d223238a20dcc4210f7a00dc04481c10372414a210c0370112142c33784210a4a1d22210c03701120c442108037011236c445a4421806e36c40448d790cde06542bd859b18ca10822bdc037011207840db850b0cde15ec6d880e9130210ec630861b11623efc1cc83b71d7520660df87e9836e066a3a4c3110b9f33145c9457b9b62446227ccbd121723902162ce8d20b21382132c089022a043c0c6827d050e0a2c147864d058a08544c084f904ca17b4074843d09ba206a132cf8704c913e60848193031a19345f4874917da0942132cc4121862f5c13284f189f220643f44265a1aa2b1c57f8b0f16120fd413242c5858a0212262cb5f09e22b52096c12d05410b1608a810f050e0a2c26282c5184610f2262c287111a088c2bd864d051e0a2c143827d031a064c0878115111a173c709806317ae216c24f8d690fa23e1c47c84c490b715ec006864d051e0a2c143827d031a064c0878115111a173c03490c3221e083c5e88c4f0872206c26585150cee216a2e7c00d007a22a47098063087a03a433d85cf08720ecc20a8d0d1bba306410748a98cea132a446c18d021e064c32690a08af7064c326818d17d2072c084811504fa0a2c147874917da004c46a80690c9e1924298852d089615ec20a8d9a8af715ec2514749987a32bc3a48cf490b723e447b8acc905f2d443068b4e820b0414326c9a504520a3c3268645050e0a2c314898d1a7208ac18f8321136a262c4be8991052a0b54308885a8f7b00dc32a8645130215642af847b045607dc1118d771acd1e1e5d48d7c8ed3128c330c2091a6518560c083f718fd15262a48e9a8bdb35bc5cf45c7809e00dc43985071c9515ce02780370ff10e4e700888c87230e4412783928a7f) (q (ReplayFast.packedGroup 6 0x85400d8ceb013202f404e80bf012e06dc027803701560cbc07a8b0514522bac5c68e3716162e3400d82631a1e2f442de835f1b562c0207ac1b701ce006c197809b19d603d404e8097038a05ac08682091cfa3ba485a863f21aa2fdc606410d81ce026c0db801b065e33ac07a821502d6043485890d4821b026c67580e701ea06dc00d832f021204f457d40f5837e430c131824c81cf026c04b81bf01ce03d41468fbd00360434193413d847a2b12086c0f5017a006c11185db036e03d4146801b065e33ac3b08109809e1f4a07ac01b19d61d8407380bd013a026c0278037026e03d42708d01021a04f4148826d021208343398b0d0b8e2baa09ec0db006e13840868d0105161754836831302ee38ac819410d813606fc5eb8e33222d03d604d849d1b6e02f409b84dd097e04f400d80e719d6027405f8097038a06fc02780f517fa19ac26a40f5809e043407a83d306f2135411c83371e2504f605e809d017e06dc3c6813681cf026c04b81c5036e026413f907104ee33ac07980e701ae1e2c2038845046222241138ac715922b4454082f5095a31fa09bc0db1312088a08dc1f907b61e6206dc11b01b60c7c191899112fa32e469c89b10482250a08dc01b01b6263408d82291315046e4c8822b063e0c8416a829510b1045e026801281b70a2c4ad8117132a0c7c18e8d3d04f626846ac89b501b612bc5e687070eca31fc3eb8f2e822f2654146801b03d503c6713811681bf036407d405d882225c202ac66917f5014e00781092089010e2e48d7a8037087402e8043047a006c24c80f1048a159402e80430c1e0b34564401b8dc2006a021c01b01e2091424c804300aa014c06f825f0dbe1aac3e686fe81bf0914078856500ba126416682f9184d0156078849900ba015400b824501be046c01281370db2097c16a86e104222aaa09bc7011799046e06c86810d121a943b986dd028d010e06f80f109322de424c80f1048a006c08d825f0db2037c14488d100ba010c02a411b80ba091406f82d50dc22b62021c565002e0364352877302020c042c5401b848a03c42b2805d0932015400b80d901be0a24468801b023605f409b8b7b02f606140808ad90d4a1a0c0218b71004e12d46bf87cb0e9e0dec1b08bbf16e5010e24c805d02fa015400b824501b20404353869501be04f41088b75158202c4012804282f7037c00d849916f203c209ec49900ba05f40788055002e091406c80df030a040456c85d71a8e08445b98ac100b600943444137823605f406c83fb18fd046e2b2801701b229f453d83fb09de31fc19f82cd02f61c0430586190d7d006e02e80f10c1e037c14488d1048a1264143811b026e2a8c00d41378c1e15941668a7882370174120805d01e2037c14488d1048a126402a828702360fec52f411b8c1e159400b8bc10dae294a078c0df05122d3402e8499048a03641448b1d095a18545a3405d85060a2458782830932091402a805d15fe0fec078405d80ba091406f849905062d9c3a58b6c80bb0a0c06f811b14ea272c4e682450aca126402a801701b22d9c0e483fb043a2dbc36b8779184e26a479186590e0205dc09e81370b8a1b64602825f059e2b5c0ae805d0f2613ac2598580823712640c383fb0235061e122849900aa0a0c08d80f18aca005c82489c7012312ac2b2801701e22f3479186090c0e1c04048870282370a0c57f40558932091406c821b01be0a0c14482ab05b609d4520892f1256072451d83fb030e089402a8a0f180a05dc63f405587f6007c2b280d90e6630b46d18c7f0c12181c3808707039a05e436c87651bde097c695811b197a16a437486ed0dce1b8c0d887570532015427281fa830f086c141827514760b6c1448a410932007c122856520920fec06f81c9125624bc06c82ab143e13a45e68da318fe1c0438381cd0db21d3c3b28def04be162c08d82d905ae1824157823f030d0abe2d586b90d6a1b8c3a984b9053109d616d8499048a036410d828904ea0c642b2860f08ee007c1fd82af0eee1c246154477847a288213ac2db0932091406c821b05060a2414383190c1e11dc50c827488ef05dc6028a0a8633291c52584ad0c290b6e122821b01be12641418289149a28fc522831914460b6c50c861114910c6614480df0436293424c8a4507f609142b28283147e0b5412f86df0db21aac3b986ff06020aba16dc17702fa301450942cd803e0fec07842758c1e12ac122821b0932290c1fc84768037006c0be8bc0848b09d41448ae901be0a0c3168245105e232a122c28301be0a24316827515d209145a9860f1195091613a828915d20a0c06f862d0c22232a048cc271352073436c825f02ba37bc2b280d907f6007c04882db09d21d3c02e82cd0966389202ec02300ba1a02048c5a90632046c06c801f0dd21bb437386e30ef606c43ab8dbb1c8e0244259853909ca091429046bf8db2097a0a3c3fb028d11de50c8bc1002e28aa1f9c3f3153d0b3635f87811c8d072625584af16cd06160be801b01b2159416a8c150201051e25780d90aca334206fc21b028e037c24c828304ea0a2414382c308ee1d740c281c902ee2aca0e4c089059906163a88a2b146e28a45128c2702ee204a0a3c28908f6129401b80df09320a0c13a821d04362624288822b127a265449b892d124624a427184b7095e36ba06fc1c90ed6) (ReplayFast.packedGroup 6 0xa147638cf1033d0a1625084f70b2e18da0aac297021e05640f08155034206e4027842d084e123409082851b4d0a5e08781551bb207840cd827304f71b5c62d415582aa06440b28159021e37f41638c5882ab09cc0ac81b9021e078402783b9091a03a4274815520ae072c01e812319e21b82139c10f02b207840df819b038a18441638c5082430e442e88389077214a409041b982b2043c73981b9085a05a42468427009e35e42e28e31088d06e63248381192d05660ac814b03c2013c0bd8159021e01342bd4159885a336c21881591ec6109c0dc83dd021e03a46e98da6837310b40ac8cdb08623d8c08781e102d2326431e844922c60a5a0acccdb021e109c21680e902ee013c0ac8169193239cc31e844916d214547158d7912e240ca0acccdb006a043c2138431085a04d40ac8f67118e22fc46088c311923d741e084d3162a28c413d8b2082b3336c0878427085a03a40bb813502b22da41ee8d6b20663b7c6238e0682b3043c37441218ca639841ef4035884e078401a8121037e0e1c35f4121884e00d40c2848d021e10b407481e102b2072c1d981bb02420e142e2844719e2171a0acc035091a109c074816702d205641ab860306bd056601a848d084e03a40b48385021e07842168391086215c43744035806a043c21381e1009e05640a580311a82366424e81b902f6066a01ac10f084e10b40f080350342066c73981bf07221b9c142878a806b05340f084910c82043c218842d01d20d740dd803503220e343668b9109422494139438d885a0d7401a842703c206ec0c8814d021e10c40748357093e0ea4139c27302d50d76213835906ba12740dc8431085a03a4213835d0752127c1ac814d03c2124431e810f03960e3464b83dd0dd31e2c373c42d117d05660f084910c7a043c213842d02b232a462d8123154e37646ed849d093e3bfc305844917e91b86191860315751b7e33d85588dbb22f444e88cb0f62023c32f82fd193d1b5e02681f88d8b0e1c01881f88d7f06ec1ac46b98086034a35ac0e908691aae0f18b6502d603ac00942f185f60bc2354c337087904be10f812e890b141c24246a5891e0eca351c53104a91a261648ea08d0300bc028458d871a13a206dc0db0b1919ce06d8e548cd7036c84945ed81b617b22a4c0db0a91199e06d8a3c8cb3036c3c1406b81b601aa32bc0db1311186606d910284df036c137461181b6302a2ccc0db0b3115ae06d856a8583036c160423b81b608ea307c0db11f904be06d812e8c17036c3e8460981b640922ecc0db0bb1181e06d8fd089fb036c27e45df81b63aca2ebc0db0d51175606d87948653036c19441e581b607922e8c0db106107ce06d81f28b8f036c55045c581b644d2075c0db01d5143e06d850e8acf036c2b3444581b611122dec0db1f1516de06d8f7a8b57036c638459781b632122c5c0db18d9160606d8c608ae3036c407456181b620d21d9c0db076514e606d8fcc8a6b036c89c452181b64172277c0db226513ae06d912c89d3036c84844e581b616da267c0db222112e606d8f108967036c609449981b635820ddc0db037511e606d876288ef036c7c0442181b63dc21edc0db11dd055606d815487a7036c33343a381b637221c8c0db1e350df606d8ed886f3036c709436181b637921afc0db1b9d0c8e06d8b868643036c676431f81b62e9218ec0db1b510c6e06d875e8633036c5d940ed81b603b217cc0db19b10bd606d879685b7036c60442d981b6174216bc0db0bbd0b5606d8bb6859f036c32b41cb81b6072a166c0db22250abe1d18c908533047c463889d10ca133c3f1429781b611e2148c5db07fe374a141c0db0cde17d46d4427b804e17a213ac82b111623a43dc89831091098e06d85350ae1097e0e28f02849b20143d342458426094a120cc39191108f651a8141152d08e606d8560846b0a5c76b40e381b6038a118c0db22063472115cf6304e108a60e781d10fbe013c3d741fb8b2e128a0fcc0db03c241da0f5c1ed175d072662e8421208504de11185dd026d061e06d838106fe06141da84db0766105c2468ffa830b0dfc44a417b81b642020b5c01b0521051e6779043072104f65539064821b036c11a40f5809a0562073c31b0ea9025e25b8786808702740738f8301ea025c4e481c5015602fc04d809d017a33ac07380f5027a006c10a82630ffa0a4c1468043028e043451984b51459051e59a84b5163d0436055810d16962a545928ae5002e37bc0138e94821b013c01b84b5164e2bbc5948a8b0a7a05042e488008087085400d804309c605ec0a38a35145e28b451b8a25067204320a3c147166e2c7c5798b39151e0ce40b5417b96922d2c3a48a9515ca0ce43628dee828f051c19c84a71699051e0a38b2715de2a2c29e81411409051e0a38afb169a2a5c0b5c1410b921e420a3c53d19c231243ac80170db22a645dc8a82808736dc06b8042827b036c14682150036035c0db81bf049a2e1c6a8849d09620a2c13b8043808628d45198a2f145a28dc5128a1d067213a4086c83d1a9d010e0868b35166e2c7c5798ae116722b2c19c84e9107a010a086cbfd021a2cbc54a8b25159e018400b86c6821b043429e8afb169a2a5c4388b26821b04f40868ac515de0df4578413d969a2a5c59384a70d45043619c8ce1140a1d640a08683151a27ac54540f581ce))) (q (ReplayFast.packedGroup 6 0xa3438c4049833e267c4a28997002a11c4237804913e225940bf83f703d6119439e8707190230b44f989f50bb615442a482908093067c4cf8945132e007400a8f970e3a1cf4024827300b6060c108c5db0aa215242f64183932e251410884a9033e280414b896c809325147cb870d0e02067c4cb83e705a2060c4b684a90091060e4cf80150ad6176c2a4818285a30f9c5dd899f132e005423883f707e227f416b8a010ad60b440748f67084e3a9441942d7932e12a47d642d18ade12342b585db1e9e17d4727837d082636720c1c19f132e25144b2896f095a01220bec19f128a05f40c1896883e711d4238847308de245c1d6891080b7016c4b741eb88e211bc4f889651f2a27ba02dca0300b627d20dcc3ed1f21067e1478014830f15a407083c8830b13d42a48cc682cf065464040ff89e60b62063c17708d100560b389b7018e005407f894713ae0fe4132896081ff00540638167136e0fd40cf826512a100560c380c701fe006416b826501fe061c00c89b7037207cc194872903d63e9400a89b7030a0b444d94185933e005450189fd04e606144f841f381fe061c00c89b7095e36320f5c015136e278c16889e8837300544db896905a225ba07fc0c702ce00544db847108de251c4ee89d70c1a03fc39c81b881ff059c4a389b7002a27744eb860d018e11c423780ff037335cc23340ff82ce251c063873f0eee09944db87291f4a2754341899f002a27744eb8f8d13a2061c4b080ff030a273a07fc47508e6009c07f4187818e059c00a89b7030e251c4ee89d703723e3471889d08373061c49889d702ce251c06389b707f20fac4b081eb13a9061e06389b7030e06e41fa83ef033e24d44fe81eb9aca10340c9c02d0056064a0dcc187018e06e40f5826512d107ae00a8a03018e007c1398e3113e106e60c38015136e07ac00f82d1127600544db801f05a2031c0dc821f140d06e64db801f05a200540dc89e90062014409a814b02a60de400980d71b4507ae063818704ca25720c3c9b702ce00544aa8951123a0fd43968fa105ae1ce400f868304262504142893e818f031c0f582f3133d031e4cb89b7068207cc00c899f136e0b5c13980c7017e0b444f8818713c605645ed901a85a312bc1684341802a26ca194c15917b62f32179c0c5124d0b5e4db84af02ce00544aa895105a32fbc7d042739f321c5c61541eb928a059e0b389b7002a27ec4fb860d03d6274a0b3c9b702ce265c00e8f9d134609cc4cb89b702ce007425583410e0e1cf47d087010d0608444f8809313c605641428935042625da142c47508e63912139c9a7136e0fd44cb4167802a059c4ee405b80b611d42388f8f052d059e4db84af002a09cc4f4828513fe024c4fa81670421024e208837f06b2244c049848f03750a1600a89b707de3e9439787071762280a139c01504e6281c4db8a0317621c043418159043e24ea139c01d136e00540dc816787ea280a00ac997136e12bc00a804902ce251200ac015136e059c4a589d104e625944f8847108de2ec41fa87010e0e1a0c394873d1f4a11944f78177050a277c0ac840d12650a160f583f517621c043948fa513de18146dc8b9a84e700544ce89b702ce00544a28285094e09cc4cb429788e211bc7c94285850a0a5c1688952852f252414b89f305a315444cc8d691d1613cc16b4297852e12bc108429780b6276c2a8847508e20d944cc860509c622ac1b485c30b0e1c72142c94d13da274c257827387f6084200ac99f02ce00544db41eb88e211bc5d883f51b65005627a85110a2625141398927132e005401b847108e611bc61b872701d2268c47188e107960f640f54273806e154c2a584f508e611bc0aa88f51b1617d41d6858111c108467cb87171ba107ae2a585530651061620881848373406c0cacbdb1a89059e0ca816717e506564cb899d032a07ac4db861d02ce1454302821107ce25fc48c871d0e7a06e44d3421188ea07cc1d283af119907ce1fa89a683d727b44e989b703d60fd44fb41eb8c3a261448c871d0e7a059c28a860513ee06e6238846f08c5067e1fa83fb12d106560b383b7133d059e30e8037133e25fc0448d7702ce00d407483ad00a2357c6b1892706b626744cd8919174e05620b3c47108de238c4cf861d006e26dc0b389930aa226b42a9846f18ca365c44b847b131e3e142e488e482cf00dc044847508e211bc0cb89a712ba0fe40b38d631226245448783cb0b09059e01b8089032a35e46bb85530a9630cc009817b059e334c50b406d9fc20dfc03680710d4a0ed20acc47508e60d1a0aac06d0cb1027e2a8852702b2191c30d85f7013e0bcc0aa901904220b44333843482b3142c29382cf0b023df421941558c62154401b861b02aa35dc6bc826508f605ac7638fc9098d05566a481a0829b035464888b282431c8475040a782960de46fe403582b205541d680e9009e07842168427091a06e4090839b006a043c21880a70336059c0a686090c5e384446c414d821e029c0f0819b037e376436b81ea814f05640f080a7024a0de46fe8dec814f05540ac819f0712029c0a586d6814f05640aa83ad009e10c42138035091a06e405381e1033e35dc768817b029a3a620cfc155009e00d450b8084814f029c3178d8917ea07cc351910482ab013c0ac83b902aa09cc0f08427091a043c2188e491852) (q (ReplayFast.packedGroup 6 0x5bc145819b2029062e1d7804f03163afc45f8f4311f2313c75e41b9802a0cd2015c02b0731059e4c080370372131a082c10502ce352a140c03704f7018404442738872409c219426f9c0601447118bd505e9097e20e838704bd094e2fc844907ae338a070caf715da2bec56d8af5150a2bac25680e10c29086656f8b1515621b2458841f997ea40aa0fac48f03e907ce36b8f00836338c428140e798b23fbc85686d6800b00140734091800a024202bc00500ad067e00281b0831f001434740db800a18ea030c0610b42036a06eca9707ee2d1206dc0610b3a063c1aa409f851a3b1a030cf870622027c06e819f03e6018478781a102d6036c3378d79074507ce31883090da2068206ecf87013e018407483111fde2f1406e409f813e3e1a0dcc0310445027e08a809f01d20c447638d810d95027e074866f130206e4276855900720a2c04f83b483730a2c78741ab83c2066c6ec81bf04f5067e1888f871e1e053c1298b8f040a095460186290cde363a0c6c53d0032125a06dc61d20aa3d4a068c12503f1018618780e9006e078c03080d100fe02fc1888fe9031a410405d8169033e18b40b5872120aa3ba406d419f873616847e28fcf032337ec5488f5a831b03441888061031a13ac0f180bf0b32045402786b482930b2485840d181a237c403080e9029103460f1804b06222762030c1e300c203441888b8e80c306ac04d8ceb00c234c41338e8680c306ac0cf819119d6035c05e809903722eb40f98060842335a42708a65047101860558acb163e2c4c51780191656018436341f380fe00dc7d484db17e63b7445582d91eed06e60d58099032206e41ad84cd017a07ae00d8222837306ac05e819f01d22cd458f8b13145e00642548027009e02ac4b58db507ce102421a41ab83c6034c03f8ccf0c9a0c4405d419183c606420cfc1e301d206540cf8191813a034c0dc81910096027403f81e3172e0b6c0768eff178606aa0dcc07f0c9a333c05d41ab97ea3c9424e8d40833f03a4475419581a2027447541938a9619044d5818789ea00dc27685270a52149476e8bbf06ea2ff436a8e81222e1ec4420888702aa295a0c2c8e70f6e209c451865f1bea06ac5e94183871e239c413846111ad05f623b8512802b060c0be80150bb629a20c1c5dd002905f62a5801508f213cc5ad4081942e0ed2024c5bd0625005633a8037029e006c4c085e3011222e42da8d77010a2aec6668063044613a42634005933e020400280150982176c2708037009205f40c185f91bbe02220c1c081000a005426085db09c215342aa847108de07cc20b836304dd01761ff805c82fb012400a847508e60ffc208805d119e10cc21c8011075e00d40414005800a266a040c997134e02044d684a902fa00541468005033e060c4b189c5137e05041fb8181062d060e040803f02fa01240c18d5d0146381460282230136080c2b34183810200fc0be80150446133464a803b1d12083a0bfc4f51d4e38c2040c0050092267c4cd8927018a01b4040417d85120052040c0c502fa2e7404080350d8a0ed20bec03100a1059e0c9805081ff03fc6eb816681ff35bc07f41678a92186c16c40ff9bae138407f84a280b701b40424005800a268c02d899682b30314063cdfd00db018c032866a80b7005402d84a91a8a1a0c3808fad051e257202dc015133e001403687130e221a0c39e871b0e02056402d828f12d9016e0ac801507fe11c423785db0ad6016c302817f1f3205f4063816682ff0054147896e82fb00540be828f12c905f6024847508de01a446288bd075e020a0b3c8bf002a15f431c863307fa1bc43bf85cb1191056600f8fad067612b41fb8a0100b6280a036c159050a249c109821f12f10016002816700da25820b3c167000a3e44395870f050a25cc10a828512e611d44ed8d7f042624c20b3c00500da25841f689d680db00144e9804900da061c395870f050a25cc0be8167126105f600a847508e6009c1a5834d13b612c4080c5db012501b600a82811371001600283e907e201b40c3872b0e1e0402036c95d002a0a044dd4005800a1c0434187291f220402002c47108e601b41e283c3000a125419f406d8e561c3c03681019a8a0a14080821f009225b44fc897902cf03144f0410182b2067c48f406d8e561c3c1428159002a059c03689391242176c261809393021382036c1670e561c3c142806d12ea08644fc406d803e059c395870f050a01b4109897880db0a1410c805b185625ea02dc2110029012602d8049133e25144cb801508e211bc4d3810102fa05fc23287390e7a1ca438381b9185a3204049806d13ce176c0c240938092267c4f4809313fd05f65dd899f091a01240cf8997002a15f44b1837f1cce01b40c1895712de247c201896d0bb6130407c84e1083e105c2a6826e820325144cb8049033e267c00a817d020225b42ed818512de30b40ca8700820325144cb801d08ea11c4239846f02fe119439c87410e7a1a0c35687071ba2124c1a680090201060e4cf8bbb091a012400a837f00623d246cc8853099e0d8420f85090bea168a02dc99700b60fdc4d3405b833e265c4b483e912ce060c4b1817d12da016c39c81958d060564142891f0432255a0c1c0490126267a0bec9970952251400e81950679016e00a819f12d20f9c4cf847108de15ac302846902fa) (ReplayFast.packedGroup 6 0x3592085c2610541034e6af85130c322492066cf0d14b5015655f80551b16149c3338039007a10cc0a983ad1975015601b8155007900161bb810b009e03342fa834b185e227400282ad1c7a1dd44324005821600dc23f8377022203340028821185e2274463834b046a0e6c02a86f70e6a21fc2d088d30686034c07b8407077e0f2c20588c081a70ddc23f82350736042c0668111000a0d2c01b8821185e227443f902b06da234c2d088c700aa1bdc358900511820f2c1a89063080d03360028cff10410016085811108fe08d404e8377073605a40f1812906da001446986491bee033402580d2800b0e6c23f823506ee042c04e81290222120400241298d9a192464b4005806e231c0f1816903760d0c11a867307360db41b5838b030e033464a88c11bee04a42f28865046e32942d688410e6e0012088c10b06ee11fc11a839b022205a40b688d320560db40f181bb009e061c21a40cd987e03320c3c673013a04ac2b380cc82db11fc1bb810b022205a402786491bbe05b41eb8434819b078c17c80cc82db078c11a809d0c1619ca088c82108ba22fa085c37708fe08d41cd8b890216044445f845d057504462fa852719ce04441b58595198a0a0c75d41118cde061c312410b88fe08d45c4852706ee1204241839b0f62232c22f845b104222fc1be88c1021605b41a181110e860aac44e832d0dee1cd46528865056e066a088c343055605a4293830d113a0cb437b8735194a21940cd90850221066e3f181af057e23220b6c39b046a2e240b4852719de0e5c32a8841011606dc0528f61215a066c03b812f0a0a0c3444e824308f9042e1cd823517120df4293810b02da0dfc1cb83811dc105b61cd823517120df408581690a4e05b41cb82d5036e02940cd83811f4505b61be8169192a0d4c01e838502da1634713438582d20f4483f8ef88217149c0858bdd1dc21fec1bf835306da3d821c0c1b707c50dfe6a08c9500790df629383cb1bc2191c4a7846c86ef114446184530575074e18081d308be141c242863517c90dd635c80ce855f0bec157436980c2188c26b882086cb135c0d08820861f00dc187435f87760d7a1b1c3b506c308d409e435f971204f21aec3bd02790d6e33b886280e32f7400980710d990d6646988ea82bb301c372815c86af13d428985110c42061a19fcc2117ce0ef2038c07103950bc62da8ca685ab0e6c5c48fed073d0b2e0068bd50096388c17a40c7818e0aa215dc06110410aa6382828d0e0a0a2c136c277059507fe15d900083fb360c34440cb85aa198c5cb80ca830301fc35541498b3a09b40a441759906181c0ba402b806200aa09ec13d151e06045178b131eca0bc459a8215043a2ad457981411a2904f6599813d162607fc1fa8356827b2ccc10a828f16722ad41438b13130213440c08a2f07ea04f40fe41ff83020bc459a418183fe2a3c0c082a904fe2ce2154cb1303fe2a3c10f8b35003e0fec15441ff843e0a3c59c8b350426086c55a8af303fe0cfa0fec1fd06af0a3c59c41fd804a0a1c5798019095e406c4b58701174607f414a833e83fb009459a8cfb03fa12c4049886f10d210ac2a2886c827b2ad45898a2f00320a4c80d8701174600a467d8b1f096204f219fc27d15c10bc65898a2f00320aa658982f1151e006c57982f7167209fc57080d90b1228bc10982a915690bde2e4878e85e32c4c254833f0e0e1d9413e828f15c22ce42b2801b1aa62bca16bc4c101250aa657080d9052a0aa451780170282009416b869300890aa610f82ab03ee088c0c0c0f71eca086c579821f166a084c55a8ae106ae2ccc14a80f7051a2c140c082a900c216847fa880d1b420bc2154c28d160a084c55a821b15e62b8414a835905ee368415082a91fde083217bc28d15e60bdc43d88111d8e3fcc3ea82b30fc10bde1468b0516662bcc3098b3706b60d7417e82f7101620241978d0b03661f121aecb33051a2c143098b371d8e1e8c0b18ff3029e1b4422282e71e0a0bf442b435b901a35b4763816286b31b6c2cf867910c20bf443b435781ee2ce477d8bb4869b0f9c7a18c5711f10aa615d8331065e18fc0da82a88697013c3f14347810e43ec29a40eb972e02f407543418b36048207fc0ff1ec6163c6b5433b893a024a19acf3f01250c76301831c84b32da47208d3a846f0ddc220823704b10ca631e8490862f230c410845911950c4633d855685e30bc4440430f80c21452184cd5705450bce88b831285b7132477242d797461b644418cfa85a31cc44af427b84f6145214bc4c102010a4624e8660831f063c35742899a62183a142cb811ed5093e1248037186e0e52124c5151e5508c62f0867883bf077c410418b969a17245a441638556400471e816305562604250849f219d058e0b1818b00c2357a0b1c981031600dc1558fb30a9608c42da80610a2613d40b1842b076a0e0c111805102ce00aa0b1c98103160aac7d9854b046209242da85d30b6600541428223049e003c0b1820f0fd23f2a142c0371c4e093e1f08da68493045415580611302062c33a9001051e34747c288b91ede16c42d785d7051643348808cfd09ea36144e1418b93020aac1e6412d840e04b20aec15d044e09220bcc179033d04be4c0855a813300dc4e080371d1a19040978e17006e3a2c0f88649043e10ac2128dc5031606fc05f824f0132)))) (q (q (ReplayFast.packedGroup 6 0x11e025804700e6362428088af0182012c00980c9064204ac0768173089218f410b40478462012c06080c9008e05c403780cb0f16101c45f4171806e095c7fe83b5043e3cb402583b5006e095c7fe80470c9205c41bd8187094a08c4062821f009e10f4135890316462d145968b471686299c59d84b50672139c1b385630d1909ae02580c50192045482242578b16011c1da823100960304064804f154e3b2c20c84cd1a0a101c1ed86c104fa1b6a023c23100960304064821f009e00dc0768b9700de01ac20a856108761b047b788b91ffa4434023841b1d71061e2528231019218b4183825707a60b840c386250ce20ed212bc87f006e084c71642178462030410f804f0c8e192412b82171b4908c6062828f04570a341b241ab821e06aa0dac04f11ca20ac3dc88a7055e23a2008c01b046208541988f45065e1af4361863d0366004413e826505d206d419d850d02dd06d619d82328023006c19781b703660cc431e8231042a1b0c35e8c2300220bac82182c506bd0046118821500360cc431f832f036a0a9c0b5822b04620cec00d816b04d60044118832f036e345c611821f079e128a10ec33b0be60b62108c1911ed906b60df81b7065211220d0c8a507421eb2080cb0915d640b47b640ff843a176c0d08037051a1af407f8101009e130c25f828f04fe0a8c0d68d3f0fa603820d6c101098612fc0d085db04fe0a8c14686bd097a0cd4027833b00c234243e986bd0a7d0686146828f034202241b241a18202176c19d8297052201847f78d3f1c360684763843a8343176c0808061097a0cec14881a105060a5c0d681e717ea33c41cc831d0cf60842148c405021e0d541d44283838a2e3c25d90ac850300fc2ae42718b3a14ba0f9c6b10e6a1dec06dc1f31936009c06d426f8cda167407a862881b7197c18a8e75081e17bc2d384a713ca12d42bf87590d0e1a0c3a785e70eb6147406d425987ce09643c54243841a31bc41d423b814a20640508f60846f13dc086422d80620b02114c89910460bfc1ce40fb8a0e08f207ac5f30be223c445c40f1821e078407a872281bf0ec418940d7803e1ab407d80d701fa0fec11080df01ee08b4114823b15d21e2c1fd80f707ce2da4209857901e23b3c10d82131dea096413b8e430aea08dc121826f20321f143fc8b4c84df0f9c3548c7b1df9090e79480611e8a2a943e387c10dd62f6211dc01f0d5a088406f827f15c508de0a9806b022d08b610f8229803e1a6435680df044203f41fd80fb0012011451b827f147108861fb80fc84230ee45c1813c83f33a2c10841f59c8207d464e82a7086a10e40da901683eb18fc2da827283e7075c313895883bf3cd451941b9894213d4116404d8296054c02683d320b643b427441af80360cdc0d78d1717ce19e41988f451882014421d863f1c5e341c4818b46835f07cc00d8337042606bc0f780511c0609bc1af8cf314da00ae8218ed5005506be1098ab9043e2d2c25b8b4d067207cc00d83371a222fe421e843b0c820f9c2048e41037206bc82181df166204ac20a84e705ba2d04574856909360f1a0d7c01b04260cdc0f98d110876102421e83e717f2190455c8afd03ea012c53681af027a3b5c7cd80bd172e03ac0768ae916820a5416841f580362fe4320863f066e01447018e2706be0bd40158e2f08860c2a0f9c01b066e084c027814b02a60d7c67981df00b629b20efc30307a506e6769868081a306840ef40a9906e208a04fc51b1e7902160fc80ce8103089c123407797ba0ed2031c037011226040f98f591cb6006c01b82651c0a3dcc031816303ea09dc1934063806e02140318d77199a01dc4c081f30dbe02a40f0831f013e127c8048080813f00dc6bb808500c603440f08ccd063e26040f98f591c0a3dcc6bc8e5b003638c40dc826504e207d404f8c97069a0f940ffc4071ed907d6030817715da2a1456d8b6301b2435463f8aeb051a3b0a0f9c061015206e401b85531abe36e42898d77010a11dc666806303e6078418f80d10b8107ce05480611b2200dc6af8a651ee635e472d801b02ee09940b18aed150a07cc57e8c2715b605647e4803c83e7018414690d515d502a64c080770151073658c8a89163a2ac45da8ade8153157c337867b006e156c7188d791b723be41b040778a4626047f380611d4600dc2a58fe700ee14a474782650036039c0b1832680ef01dc29188bb0a2501de01b8e23051a14a429386411302099403b82810ab63f9c1cd8d771e8602a445f8d2d0dba07fc0b641bb87360d620d7c0c500a1065616381f282470e6c0ca40f5824603d20aac1bd02a906760e6822881e30714078419b857a0a420c3c1c50d1505d678790c682db10b429c4169851e2372099c133059d05961778b9482ab05940ce40af839e02ba094c66d179104160188eda81e306d430540c7851605540a88051051e087c0a880c701e204140188faf1ed214541a0828f043e27848638671025103c60a88e6d020a342c4c080c7081a0544147826504fa01d46ee8d651c06389c0788167007205a42a981f505ea05d432382e7041a2bac5838b0115ba1b2455741698a6e29a43e9882d14dd031e147811500c204140a880c7087a360c80c8514818f041403081510a2a058c0638cda820b0884082823a82ab055412286ce82ab054470141298c7e054421e84011e8e) (q (ReplayFast.packedGroup 6 0x19a402787e30082232471e8e750bde14f42be86570989024e020889d009e1f8c0eb8037118e323403981bf03e21bd43b384251192107c45f84911b8218f4465844b1186160c22a407380823f02035c041027900160028c5e80cb010406740478a66400a020c04100d601cc032804700ff0e6c8ae4073809e38f4023ce7f008301fc039804703de32b40d182890082024c0f781a3195a0b0c35e834b112621441138047143a2b140a0828b1501024e0498821073602ec04c862a817700dc447409989121d1435b845f18f208fc37740938736074c410407f806e01cc161804703de32b40d182890d7a0264032807f1136141c7ea8515012501fe03981ef058634440d18cad008e0a2435e809900ca00dc05d8ac50a2a089c03f8afa817701944238065008e0e6c02780370cb6089c3ff891b143a0ac40a0843b10f209e4540409980ca239a049c04715a2019402780930fb60a2c11e4093844e2132039c0730083006c020407f8a0e2152020c0611f12024c0f18177008e01fc1c983050c1e1e24145828d0fd629b40a08099163623ec0204099890e035c1ea407f9f56013c049806100ca0e6c01b807f017e02ec04c804f01260194023834b047a0454764856d1a9a13aa020c0d70e1602ac02080fc817f011c02780bf161a065c11e87e281333eac0498177008e02ac04c80bf146a2c6c5868197152e08f406e8b4501ae088438580418d4e1de434a8b490082085455b40bf80c201941cd80370299026603f804f00c201941cd8037013202ee06a85731166076417e81e90a8621ca04cc04f00c2011c17787e321aa08f413e8ff8812701941cd8037061e01847d58afb01aa321c459407580362bea039c06507360e9a035c04700d604dc43f8b77047101ae43f859d00d6178407a823880d719b443f859d00ca01ac00d8f85076a325404e839909ea20e2035c59d003604a2034c04f006e38dc283887280cb0e6c3928065003601a442083af117a147c04a806b006e231c44e804f1c5603a4338882119260bec3798c0702ba330c4438225055209c471e406b806e231c44e8669009e1f8c0eb85190da63ab479e886503ee38f41778da104de237a034c06503e2011c7844065806e019404c806b00d20854716406b80ca00dc0fc406980d6107c0f8806500d2024c03580730a6a06f42f58d71067624341d78bfd1b6e00dc04c80bf009e038c05d8dd300ea09dc26f8da6817719c47a785ab01fe369a03ac037013213443928dd302d60bbc80a80df0c7a108446d4073808e01fc0aa8ba109d501ae032801b00d601a41d7833b17fa36dc0f88725009e01cc1a3830904fe09dc392804f006e18b471e806e80e70cec027803701d201fc6fc87d300df38ac57d406980ca026405f81f10cee1094034828d051610ac1668da680d301941d780bf008e01ac21280f909ba19dc04c81f10e4a013c0378069068e01fc21582cd01fe1aac77681bd017609f46ff837310d60b944e1406980ca137433b801b013202fc0f8872505e239045f085b51b4201fc03485210bf210ac1068b0280d70854032c047003602fc0f88725075e013c05582231f0601ac06080650412082c03a8347084a1f4c039407583e200dc074807f187e38ac5b280ed15f62d2458d823d152e2cfc69a8f3880cb088c0f8803700ca0c8c1078f7f1c4217ac03090d50491019611181f1216e0b6c0628ee900ce01fc03283790536059488b8075051a0c4c338907280eb013c03a8aeb049e167471e40c59aae0a740338e33115a3012060c1f1006e14541878d690a2219c42f5853508ee0a7c107406b808e0ebc00d82231f06053c1028203040202fc392806b00ea38841458f4302da22fa03ac037110a09240c0882c80d7053c027828d00ea1f4c82790b10b3e164c296806b048101d60558073944e2bb45778b631c2901be04986770a9e08747e1406b89fe11e449240478462087c03782c900e63a84390828b008e10ac7ed404780de0b2410f80731d4216c42d7911f046203040238f6f04aa19b425180c50e420a2c754806b0192175402584cb0b6634a40278037076a07f47fe836b07ce13f424c82a90e9a29b417b821880e708c4037821f059222e46808047009601cc80a806f1a02012c0398643018a0324182902f009e0324062804b00de087c11882c91ede22e468080730c86162c06583050182011c12a839b00e9032e1da867700a604ca03ac037009e3bdc21a841511f22362039c0c5008e00dc28a816e80df011c062803700ea14547f5803700ea145403780470462031410f807315f501d603780470462031410f801b055201cc06580c5008e006c1548c2f042609f403a8108819703141b28c2f008e0314027821304ee01d43e94073969a2d240b78213051609dc55b8a9711f62ed4573406f808e03142828feb008e29fc7058c2f0a0a08c4062821f009e01ac53682a902de2e143a68213051609dc3f5806f19ba0422037c5c900c21414027865d075e1f8c47988211122213c4808139027e057c0e1406b808e38d43e440478462011c02580c9018201ac03980cb00de1294062818711f222fc0b6842b009e1f8c39282b5051613c411788b70566242a035c0c90182011c1d78bbf091a012c027803701da2e5c03584151d6204ac1f28e8304c504ae2a3910d0c9213fc801823280e708c46d38231080d) (ReplayFast.packedGroup 6 0x416c72982ed11da023c3f880fb11d1023e715818a80ef0aac177807704c217fc0b5812d0117416c33f407b80063754155808b00f601dc22b82610216191c1098c5b05d1022e1558dd50066000c13b82e317a20a843278c95042632a42ae8cbf06bd01ee1558dd50066022c09a8003150e2c2c03d82130aba3c040da85c9161e3a2413f843315ba2bfc1f38c7480f70a4c1558a11155e09fc587807b094e172404b8a2881170cec10a8d3280f70a4c10f821318ce01c203bc81300c24352038cb0b16022abc57f8a871dfa1a42001c2ab1baa39f4026827d051e0a2c5e882a1054a32540fb82150c9e000c1328071020e044c08783e1055601dc4538cf7019901de01982ab00a63b8c03b80cd11f201ea03bc7b91092361c4154071809a00cc155908f00e20e6c03b881f1dc602346fa808b11d220ac69380610a0e23b2045c2b3087204543e14077914e033421c811519ed01c601982ab027a01c445381a1019a227c21c8cf704760e5a001c647042600cc02780410e42423c476813d19ae01c417488a7114a000c43e4013802609dc096404d937a3752019cdd50556005403b8e3d0066023c02680a1014a20fc0298015014a20fc0ee8125006e32dc6488747012a1a7c01f80b9016a022c0ca824c814b260466f8c7c814301340198e3d1baa2f1c423404d811e00cc26c8dd51c7a049401b82ab011a013405081db1bea029401f8b990d3e1d1c37c832b05de029c0f0817b01e1029e65b8826814b023c01984d9009a0234155803700ee38f46ea8125014237d47808827012a3242050c4d91146077424587470d3e02e405b803f1e0233da04ac1251e02113c4168e531025023e01980371baa1eb43db8053192240fc17e82fb0f561eec74887a48067375471e81251302005401b82ab006a19ec188809b011e00cc3d687b90f4a1ecc33281d105f6025428f832b0de6301c0ae824b0f5607dc0854033806a2604019808d006a005401b855b1a321b7c1cd8c9d0a2e30dc0fb80b70d3a092a047c08f0f4d026e4c08c7c811f20fc424880310860934029866505f6023c64f40779c7a109c44e8981002a156c02982ab1baa01dc4c0801508460eac0298037105a060c648818480ef390410481310b7e2f4401a8f010dae04f412f80f300ed024e00a855a80a7014c038804f009a2e22038ce3b0696014c1cd803b0a7501560d2888a80a738f44648dd500a6013c3d880350556208402a803503da0494027839b062e409c65d842d03ea18fc3208b83084e3254152839716d206b202ac035105a076c3328035009e0aac19586fb0d761a840578c37031202cc07b828080a719c41cd90271c7901361cd803b802a04ba01cc0611042186c30f857d002a006c7458d690b6e11e42d288c9061a09cc0ce889d09f237544c34033839e076c40b4015930200541cd80330cf600e42af8037186e022400a803b0a4e29840c98c5514c500e601980150736336a019c015073600ec11a81b90a2600541cd803b046a149c01b82d506e206e400d866f0bea00cc4c082cf00aa070200ac03b00360134293813d0aa2154c1d680150a162afc029803900e210cc0f28667024e160425c8e1b0bea30cc62b81c702d5014e026813d002a154400d8abf075a00e421e4015809a04f41d685530a4e00ec00d89ab0c5e0e6405280151abe014c3238093041e2f8488d4093806e014401e4053818204f200ac04d0a4e00ec4d583990142029400d8b5d00a610a4217813d0aa236e406988b9002a44ac5be4015827a00ec02689ab0c5e006c2938399014202945ae8ca900a616ec6af842f01a6083c00a8117037e0eb4079826704ee1134078890304b202fa029c04d0a4e00ec4d583990142006c0528b5d1952045c09e8553036e2fe40e2862f1b72357c11b80a7042603043b085c10846104c2d18b7d00a609dc0494033807633bc0dc85270bea201c019404d8036026c09e81590a6e00ec01b8981018e3aa405d80c5048a013418688210f6230dc42084d720261b741838886809b013470186ce813704f400d8063007a006c1da8337006e026c36e8d91186e0aa4062c1ab02c5026e2a880370036026c55f84b9019a2322038c01b03362d5201dc01b00e23e0c01e80710076425a049c243020101c60628213018a149c01d80710aa6241c1678417045901c606280711a8600ec6af407180e2031401b80311aca00ec5be89ab0ff501c60628981003600dc01884c70296149c0a9807118ce359401d80ef01e6149c4c0810304fe191429b827704ce018c0cc820d14de024c0ff40c5803626041118c95082e149c01d80c10a260e0c1b78ee88183154c0be403b8036030429380c5007a00ec6e684e4818b0304293866f003600c44c0803909ca2afc6e6866708660eb413940c18cde00dc00d8f83007a383c018805b157e35942778039099e13246cc8d0b0c361044068878b1ed902fe01b801b00f629cc685883a81772bbc57c90a715d9026e0748c368133026c02080cf1f82084c67988ea81270fcc54340738c7e104c2e2405f913a01ac02f8005800a231202fcef7117a227402787e303ae00dc4638c8d0de6301c039809b10822eac0fb8cc3044a07140df808b03e201ac37b877b0dc61cd437d83150156024c2ef88c1023a067c02f80990572219414c82ad028a332c65280170bf9026644e8037118e))) (q (ReplayFast.packedGroup 6 0xab4046818e80db003401d821b00aa01e2016c00d0076087c0288031006604f410d8055005a389c701821300da01ec178807f06be0cdc6258081055a1e7a040c7a90742219a03fcf2d1dc101ee001833706be10ec73b8ee080db04f410f8af90a7a2bec12286cf17e6135201ec00d0076086c02a8e3e8077055c01d806d02a208ac01e406d807a055c0a8800d051a01b40738082807b05447a188bf001a10b403c4033918e003e03f800f084e020401e807b064a00cc01b842d117e232c46487b1086e2302007c081002a260403f809306220e6c03d8325001d020603f801513021b7c0498f271d5501fe4c08093073600f403d832500663d0203dc89d1cd200dc4c0867d002a34b2034c2fd10e5003e01b8537119622743f186dd186e003c463803d9302005416483cc801f003c46383250066075c27d86f70ef61cd435886fd05fa232443280db0b5223042e688bf083e00148ae400f83ae13ec3798c07118e00dc00782b5137a00ec3d88841007a02341138bde801f231c192813503ae003c0198887119201a473588c0801f231c4c084fb0dea1d9c3798c070df61a8400a803717e20afc2da80551a3a00f40fb820900f6003c0b18afa801f15f4463867505fa197c00a80370f622104443876d011a2eac1238beb0c6a22f411f81a90c2e0c440078cc080f713ec3798c070f622104046808080f32e241ae406983ae256437b86fd03e501260208f3080872bb457c8afb031a289a000c00100f6003402080cf19ae3a7c0308043039607c443f8c69205601e2000c00d0082033c03d807f010e0a34021800d00823a7c02482d30b7a0a2c13b8cd70156000403485b9180a3a5a000ca97146a2b9c5a6823d01b21c7c34b8000811702ac6594087803609dc03d828d05de0a2c5428afb1d86003457e8adb144e0244576407f80f6003402081ef06e901ee01b851500f601046f98357205501ee0208dc100f308d40354065806e129462287c480bf1674090404b80ca003600d8041027a012c0068079043e23ac79681ba809701e4006821f008200dc7e990e500be012c03d8f6f00d623ac815816f0132410a03dc04b00be00dc10f800d1fa6439403c8041027a23ac2c9816f0392173a025c05f043e003402580790082030c09e88eb1e5a40ac7cd8fa31fd2021a02fc037043e00347e990e500f2010402f80c3017a388409e88eb1e5a3e6c32683190322398c45f405f85de087c0068fd31a0201e4020805f04260a3409e8deb1d3a3c2c45c8aa511d619cc7664079808200340f8901680df010401b806e801b01e40208037001a01be6e08514801b003403c8337000600dc037400d801a01e603c8041027a23ac03d8061008231a481b407b808204f4475809d009e01ec21d87f7042633cc10f8af915da2ab425b8079066637ac52d8d950a7a2bec25287c904a6058203dc0790666000a03cc06b00f606ec320804111d63bbc10f804b013a0dec0278e4d00062bb421d8aef15f212a420484b5068a1a0c3808fb700f2296a03dc04b00d623ac04e8041009e01fc78f808b03de01ec7798c9519f20412045c003105a10ec5758e5f062501fe035807f11d602740f7821f00f6012c0208e170c8240ac7d180ed1f36193407586bd009e00dc109828d02fe06bc3c5808b039a434c5c5856504ba192c54a408b95da2be45568afb0a7a1da203fc21f009601ac475809d0082013c0018aed08762be43fb8213155a3f9425b807f1bd63a7452d86730aee3654575853d04ee0c4c57d84a5222d01fe04e80410fee212c2b3882d15d609dc32182f280f707bc19b812280f3159c63440718282368a031c015008209ea02dcae714b208fc561403b80e200ec02a8d1f006500ee01b805b00aa054c01d836300aa01e468f806300fe051a03cc05502a20154031807906fe127403d81bd038a13a203dc0a3021901e601d836300aa108c1a78d4316c222fa031c01505bd01564c0805500c6005401b89811a32380c01d8213194e389c3fa805106c634b43f1802b0cfa217c154407785de0834760881480e3260402ac03b002a370a01dc03b00aa054421688bf1e8601542168151084e22fc0388971032101c633d83ad091e01542168151084e22fc00a80370136398418d819080ab015401b89811c060eb419b867b002a084c68c855902ce18dc6538f551dba15bc835807120961f4a038caf515ee10fc5784055802a19ec01b809b1302380c1d6839b066e00fc1098d19217a329c3e988c90f622274026c6652046322c04688428027005428a400f82222312001cdd5000638f2006c0411b81000e092804f009a00cc0018dd500f6423c2dc833b00ee022c007800d0c8e17cc17188ed16162c3c2e48054801f3754001807b0b7201dc026908f00660aac744828d04fe2a1c1508add0426325406c8a291602050400b80270fba1e743f7868500a6023403c8d22801b375400185b900ee0cec14982ab011e003400782070026088c7ee8070811f3754001807b0b7201dc19d8051011e2a1c5858a290b222c3a047c08b00f637542dc833b009a00cc00182ab04ee0b8c5e8863f0c9e023c0308095114e014c13a4095811230dc066408f8066190c189843b03ce408424883d3076e06c202ac8a700aa23a2045c07b1baa16e419d849d0066000c1558e7d04c2042c2ff82a5025a084c045863f0c9e) (q (ReplayFast.packedGroup 6 0x6003800100260014003c0070012003400d828d045e0c9c602806700160152006c01b0052001c0064009800e006c028800b0012003676186e68013006c0288427006a07b419b8007195210b4146831b15d62d844124007855600240288337001600340038ca903da109c21684310aba0c6c1084007800e0022006c00900160aac02883371e86001c21684310aba3db2004c00b0012318c0048003051a09dc0088017001a285200bc141003100260018277051a00740088009163a2b7c51584ab002e3d0c58b860d01c900260018277003a00441468f43001100761468011142a2a2400cca99150600642b29049152500262568c25001203642f48a2480070044155803f00a63d14001400d944a192c51b40078002004a002c011007e00060008169009600141b288bf051a3d0a002c005083e00a2002c0290002168433886250be63fdc1838061000a00341198039003e001a006c01b051609dc16f87eb14da016c3258d54800300340008063051e0da2000c00d0b3a1524000400d809e0034000c00b00010056020804f00010036031805108fe006c30280151e8600345428aed15fa2bdc52d846b0e762f32006c051002a3d0c1cd806100360cdc01e85050fc6208444e800d117e0ab415982fb085621d401d8fa7013e213a00ac0510ce2003e1458058800f003409e4001806607ac09e801b00a20cdc0078007074230c400a8051003619dc2158431084a325401090cd000206e43f2400180a219dc00d90cd06b606e400040078066006c02883370062001c0218677086200bc156802d04120a12003c315144e2be45768a5b1bd212a400e8c111c1a1c2c0eb900d000e0464011869b0df601f40bc8142802b227401580431861003e00a8033002200dc00d813d1eea077c026853d002e050458c8c17095a1c2c2f48009004e368c5928b4b1e72035c0128b3c8003003c000403f801e38aa006c00f001900ee00789088053003c023401f801e00ea008c011001628d2008c01f051e00a4008818b00e900a600f802904fa2b9a014c03f169a00445a48b1b1bd21c0c343802915f634bc593825b156e1c1c3b28d351a560fbc80e8b3e807f0a3c00f4029850e007a008c4d100522c9c16b800f003e0a3c13e828b161a0044029865121aa4504174401f8036007a012c1771ae2017200fca97001628d457d8141002e2c6c00f870b0d32356c0228b27001200940388ab7169a03fc5a48d35203a3ce459f401f96362a5c00f8bcd169a03fc5a48d35067900a60078b49004e2c6c00c89af007e03fc5a684af0bd2383419e81d50e021a0c5d1801b15f608f409d803714d602c405688c7042a150455b876f17c600a42d680568003231c02482ad0001014e164826e80870c940294015802a010a02cc0150d9501560878c0e8073028c78c402180720082028c015008d013e00a81f8809b2a547e3813c80970184002400180020202024c0011895011e00080788087000413d40418002031a01ec001023500ee0008b82806f0004132403180021eb2017c0010f3900b600087a8805700043d8400d80020ee2002c0890003006c000800d05de0012006c00d008207bc199802a80030034020800103c60184015c01306e9000601586bd000200b402f8002805b000435e80030b3a052433684dd0e4212ca015c02d0d7a00160158004805b1af4015806b006e02a435e820d00020104027802d005e01dc327902b102a011c130904305cd00be35e820d001a010432485ff0c020212016c02d0d7a0834015804f005e191c31e85ff2282178c827859f1a0900be35e820d00620104016802f205600346728041039100c60068041094233a413481b317fe314a017c0410c920e2c295853318a609a42e7402d8d7a0834020802d028e17ec024402d8d7a00ac03580370451000601680010d7a00340208cd7061e2bac0328812805b00b410a8aed001a2ab457d808b144d00b6000802d006e1af4035800d0082010c1ba8aeb06020bf40f1881c805b3dd4035400580d6001444e402b80960034037804103e21ae2010c0150bb1002e034800b000600f4016400b8016003401d802d00a200c410f821b04260084575806d066e123424781750ca20bd2010c00b001a00ec10d805105160b2c136400b80d2003401d821b1c4e380c109828d00e6000c57580210016094429685311d5e07ec416400b80421924039800d0076086c147806900062a1413f8adb01b22bb400f8213155a0a34016839b1c06014401f8ed50016069c17387ab1116013443e402180e6003401d821b00d2000c1478aed150a09fc56d80d9003e084c556802d00aa380c028802f0772002e0188aef004200341bd802b069235dc562871514b60164005407380760a34016821b00aa0cfa034c00d007600cc016839b0436015410f8e271c06084c178806d066e19dc21280730c9e3dbc7838e791872143c215828f04fe0a344b8806901c101ce006803b00a200c4036842504360cdc701821305e200cc016839b043e389c01786b300e60a3c13f859d0b3e25c482784e300f601a60c888730a0e228442287a100d2027a03dcaf915da2bd45428adb16c22af464084a9179d01ce006803b00a200bc10d8e0304260bc40368425023e0cdc42e8677005a087c713803f0bc610ac247807305ea23e40ad88a110d21f9c3da88450f42) (ReplayFast.packedGroup 1 0x6000401b8005000e006c117400785160002001c0010516000c002c05100020054246828f001d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23564 : (runProg 6 (evenMask 217) (s23564,get4 s23564 0) p23564).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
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
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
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
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h82 h84 h86 h88 h90 h100 h102 h108 h110
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u66 := (R u90 (R u84 (R u82 Z904 82) 84) 90)
  have u114 := (R u90 (R u84 (R u82 Z905 82) 84) 90)
  have u20 := (R u84 Z970 84)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4553 u36 36) u38 38) u100 100) u102 102)
  have u81 := (R (R (R (R Z4554 u36 36) u38 38) u100 100) u102 102)
  have u33 := (R (R (R (R Z4555 u36 36) u38 38) u100 100) u102 102)
  have u97 := (R (R (R (R Z4556 u36 36) u38 38) u100 100) u102 102)
  have u22 := (R (R (R (R (R Z5373 u36 36) u38 38) u86 86) u100 100) u102 102)
  have u98 := (R (R (R (R (R Z1761 u66 66) u97 97) u100 100) u102 102) u114 114)
  have good : Claims4 f s23564 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5054,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z948 84),(R Z6691 u110 110),(R u84 Z948 84),(R u84 Z948 84)⟩,(R u108 Z2166 108),(R u127 Z3166 127)⟩,⟨⟨(R (R Z294 u66 66) u86 86),Z5656,(R (R Z294 u66 66) u86 86),(R (R Z294 u66 66) u86 86)⟩,⟨(R u90 Z1324 90),(R (R Z7068 u24 24) u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,Z2468,Z3317⟩,⟨⟨(R Z484 u26 26),(R (R Z5809 u38 38) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u22 Z1520 22),(R (R Z7513 u24 24) u88 88),(R u22 Z1520 22),(R u22 Z1520 22)⟩,(R u113 Z2745 113),Z3632⟩,⟨⟨Z690,Z6302,Z690,Z690⟩,⟨Z2006,(R Z7850 u110 110),Z2006,Z2006⟩,Z2976,Z3864⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5148 u36 36) u38 38) u100 100) u102 102),Z88,Z88⟩,⟨(R u84 Z1016 84),(R Z6783 u98 98),(R u84 Z1016 84),(R u84 Z1016 84)⟩,(R u108 Z2271 108),Z3218⟩,⟨⟨(R u79 Z341 79),(R (R Z5710 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1388,(R (R Z7133 u98 98) u110 110),Z1388,Z1388⟩,(R u113 Z2534 113),Z3397⟩,⟨⟨(R u79 Z539 79),Z5967,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z7533 u24 24) u88 88),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2829,Z3689⟩,⟨⟨(R Z722 u110 110),(R (R Z6378 u24 24) u88 88),(R Z722 u110 110),(R Z722 u110 110)⟩,Z2040,(R u90 Z3010 90),Z4744⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R (R Z5464 u36 36) u38 38) u100 100) u102 102),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u22 Z1096 22),Z6838,(R u22 Z1096 22),(R u22 Z1096 22)⟩,Z2338,(R u127 Z3250 127)⟩,⟨⟨Z386,(R (R (R (R Z5755 u36 36) u38 38) u100 100) u102 102),Z386,Z386⟩,⟨Z1430,(R Z7360 u98 98),Z1430,Z1430⟩,(R u113 Z2623 113),Z3462⟩,⟨⟨Z579,Z6039,Z579,Z579⟩,⟨(R (R Z1737 u33 33) u38 38),(R (R Z7556 u24 24) u88 88),(R (R Z1737 u33 33) u38 38),(R (R Z1737 u33 33) u38 38)⟩,(R Z2882 u24 24),Z3749⟩,⟨⟨(R u79 Z749 79),Z6482,(R u79 Z749 79),(R u79 Z749 79)⟩,Z2084,Z3068,Z4910⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5601,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1262 90),(R (R Z6950 u24 24) u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,Z2367,(R u63 Z3269 63)⟩,⟨⟨(R u1 Z426 1),(R (R Z5775 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1482,(R (R Z7494 u24 24) u88 88),Z1482,Z1482⟩,(R (R Z2694 u100 100) u114 114),Z3561⟩,⟨⟨(R u15 Z634 15),(R Z6131 u98 98),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1887,(R Z7674 u110 110),Z1887,Z1887⟩,(R Z2911 u88 88),Z3811⟩,⟨⟨(R u79 Z785 79),(R Z6586 u110 110),(R u79 Z785 79),(R u79 Z785 79)⟩,(R Z2133 u97 97),(R u108 Z3117 108),Z5011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5115,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z952 84),Z6706,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2189,Z3188⟩,⟨⟨(R (R (R Z299 u66 66) u86 86) u102 102),(R (R Z5665 u36 36) u100 100),(R (R (R Z299 u66 66) u86 86) u102 102),(R (R (R Z299 u66 66) u86 86) u102 102)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R (R Z7085 u24 24) u88 88) u98 98),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,Z2478,Z3323⟩,⟨⟨(R u90 Z491 90),(R (R Z5814 u38 38) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1536,(R (R (R Z7518 u24 24) u88 88) u110 110),Z1536,Z1536⟩,(R Z2774 u38 38),Z3639⟩,⟨⟨Z696,Z6338,Z696,Z696⟩,Z2013,(R Z2989 u26 26),Z3874⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5154 u36 36) u100 100),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1026 22),(R (R Z6795 u24 24) u88 88),(R u22 Z1026 22),(R u22 Z1026 22)⟩,(R u108 Z2278 108),(R Z3226 u110 110)⟩,⟨⟨Z349,(R (R Z5716 u36 36) u100 100),Z349,Z349⟩,⟨Z1393,(R (R Z7293 u24 24) u88 88),Z1393,Z1393⟩,(R u49 Z2544 49),Z3417⟩,⟨⟨(R u79 Z550 79),Z5978,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1629,(R (R Z7538 u24 24) u88 88),Z1629,Z1629⟩,(R u127 Z2841 127),Z3697⟩,⟨⟨(R u15 Z730 15),(R (R (R Z6388 u24 24) u88 88) u110 110),(R u15 Z730 15),(R u15 Z730 15)⟩,(R (R Z2053 u36 36) u38 38),(R u63 Z3025 63),(R (R Z4828 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z5471 u36 36) u100 100),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R Z1153 u24 24),(R Z6879 u110 110),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R Z2344 u110 110),(R u127 Z3254 127)⟩,⟨⟨Z397,(R (R (R (R Z5759 u36 36) u38 38) u100 100) u102 102),Z397,Z397⟩,⟨(R u90 (R u84 Z1435 84) 90),(R (R (R Z7401 u24 24) u88 88) u98 98),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,(R u113 Z2634 113),Z3500⟩,⟨⟨(R u108 Z595 108),Z6067,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1788 u33 33) u36 36),(R (R Z7564 u24 24) u88 88),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2886,Z3762⟩,⟨⟨(R u79 Z754 79),Z6522,(R u79 Z754 79),(R u79 Z754 79)⟩,(R Z2109 u33 33),Z3086,Z4919⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z5610 u36 36) u100 100),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1268 90),(R (R Z6956 u24 24) u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R Z2372 u38 38),(R u63 Z3273 63)⟩,⟨⟨(R u65 Z441 65),(R (R Z5786 u36 36) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1496,(R (R Z7500 u24 24) u88 88),Z1496,Z1496⟩,(R u49 Z2707 49),Z3593⟩,⟨⟨(R u79 Z648 79),(R Z6155 u110 110),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1897 u33 33),(R Z7696 u98 98),(R Z1897 u33 33),(R Z1897 u33 33)⟩,(R u49 Z2932 49),Z3826⟩,⟨⟨(R u79 Z789 79),Z6595,(R u79 Z789 79),(R u79 Z789 79)⟩,Z2141,(R u63 Z3126 63),(R (R Z5015 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5126,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z6727 u110 110),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,(R u108 Z2217 108),Z3196⟩,⟨⟨(R u15 Z315 15),(R (R Z5678 u38 38) u102 102),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1337 90),(R (R Z7089 u24 24) u88 88),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R Z2504 u110 110),Z3328⟩,⟨⟨Z498,Z5823,Z498,Z498⟩,⟨(R u90 Z1545 90),(R (R (R Z7522 u24 24) u88 88) u98 98),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R (R (R Z2802 u86 86) u102 102) u114 114),Z3645⟩,⟨⟨Z705,(R (R Z6358 u24 24) u88 88),Z705,Z705⟩,Z2024,Z2994,Z3881⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5158 u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z1070 u81 81) u86 86),(R (R Z6800 u24 24) u88 88),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,(R u108 Z2287 108),(R u63 Z3234 63)⟩,⟨⟨Z366,(R (R Z5721 u38 38) u102 102),Z366,Z366⟩,⟨Z1404,(R (R (R Z7310 u24 24) u88 88) u98 98),Z1404,Z1404⟩,Z2594,Z3434⟩,⟨⟨(R u79 Z557 79),(R Z5991 u98 98),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1654 u88 88),(R (R Z7545 u24 24) u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u127 Z2850 127),Z3704⟩,⟨⟨(R u15 Z741 15),(R (R Z6394 u24 24) u88 88),(R u15 Z741 15),(R u15 Z741 15)⟩,Z2066,(R u127 Z3049 127),(R (R (R (R Z4859 u36 36) u38 38) u100 100) u102 102)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),(R (R Z5480 u38 38) u102 102),(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,⟨(R Z1176 u88 88),Z6889,(R Z1176 u88 88),(R Z1176 u88 88)⟩,Z2351,(R u127 Z3259 127)⟩,⟨⟨(R Z403 u88 88),(R (R Z5763 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u84 Z1440 84),(R (R Z7409 u24 24) u88 88),(R u84 Z1440 84),(R u84 Z1440 84)⟩,Z2647,Z3531⟩,⟨⟨(R u108 Z606 108),(R Z6087 u110 110),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1809,Z7586,Z1809,Z1809⟩,Z2897,Z3767⟩,⟨⟨(R u15 Z761 15),(R Z6539 u98 98),(R u15 Z761 15),(R u15 Z761 15)⟩,Z2115,Z3099,(R (R Z4981 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z5615 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1287 u81 81),(R Z6978 u110 110),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u63 (R u15 Z2417 15) 63),(R u127 Z3293 127)⟩,⟨⟨(R u65 Z450 65),(R (R Z5791 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u22 Z1502 22),(R (R Z7504 u24 24) u88 88),(R u22 Z1502 22),(R u22 Z1502 22)⟩,(R u113 Z2727 113),Z3613⟩,⟨⟨(R u79 Z659 79),(R (R Z6238 u24 24) u88 88),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z7739 u98 98),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,(R u113 Z2952 113),Z3832⟩,⟨⟨(R u79 Z793 79),(R Z6615 u110 110),(R u79 Z793 79),(R u79 Z793 79)⟩,Z2145,(R u127 Z3151 127),(R (R Z5019 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z5139 u38 38) u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1006 84),Z6737,(R u84 Z1006 84),(R u84 Z1006 84)⟩,(R u108 Z2224 108),Z3201⟩,⟨⟨(R u79 Z331 79),Z5700,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1366,(R (R Z7094 u24 24) u88 88),Z1366,Z1366⟩,(R u49 Z2515 49),Z3359⟩,⟨⟨(R u15 Z517 15),Z5859,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R (R Z7528 u24 24) u88 88) u98 98),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u63 Z2814 63),Z3663⟩,⟨⟨Z718,(R (R Z6366 u24 24) u88 88),Z718,Z718⟩,Z2029,(R u90 Z3001 90),Z4733⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5175,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1075 u81 81),(R Z6814 u110 110),(R Z1075 u81 81),(R Z1075 u81 81)⟩,(R u108 (R Z2292 u100 100) 108),(R u63 Z3242 63)⟩,⟨⟨(R Z378 u24 24),Z5737,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1424 90),(R (R Z7319 u24 24) u88 88),(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u49 Z2607 49),Z3454⟩,⟨⟨Z568,Z6019,Z568,Z568⟩,⟨(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R Z7551 u24 24) u88 88),(R (R (R Z1733 u33 33) u36 36) u38 38),(R (R (R Z1733 u33 33) u36 36) u38 38)⟩,Z2860,Z3742⟩,⟨⟨(R u79 Z745 79),(R Z6411 u98 98),(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R Z2079 u100 100) u102 102),(R u127 Z3057 127),(R (R Z4866 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5589 u38 38) u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1181,(R (R Z6946 u24 24) u88 88),Z1181,Z1181⟩,Z2358,(R u63 Z3265 63)⟩,⟨⟨(R u1 Z414 1),(R (R Z5771 u36 36) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1465,(R Z7451 u98 98),Z1465,Z1465⟩,Z2678,Z3553⟩,⟨⟨Z612,Z6110,Z612,Z612⟩,⟨(R (R Z1813 u97 97) u100 100),Z7640,(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R Z2907 u88 88),Z3793⟩,⟨⟨(R u15 Z765 15),(R Z6558 u98 98),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2122,(R u108 Z3109 108),(R (R Z4992 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u22 Z250 22),Z5647,(R u22 Z250 22),(R u22 Z250 22)⟩,⟨(R u90 Z1320 90),(R Z6998 u98 98),(R u90 Z1320 90),(R u90 Z1320 90)⟩,(R u127 (R u79 Z2443 79) 127),(R u127 Z3297 127)⟩,⟨⟨Z472,(R (R Z5798 u38 38) u102 102),Z472,Z472⟩,⟨Z1510,(R (R Z7509 u24 24) u88 88),Z1510,Z1510⟩,(R u113 Z2738 113),Z3617⟩,⟨⟨Z676,Z6283,Z676,Z676⟩,⟨(R Z1923 u97 97),(R (R Z7764 u98 98) u110 110),(R Z1923 u97 97),(R Z1923 u97 97)⟩,(R u113 Z2958 113),Z3854⟩,⟨⟨Z935,Z6643,Z935,Z935⟩,Z2155,(R u127 Z3162 127),(R (R Z5026 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5092 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z949 84),(R Z6695 u110 110),(R u84 Z949 84),(R u84 Z949 84)⟩,Z2172,Z3175⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z5661,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 (R u82 Z1325 82) 90),(R (R Z7082 u24 24) u88 88),(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,Z2469,Z3318⟩,⟨⟨(R Z485 u26 26),(R (R Z5810 u38 38) u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u90 Z1527 90),(R (R Z7514 u24 24) u88 88),(R u90 Z1527 90),(R u90 Z1527 90)⟩,Z2750,Z3633⟩,⟨⟨Z691,Z6306,Z691,Z691⟩,⟨Z2007,Z7852,Z2007,Z2007⟩,Z2977,Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5149 u36 36) u100 100),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u84 Z1021 84) u88 88),Z6791,(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,(R u108 Z2272 108),Z3221⟩,⟨⟨(R u79 Z343 79),(R (R Z5713 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1389,(R Z7134 u98 98),Z1389,Z1389⟩,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z3399⟩,⟨⟨(R u79 Z543 79),Z5970,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z7535 u24 24) u88 88) u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u127 Z2834 127),Z3690⟩,⟨⟨(R Z723 u110 110),(R (R Z6379 u24 24) u88 88),(R Z723 u110 110),(R Z723 u110 110)⟩,Z2050,(R Z3012 u114 114),Z4757⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z5465 u36 36) u100 100),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R u22 Z1100 22) u24 24),(R (R Z6844 u98 98) u110 110),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,Z2339,(R u127 Z3251 127)⟩,⟨⟨Z390,(R (R (R (R Z5756 u36 36) u38 38) u100 100) u102 102),Z390,Z390⟩,⟨(R u90 (R u84 Z1431 84) 90),(R (R Z7398 u24 24) u88 88),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,(R u113 Z2624 113),Z3465⟩,⟨⟨(R Z588 u44 44),(R (R Z6046 u24 24) u88 88),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1765,(R (R (R Z7561 u24 24) u88 88) u110 110),Z1765,Z1765⟩,(R Z2883 u24 24),Z3756⟩,⟨⟨(R u79 Z750 79),(R Z6495 u98 98),(R u79 Z750 79),(R u79 Z750 79)⟩,(R Z2104 u33 33),Z3071,(R (R Z4911 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5607,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1264 90),(R (R Z6951 u24 24) u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R Z2369 u38 38),(R u63 Z3270 63)⟩,⟨⟨(R u65 Z434 65),(R (R Z5779 u36 36) u100 100),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1492,(R (R (R Z7497 u24 24) u88 88) u110 110),Z1492,Z1492⟩,Z2700,Z3575⟩,⟨⟨(R u79 Z645 79),Z6135,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1892 u33 33) u38 38),Z7685,(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u49 Z2920 49),Z3813⟩,⟨⟨(R u79 Z786 79),(R Z6587 u110 110),(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2134 u97 97),Z3119,(R (R (R (R Z5012 u36 36) u38 38) u100 100) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z5116,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z953 84),Z6713,(R u84 Z953 84),(R u84 Z953 84)⟩,(R Z2211 u44 44),Z3190⟩,⟨⟨Z300,(R (R Z5670 u36 36) u100 100),Z300,Z300⟩,⟨(R u90 (R u82 Z1331 82) 90),(R (R Z7086 u24 24) u88 88),(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,(R Z2479 u44 44),Z3324⟩,⟨⟨Z492,(R (R Z5816 u38 38) u102 102),Z492,Z492⟩,⟨(R u90 Z1538 90),(R (R Z7519 u24 24) u88 88),(R u90 Z1538 90),(R u90 Z1538 90)⟩,Z2781,Z3641⟩,⟨⟨Z697,(R (R Z6350 u24 24) u88 88),Z697,Z697⟩,Z2015,(R Z2990 u26 26),Z3875⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5155 u36 36) u100 100),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1027 22),(R (R (R Z6796 u24 24) u88 88) u98 98),(R u22 Z1027 22),(R u22 Z1027 22)⟩,(R u108 Z2280 108),(R Z3227 u110 110)⟩,⟨⟨Z353,(R (R Z5717 u38 38) u102 102),Z353,Z353⟩,⟨Z1394,Z7305,Z1394,Z1394⟩,(R u49 Z2546 49),Z3418⟩,⟨⟨(R u79 Z551 79),Z5985,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1630 u24 24),(R (R Z7539 u24 24) u88 88),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u127 Z2846 127),Z3699⟩,⟨⟨(R u15 Z732 15),(R (R Z6390 u24 24) u88 88),(R u15 Z732 15),(R u15 Z732 15)⟩,(R (R Z2056 u36 36) u38 38),(R u63 Z3036 63),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5474 u38 38) u102 102),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1154 u24 24),(R Z6880 u110 110),(R Z1154 u24 24),(R Z1154 u24 24)⟩,(R Z2345 u110 110),(R u127 Z3255 127)⟩,⟨⟨(R Z400 u88 88),(R (R (R (R Z5760 u36 36) u38 38) u100 100) u102 102),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1436 90),(R (R Z7404 u24 24) u88 88),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u113 Z2635 113),Z3505⟩,⟨⟨(R u108 Z600 108),Z6071,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R (R Z1789 u33 33) u36 36),(R (R Z7565 u24 24) u88 88),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2888,Z3763⟩,⟨⟨(R u79 Z757 79),Z6525,(R u79 Z757 79),(R u79 Z757 79)⟩,Z2110,(R Z3092 u44 44),Z4953⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5611 u36 36) u100 100),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1271 90),(R (R Z6957 u24 24) u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R Z2374 u38 38),(R u63 Z3274 63)⟩,⟨⟨(R u65 Z446 65),(R (R Z5787 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1497,(R (R Z7501 u24 24) u88 88),Z1497,Z1497⟩,(R u49 Z2713 49),Z3594⟩,⟨⟨(R u79 Z656 79),Z6158,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1911,Z7722,Z1911,Z1911⟩,(R u113 Z2940 113),Z3829⟩,⟨⟨(R u79 Z790 79),Z6598,(R u79 Z790 79),(R u79 Z790 79)⟩,Z2142,(R u63 Z3127 63),(R (R Z5016 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z5128 u36 36) u100 100),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u84 (R u82 Z999 82) 84),Z6729,(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,(R u108 Z2218 108),Z3197⟩,⟨⟨(R u15 Z318 15),(R (R Z5679 u38 38) u102 102),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1341,(R (R (R Z7091 u24 24) u88 88) u110 110),Z1341,Z1341⟩,(R u49 Z2509 49),Z3351⟩,⟨⟨(R u90 Z501 90),Z5824,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R Z1550 u86 86),(R (R (R Z7524 u24 24) u88 88) u98 98),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R (R (R Z2804 u86 86) u102 102) u114 114),Z3647⟩,⟨⟨Z708,(R (R Z6359 u24 24) u88 88),Z708,Z708⟩,Z2025,(R u90 Z2995 90),Z3882⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5160 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1071 u81 81) u86 86),(R (R Z6803 u24 24) u88 88),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,(R u108 (R Z2289 u100 100) 108),(R u63 Z3235 63)⟩,⟨⟨(R Z374 u24 24),(R (R Z5722 u38 38) u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1413,(R (R Z7311 u24 24) u88 88),Z1413,Z1413⟩,(R u49 Z2595 49),Z3437⟩,⟨⟨Z562,Z5999,Z562,Z562⟩,⟨Z1655,(R (R (R Z7548 u24 24) u88 88) u110 110),Z1655,Z1655⟩,(R u127 Z2852 127),Z3713⟩,⟨⟨(R u79 Z742 79),(R (R Z6395 u24 24) u88 88),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2076,(R u127 Z3050 127),(R (R Z4860 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,Z5493,Z194,Z194⟩,⟨(R Z1177 u88 88),(R Z6891 u98 98),(R Z1177 u88 88),(R Z1177 u88 88)⟩,Z2352,(R u127 Z3260 127)⟩,⟨⟨(R Z404 u88 88),(R (R Z5764 u36 36) u100 100),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1447,(R (R Z7410 u24 24) u88 88),Z1447,Z1447⟩,Z2658,Z3536⟩,⟨⟨(R u108 Z609 108),Z6091,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1810,(R Z7628 u110 110),Z1810,Z1810⟩,Z2899,Z3771⟩,⟨⟨(R u15 Z762 15),(R Z6543 u98 98),(R u15 Z762 15),(R u15 Z762 15)⟩,Z2116,(R u108 Z3100 108),(R (R Z4982 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5616 u36 36) u100 100),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1315 90),(R Z6988 u110 110),(R u90 Z1315 90),(R u90 Z1315 90)⟩,(R u63 (R u15 Z2420 15) 63),(R u127 Z3294 127)⟩,⟨⟨(R u65 Z452 65),(R (R Z5794 u38 38) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1504,(R (R Z7505 u24 24) u88 88),Z1504,Z1504⟩,(R u113 Z2731 113),Z3614⟩,⟨⟨(R u79 Z660 79),(R Z6255 u98 98),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1919 u97 97) u102 102),(R Z7746 u98 98),(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,(R u113 Z2953 113),Z3842⟩,⟨⟨(R u79 Z794 79),Z6619,(R u79 Z794 79),(R u79 Z794 79)⟩,Z2146,(R u127 Z3152 127),(R (R Z5020 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5141,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z6744 u110 110),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,Z2230,Z3208⟩,⟨⟨(R u79 Z334 79),Z5702,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1381,Z7107,Z1381,Z1381⟩,(R u49 (R (R Z2524 u17 17) u33 33) 49),Z3380⟩,⟨⟨(R u15 Z518 15),Z5869,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z7529 u24 24) u88 88) u98 98),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u63 Z2815 63),Z3665⟩,⟨⟨(R Z719 u110 110),(R (R Z6367 u24 24) u88 88),(R Z719 u110 110),(R Z719 u110 110)⟩,Z2030,Z3003,Z4740⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5177,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1084 22),(R Z6829 u98 98),(R u22 Z1084 22),(R u22 Z1084 22)⟩,(R u108 (R Z2293 u100 100) 108),(R u63 Z3247 63)⟩,⟨⟨(R Z379 u24 24),Z5752,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨(R u84 Z1425 84),Z7332,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u49 Z2610 49),Z3456⟩,⟨⟨Z573,Z6023,Z573,Z573⟩,⟨(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z7553 u24 24) u88 88) u110 110),(R (R (R Z1734 u33 33) u36 36) u38 38),(R (R (R Z1734 u33 33) u36 36) u38 38)⟩,Z2870,Z3745⟩,⟨⟨(R u79 Z746 79),(R Z6435 u110 110),(R u79 Z746 79),(R u79 Z746 79)⟩,(R Z2081 u100 100),(R u127 Z3061 127),(R (R Z4867 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5597,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1256 u17 17) u26 26),(R (R Z6947 u24 24) u88 88),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,Z2360,(R u63 Z3266 63)⟩,⟨⟨(R u1 Z415 1),(R (R Z5772 u36 36) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1471,(R (R Z7489 u24 24) u88 88),Z1471,Z1471⟩,(R u84 Z2680 84),Z3555⟩,⟨⟨Z618,(R (R Z6114 u24 24) u88 88),Z618,Z618⟩,⟨(R (R Z1814 u97 97) u100 100),Z7658,(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R Z2908 u88 88),Z3794⟩,⟨⟨(R u15 Z766 15),(R Z6559 u98 98),(R u15 Z766 15),(R u15 Z766 15)⟩,Z2125,(R u108 Z3111 108),Z4998⟩⟩,⟨⟨⟨(R u22 Z261 22),Z5652,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u90 Z1321 90),(R Z6999 u98 98),(R u90 Z1321 90),(R u90 Z1321 90)⟩,(R u127 (R u79 Z2446 79) 127),(R u127 Z3298 127)⟩,⟨⟨(R Z480 u26 26),(R (R Z5799 u38 38) u102 102),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u22 Z1514 22),(R (R Z7510 u24 24) u88 88),(R u22 Z1514 22),(R u22 Z1514 22)⟩,(R u113 Z2739 113),Z3618⟩,⟨⟨Z683,Z6287,Z683,Z683⟩,⟨Z1977,(R Z7766 u98 98),Z1977,Z1977⟩,Z2961,Z3860⟩,⟨⟨Z937,Z6647,Z937,Z937⟩,Z2156,(R u127 Z3163 127),(R (R Z5027 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5093 u38 38) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z950 84),Z6702,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u108 Z2178 108),Z3177⟩,⟨⟨(R (R (R Z296 u66 66) u86 86) u102 102),Z5662,(R (R (R Z296 u66 66) u86 86) u102 102),(R (R (R Z296 u66 66) u86 86) u102 102)⟩,⟨(R u90 Z1327 90),(R (R Z7083 u24 24) u88 88),(R u90 Z1327 90),(R u90 Z1327 90)⟩,(R Z2476 u44 44),Z3319⟩,⟨⟨Z486,(R (R Z5811 u38 38) u102 102),Z486,Z486⟩,⟨(R u90 Z1532 90),(R (R Z7515 u24 24) u88 88),(R u90 Z1532 90),(R u90 Z1532 90)⟩,Z2753,Z3635⟩,⟨⟨Z694,Z6323,Z694,Z694⟩,Z2009,Z2979,Z3868⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5150 u36 36) u100 100),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1023,(R (R Z6793 u24 24) u88 88),Z1023,Z1023⟩,(R u108 Z2274 108),(R Z3224 u110 110)⟩,⟨⟨(R u79 Z344 79),(R (R Z5714 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1390,(R Z7167 u110 110),Z1390,Z1390⟩,(R u49 Z2542 49),Z3412⟩,⟨⟨(R u79 Z544 79),(R (R Z5974 u24 24) u88 88),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1606,(R (R Z7536 u24 24) u88 88),Z1606,Z1606⟩,(R u127 Z2837 127),Z3691⟩,⟨⟨(R u15 Z726 15),(R (R (R Z6386 u24 24) u88 88) u110 110),(R u15 Z726 15),(R u15 Z726 15)⟩,(R (R Z2051 u36 36) u38 38),Z3018,(R (R Z4758 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5466 u36 36) u100 100),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1148,(R Z6846 u98 98),Z1148,Z1148⟩,(R Z2342 u110 110),(R u127 Z3252 127)⟩,⟨⟨Z392,(R (R (R (R Z5757 u36 36) u38 38) u100 100) u102 102),Z392,Z392⟩,⟨(R u90 Z1433 90),(R (R Z7399 u24 24) u88 88),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u113 Z2632 113),Z3467⟩,⟨⟨(R Z590 u44 44),(R (R Z6047 u24 24) u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R (R Z1786 u33 33) u36 36),(R (R (R Z7562 u24 24) u88 88) u110 110),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,(R Z2884 u24 24),Z3759⟩,⟨⟨(R u79 Z751 79),Z6499,(R u79 Z751 79),(R u79 Z751 79)⟩,(R Z2105 u33 33),Z3073,Z4914⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R (R (R Z5608 u36 36) u38 38) u100 100) u102 102),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u90 Z1265 90),(R (R Z6952 u24 24) u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R Z2370 u38 38),(R u63 Z3271 63)⟩,⟨⟨(R u65 Z437 65),(R (R Z5784 u36 36) u100 100),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1494,(R (R Z7498 u24 24) u88 88),Z1494,Z1494⟩,(R u49 Z2701 49),Z3589⟩,⟨⟨(R u79 Z646 79),Z6139,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z7691 u98 98),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u49 Z2921 49),Z3820⟩,⟨⟨(R u79 Z787 79),Z6590,(R u79 Z787 79),(R u79 Z787 79)⟩,(R Z2135 u97 97),Z3124,(R (R Z5013 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5120,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z960,(R (R Z6717 u24 24) u88 88),Z960,Z960⟩,(R Z2212 u44 44),Z3194⟩,⟨⟨(R u15 Z308 15),(R (R Z5673 u38 38) u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 (R u82 Z1332 82) 90),(R (R Z7087 u24 24) u88 88),(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,(R u108 Z2497 108),Z3326⟩,⟨⟨(R u90 Z495 90),Z5818,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1539 90),(R (R Z7520 u24 24) u88 88),(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R (R Z2800 u102 102) u114 114),Z3642⟩,⟨⟨Z702,(R (R Z6354 u24 24) u88 88),Z702,Z702⟩,Z2016,(R Z2991 u26 26),Z3879⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5156 u36 36) u100 100),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1063,(R (R Z6797 u24 24) u88 88),Z1063,Z1063⟩,(R u108 Z2281 108),(R Z3228 u110 110)⟩,⟨⟨Z354,(R (R Z5718 u38 38) u102 102),Z354,Z354⟩,⟨Z1400,(R (R Z7308 u24 24) u88 88),Z1400,Z1400⟩,(R u49 Z2547 49),Z3420⟩,⟨⟨(R u79 Z555 79),Z5986,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1631 u24 24),(R (R (R Z7542 u24 24) u88 88) u110 110),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u127 Z2847 127),Z3701⟩,⟨⟨(R u15 Z734 15),(R (R Z6391 u24 24) u88 88),(R u15 Z734 15),(R u15 Z734 15)⟩,Z2064,(R u63 Z3037 63),(R (R Z4849 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R Z5477 u38 38) u102 102),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1167,Z6883,Z1167,Z1167⟩,Z2347,(R u127 Z3256 127)⟩,⟨⟨Z401,(R (R Z5761 u36 36) u100 100),Z401,Z401⟩,⟨(R u84 Z1437 84),(R (R (R Z7407 u24 24) u88 88) u110 110),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R u113 Z2636 113),Z3506⟩,⟨⟨(R u108 Z601 108),Z6075,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1791 u33 33),(R (R Z7566 u24 24) u88 88),(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2891,Z3764⟩,⟨⟨(R u15 Z759 15),Z6527,(R u15 Z759 15),(R u15 Z759 15)⟩,Z2112,(R Z3094 u44 44),Z4955⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z5613 u36 36) u100 100),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1273,(R (R Z6958 u24 24) u88 88),Z1273,Z1273⟩,Z2401,(R u127 Z3291 127)⟩,⟨⟨(R u65 Z447 65),(R (R Z5788 u36 36) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R (R (R Z7502 u24 24) u88 88) u98 98),Z1499,Z1499⟩,(R u49 Z2718 49),Z3595⟩,⟨⟨(R u79 Z657 79),Z6159,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1912,(R Z7728 u110 110),Z1912,Z1912⟩,(R u113 Z2943 113),Z3830⟩,⟨⟨(R u79 Z791 79),Z6603,(R u79 Z791 79),(R u79 Z791 79)⟩,Z2143,(R u63 Z3128 63),(R (R Z5017 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5131,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R Z6734 u24 24) u88 88),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,(R u108 Z2219 108),Z3199⟩,⟨⟨(R u15 Z320 15),Z5692,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1343,(R (R Z7092 u24 24) u88 88),Z1343,Z1343⟩,(R u49 Z2511 49),Z3352⟩,⟨⟨(R u90 Z504 90),Z5828,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z7525 u24 24) u88 88) u98 98),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R (R (R Z2805 u86 86) u102 102) u114 114),Z3651⟩,⟨⟨Z711,(R (R (R Z6362 u24 24) u88 88) u98 98),Z711,Z711⟩,Z2027,Z2997,Z3885⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5161 u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z6804 u24 24) u88 88),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,(R u108 (R Z2290 u100 100) 108),(R u63 Z3238 63)⟩,⟨⟨(R Z376 u24 24),(R (R Z5723 u38 38) u102 102),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u90 (R u84 Z1422 84) 90),(R (R Z7313 u24 24) u88 88),(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,(R u49 Z2597 49),Z3451⟩,⟨⟨Z565,(R Z6015 u110 110),Z565,Z565⟩,⟨(R Z1656 u88 88),(R (R Z7549 u24 24) u88 88),(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2855,Z3719⟩,⟨⟨(R u79 Z743 79),(R (R Z6398 u24 24) u88 88),(R u79 Z743 79),(R u79 Z743 79)⟩,(R (R Z2077 u100 100) u102 102),(R u127 Z3051 127),(R (R Z4861 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5503,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1179 u88 88),(R (R Z6918 u24 24) u88 88),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2354,(R u127 Z3261 127)⟩,⟨⟨(R Z405 u88 88),(R (R Z5767 u36 36) u100 100),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1452,Z7432,Z1452,Z1452⟩,(R (R Z2670 u20 20) u36 36),Z3538⟩,⟨⟨(R u108 Z610 108),Z6095,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1811,(R Z7633 u98 98),Z1811,Z1811⟩,Z2902,Z3773⟩,⟨⟨(R u15 Z763 15),(R Z6547 u98 98),(R u15 Z763 15),(R u15 Z763 15)⟩,Z2119,(R u108 Z3105 108),Z4990⟩⟩,⟨⟨⟨Z244,(R (R Z5623 u38 38) u102 102),Z244,Z244⟩,⟨(R u90 (R u82 Z1316 82) 90),Z6990,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R u63 (R u15 Z2421 15) 63),(R u127 Z3295 127)⟩,⟨⟨Z455,(R (R Z5795 u38 38) u102 102),Z455,Z455⟩,⟨(R u22 Z1508 22),(R (R Z7506 u24 24) u88 88),(R u22 Z1508 22),(R u22 Z1508 22)⟩,(R u113 Z2732 113),Z3615⟩,⟨⟨Z669,Z6267,Z669,Z669⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z7752 u98 98),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,(R u113 Z2955 113),Z3847⟩,⟨⟨Z810,Z6623,Z810,Z810⟩,Z2153,(R u127 Z3153 127),(R (R Z5021 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5145,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z6779 u24 24) u88 88),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,Z2241,Z3212⟩,⟨⟨(R u79 Z335 79),(R (R (R (R Z5708 u36 36) u38 38) u100 100) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1382,(R Z7114 u110 110),Z1382,Z1382⟩,(R u113 Z2530 113),Z3392⟩,⟨⟨(R u15 Z519 15),Z5955,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R (R Z7530 u24 24) u88 88) u98 98),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u63 Z2820 63),Z3666⟩,⟨⟨(R Z720 u110 110),(R (R Z6371 u24 24) u88 88),(R Z720 u110 110),(R Z720 u110 110)⟩,Z2038,(R u90 Z3004 90),(R (R Z4741 u36 36) u100 100)⟩⟩,⟨⟨⟨Z139,Z5452,Z139,Z139⟩,⟨(R u22 Z1085 22),(R Z6835 u110 110),(R u22 Z1085 22),(R u22 Z1085 22)⟩,(R u108 (R Z2294 u100 100) 108),(R u127 Z3248 127)⟩,⟨⟨Z380,(R (R (R (R Z5753 u36 36) u38 38) u100 100) u102 102),Z380,Z380⟩,⟨(R u84 Z1428 84),Z7334,(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R u113 Z2621 113),Z3458⟩,⟨⟨Z576,Z6026,Z576,Z576⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R Z7554 u24 24) u88 88),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,Z2871,Z3746⟩,⟨⟨(R u79 Z747 79),Z6438,(R u79 Z747 79),(R u79 Z747 79)⟩,(R (R Z2082 u100 100) u102 102),(R u127 Z3062 127),(R (R Z4869 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5598 u36 36) u100 100),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z6948 u24 24) u88 88),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,Z2361,(R u63 Z3267 63)⟩,⟨⟨(R u1 Z423 1),(R (R Z5773 u36 36) u100 100),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1478,(R (R Z7490 u24 24) u88 88),Z1478,Z1478⟩,(R u84 Z2682 84),Z3559⟩,⟨⟨(R u15 Z621 15),(R (R Z6115 u24 24) u88 88),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1815 u97 97) u100 100),Z7665,(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R Z2909 u88 88),Z3799⟩,⟨⟨(R u15 Z767 15),(R Z6563 u98 98),(R u15 Z767 15),(R u15 Z767 15)⟩,(R Z2130 u97 97),(R u108 Z3113 108),(R (R Z5002 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z5653 u36 36) u100 100),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z7034,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,(R u127 (R u79 Z2447 79) 127),(R u127 Z3299 127)⟩,⟨⟨(R Z482 u26 26),(R (R Z5801 u38 38) u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u22 Z1515 22),(R (R Z7511 u24 24) u88 88),(R u22 Z1515 22),(R u22 Z1515 22)⟩,(R u113 Z2743 113),Z3619⟩,⟨⟨Z688,(R (R Z6294 u24 24) u88 88),Z688,Z688⟩,⟨Z1978,(R Z7767 u98 98),Z1978,Z1978⟩,Z2965,Z3861⟩,⟨⟨(R (R Z938 u17 17) u20 20),(R Z6659 u110 110),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,(R Z2159 u44 44),(R u127 Z3164 127),(R (R Z5028 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5095,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z951 84),Z6703,(R u84 Z951 84),(R u84 Z951 84)⟩,(R (R Z2187 u98 98) u110 110),Z3182⟩,⟨⟨(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R (R Z5663 u36 36) u38 38) u100 100) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102),(R (R (R Z298 u66 66) u86 86) u102 102)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R Z7084 u24 24) u88 88),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R Z2477 u44 44),Z3320⟩,⟨⟨(R u90 Z488 90),(R (R Z5813 u38 38) u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1533 90),(R (R Z7516 u24 24) u88 88),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u22 Z2768 22),Z3637⟩,⟨⟨Z695,Z6326,Z695,Z695⟩,Z2010,(R Z2988 u26 26),Z3873⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5153 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u22 Z1025 22),(R (R Z6794 u24 24) u88 88),(R u22 Z1025 22),(R u22 Z1025 22)⟩,(R u108 Z2275 108),Z3225⟩,⟨⟨(R u79 Z346 79),(R (R Z5715 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1392,Z7171,Z1392,Z1392⟩,(R u49 Z2543 49),Z3413⟩,⟨⟨(R u79 Z545 79),(R (R Z5975 u24 24) u88 88),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R Z1627 u24 24),(R (R Z7537 u24 24) u88 88),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R u127 Z2840 127),Z3694⟩,⟨⟨(R u15 Z728 15),(R (R (R Z6387 u24 24) u88 88) u110 110),(R u15 Z728 15),(R u15 Z728 15)⟩,(R (R Z2052 u36 36) u38 38),(R u63 Z3024 63),(R (R Z4803 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z5469 u36 36) u100 100),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1150 u24 24),(R Z6847 u98 98),(R Z1150 u24 24),(R Z1150 u24 24)⟩,(R Z2343 u110 110),(R u127 Z3253 127)⟩,⟨⟨Z394,(R (R (R (R Z5758 u36 36) u38 38) u100 100) u102 102),Z394,Z394⟩,⟨(R u90 (R u84 Z1434 84) 90),(R (R Z7400 u24 24) u88 88),(R u90 (R u84 Z1434 84) 90),(R u90 (R u84 Z1434 84) 90)⟩,(R u113 Z2633 113),Z3498⟩,⟨⟨Z593,(R Z6063 u98 98),Z593,Z593⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R (R Z7563 u24 24) u88 88) u110 110),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R Z2885 u24 24),Z3761⟩,⟨⟨(R u79 Z752 79),(R Z6519 u110 110),(R u79 Z752 79),(R u79 Z752 79)⟩,(R Z2107 u33 33),Z3080,Z4917⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5609 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1267 90),(R (R (R Z6955 u24 24) u88 88) u110 110),(R u90 Z1267 90),(R u90 Z1267 90)⟩,Z2371,(R u63 Z3272 63)⟩,⟨⟨(R u65 Z440 65),(R (R Z5785 u36 36) u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1495,(R (R Z7499 u24 24) u88 88),Z1495,Z1495⟩,(R u49 Z2706 49),Z3591⟩,⟨⟨(R u79 Z647 79),Z6147,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1894 u33 33) u38 38),(R Z7695 u98 98),(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u49 Z2930 49),Z3823⟩,⟨⟨(R u79 Z788 79),Z6591,(R u79 Z788 79),(R u79 Z788 79)⟩,Z2136,(R u63 Z3125 63),(R (R Z5014 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5125,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u81 81),Z6720,(R Z969 u81 81),(R Z969 u81 81)⟩,(R Z2214 u44 44),Z3195⟩,⟨⟨(R u15 Z309 15),(R (R Z5677 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z7088 u24 24) u88 88),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,(R u108 Z2498 108),Z3327⟩,⟨⟨(R u90 Z497 90),Z5819,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1542,(R (R Z7521 u24 24) u88 88),Z1542,Z1542⟩,(R (R Z2801 u86 86) u114 114),Z3644⟩,⟨⟨Z703,(R (R Z6355 u24 24) u88 88),Z703,Z703⟩,Z2019,Z2992,Z3880⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5157 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1064,(R (R Z6799 u24 24) u88 88),Z1064,Z1064⟩,(R u108 Z2284 108),(R Z3229 u110 110)⟩,⟨⟨Z357,(R (R Z5720 u38 38) u102 102),Z357,Z357⟩,⟨Z1401,(R (R Z7309 u24 24) u88 88),Z1401,Z1401⟩,(R u49 Z2549 49),Z3432⟩,⟨⟨(R u79 Z556 79),Z5987,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1653 u88 88),(R (R Z7543 u24 24) u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u127 Z2849 127),Z3703⟩,⟨⟨(R u15 Z737 15),(R (R Z6393 u24 24) u88 88),(R u15 Z737 15),(R u15 Z737 15)⟩,Z2065,(R u127 Z3045 127),(R (R Z4850 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5479 u38 38) u102 102),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1171,(R (R Z6887 u24 24) u88 88),Z1171,Z1171⟩,Z2349,(R u127 Z3257 127)⟩,⟨⟨(R Z402 u88 88),(R (R Z5762 u36 36) u100 100),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1439,(R (R Z7408 u24 24) u88 88),Z1439,Z1439⟩,Z2645,Z3527⟩,⟨⟨Z602,Z6079,Z602,Z602⟩,⟨Z1808,(R Z7584 u110 110),Z1808,Z1808⟩,Z2896,Z3765⟩,⟨⟨(R u15 Z760 15),(R Z6535 u98 98),(R u15 Z760 15),(R u15 Z760 15)⟩,Z2113,(R Z3096 u44 44),(R (R Z4956 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5614 u36 36) u100 100),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1280,Z6971,Z1280,Z1280⟩,(R u63 (R u15 Z2411 15) 63),(R u127 Z3292 127)⟩,⟨⟨(R u65 Z449 65),(R (R Z5789 u38 38) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1500,(R (R Z7503 u24 24) u88 88),Z1500,Z1500⟩,(R u49 Z2719 49),Z3596⟩,⟨⟨(R u79 Z658 79),Z6163,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1913,Z7730,Z1913,Z1913⟩,(R u113 Z2946 113),Z3831⟩,⟨⟨(R u79 Z792 79),Z6607,(R u79 Z792 79),(R u79 Z792 79)⟩,Z2144,(R u63 Z3140 63),(R (R Z5018 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5138 u36 36) u100 100),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1004 84),Z6736,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u108 Z2223 108),Z3200⟩,⟨⟨(R u79 Z328 79),Z5694,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1364,(R (R Z7093 u24 24) u88 88),Z1364,Z1364⟩,(R u49 Z2514 49),Z3357⟩,⟨⟨(R Z507 u66 66),Z5853,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R (R Z7527 u24 24) u88 88) u98 98) u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,Z2806,Z3661⟩,⟨⟨Z714,(R (R (R Z6363 u24 24) u88 88) u98 98),Z714,Z714⟩,Z2028,(R u90 Z2998 90),Z3886⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5164 u38 38) u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1074 u81 81) u86 86),(R (R Z6805 u24 24) u88 88),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,(R u108 Z2291 108),(R u63 Z3239 63)⟩,⟨⟨(R Z377 u24 24),(R (R Z5724 u38 38) u102 102),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1423 90),(R (R Z7318 u24 24) u88 88),(R u90 Z1423 90),(R u90 Z1423 90)⟩,(R u49 Z2598 49),Z3452⟩,⟨⟨Z567,Z6018,Z567,Z567⟩,⟨(R Z1657 u88 88),(R (R Z7550 u24 24) u88 88),(R Z1657 u88 88),(R Z1657 u88 88)⟩,Z2859,Z3722⟩,⟨⟨(R u79 Z744 79),(R (R Z6399 u24 24) u88 88),(R u79 Z744 79),(R u79 Z744 79)⟩,(R (R Z2078 u100 100) u102 102),(R u127 Z3056 127),(R (R Z4864 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z199 1),Z5587,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1180 u88 88),(R (R Z6932 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2355,(R u127 Z3263 127)⟩,⟨⟨Z406,(R (R Z5770 u36 36) u100 100),Z406,Z406⟩,⟨Z1464,Z7442,Z1464,Z1464⟩,(R (R Z2671 u20 20) u36 36),Z3540⟩,⟨⟨(R u108 Z611 108),Z6107,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R (R Z1812 u97 97) u100 100),(R Z7639 u110 110),(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,Z2906,Z3774⟩,⟨⟨(R u15 Z764 15),(R (R Z6555 u98 98) u110 110),(R u15 Z764 15),(R u15 Z764 15)⟩,Z2121,Z3108,Z4991⟩⟩,⟨⟨⟨Z247,Z5637,Z247,Z247⟩,⟨(R u90 (R u82 Z1319 82) 90),(R (R Z6997 u98 98) u110 110),(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,(R u127 (R u79 Z2437 79) 127),(R u127 Z3296 127)⟩,⟨⟨Z459,(R (R Z5797 u38 38) u102 102),Z459,Z459⟩,⟨(R u22 Z1509 22),(R (R (R Z7508 u24 24) u88 88) u110 110),(R u22 Z1509 22),(R u22 Z1509 22)⟩,(R u113 Z2733 113),Z3616⟩,⟨⟨Z671,(R Z6279 u110 110),Z671,Z671⟩,⟨(R (R Z1922 u97 97) u102 102),(R (R Z7763 u98 98) u110 110),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,(R u113 Z2956 113),Z3848⟩,⟨⟨Z917,(R Z6639 u110 110),Z917,Z917⟩,Z2154,(R u127 Z3154 127),(R (R Z5024 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5146,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 (R u82 Z1012 82) 84),Z6782,(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,(R u108 Z2269 108),Z3214⟩,⟨⟨(R u79 Z340 79),(R (R Z5709 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1387,Z7127,Z1387,Z1387⟩,(R u113 Z2531 113),Z3395⟩,⟨⟨(R u15 Z531 15),Z5959,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z7532 u24 24) u88 88),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u63 Z2826 63),Z3668⟩,⟨⟨(R Z721 u110 110),(R (R Z6375 u24 24) u88 88),(R Z721 u110 110),(R Z721 u110 110)⟩,Z2039,(R u90 Z3007 90),(R (R Z4742 u38 38) u102 102)⟩⟩,⟨⟨⟨Z141,(R (R Z5454 u36 36) u100 100),Z141,Z141⟩,⟨(R u22 Z1086 22),Z6837,(R u22 Z1086 22),(R u22 Z1086 22)⟩,Z2300,(R u127 Z3249 127)⟩,⟨⟨Z383,(R (R (R (R Z5754 u36 36) u38 38) u100 100) u102 102),Z383,Z383⟩,⟨(R u84 Z1429 84),Z7341,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u113 Z2622 113),Z3460⟩,⟨⟨Z577,Z6031,Z577,Z577⟩,⟨(R (R Z1736 u33 33) u36 36),(R (R Z7555 u24 24) u88 88),(R (R Z1736 u33 33) u36 36),(R (R Z1736 u33 33) u36 36)⟩,(R Z2881 u24 24),Z3747⟩,⟨⟨(R u79 Z748 79),Z6459,(R u79 Z748 79),(R u79 Z748 79)⟩,Z2083,(R u127 Z3063 127),Z4908⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z5599 u38 38) u102 102),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R (R Z6949 u24 24) u88 88) u98 98),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,Z2364,(R u63 Z3268 63)⟩,⟨⟨(R u1 Z424 1),(R (R Z5774 u36 36) u100 100),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1481,(R (R (R Z7491 u24 24) u88 88) u98 98),Z1481,Z1481⟩,(R u84 Z2691 84),Z3560⟩,⟨⟨(R u15 Z622 15),Z6127,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1817 u97 97),Z7671,(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R Z2910 u88 88),Z3800⟩,⟨⟨(R u15 Z768 15),Z6571,(R u15 Z768 15),(R u15 Z768 15)⟩,(R Z2131 u97 97),(R u108 Z3114 108),(R (R Z5003 u38 38) u102 102)⟩⟩,⟨⟨⟨Z275,(R (R Z5654 u38 38) u102 102),Z275,Z275⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R Z7054 u24 24) u88 88),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,Z2454,(R u127 Z3300 127)⟩,⟨⟨(R Z483 u26 26),(R (R Z5807 u38 38) u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1516,(R (R (R Z7512 u24 24) u88 88) u98 98),Z1516,Z1516⟩,(R u113 Z2744 113),Z3620⟩,⟨⟨Z689,(R (R Z6295 u24 24) u88 88),Z689,Z689⟩,⟨Z2004,(R Z7768 u98 98),Z2004,Z2004⟩,Z2966,Z3863⟩,⟨⟨(R (R Z941 u17 17) u20 20),Z6667,(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,(R u108 Z2165 108),(R u127 Z3165 127),Z5051⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23564 ok23564)
