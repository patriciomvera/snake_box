import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib
namespace Q7.Orbit003356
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
def fstPort (b : Bool) : Nat := if b then 0 else 28
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [12,60]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [20,24,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [36,40,45,46]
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

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,28,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  have dl := demand w (common b ++ exclL b) (fstPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have dr := demand w (common b ++ exclR b) (sndPort b) (by cases b <;> decide)
    (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at dl dr bound
  exact ⟨eight,by omega,by omega,by omega⟩
end Q7.Orbit003356
namespace Q7.Orbit003356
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

end Q7.Orbit003356
namespace Cert003356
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
end Cert003356
namespace Cert003356
open Q7.Orbit003356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,28,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,31,35,37,38,41,42,47,55,59,61,62]
  else [3,5,6,9,10,15,17,18,23,27,33,34,39,43,51,53,54,57,58,63]
def which (s t x : Nat) := if x < 32 then s else t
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
end Cert003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 28 44 48 = [0,0,3,3,5,6] := by decide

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
end Q7.Orbit003356
namespace Q7.Orbit003356
open Cert003356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,28,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit003356
open Q7.Orbit003356 Cert003356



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
private def s14972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7305793433487435923464) (lf 57349) (lf 57349)) (lf 11142112669538808283150) (lf 15101305045) (lf 7084252369413516525592)) (node (node (lf 11476770955) (lf 882795695508586532) (lf 11476770955) (lf 11476770955)) (lf 4362543159) (lf 16577798375) (lf 105563585773596)) (node (node (lf 1237015) (lf 8707908145663846449220) (lf 1237015) (lf 1237015)) (lf 11953940565910847266820) (lf 17114783987) (lf 98967723868206)) (node (lf 990895282651873420) (lf 16174948557) (lf 3522871) (lf 1671244))) (node (node (node (lf 4630683653) (lf 936823497874341896) (lf 4630683653) (lf 4630683653)) (lf 1974445) (lf 15101321375) (lf 94568200896536)) (node (node (lf 95118293049477) (lf 8707908128071660404772) (lf 95118293049477) (lf 95118293049477)) (lf 94905178124558540946620442) (lf 1080992019110461640) (lf 139648446742556)) (node (node (lf 118209782161559) (lf 1071984262045827160) (lf 118209782161559) (lf 118209782161559)) (lf 126457260597382) (lf 2089211) (lf 139649654702126)) (node (lf 6509797401) (lf 134704470204565) (lf 3227975) (lf 117661971955796))) (node (node (node (lf 1543577607) (lf 828739305840508940) (lf 1543577607) (lf 1543577607)) (lf 134702859460757) (lf 942181) (lf 7822338305145354944536)) (node (node (lf 1712271) (lf 1071947978161979430) (lf 1712271) (lf 1712271)) (lf 12953559197) (lf 1080995317913796782) (lf 105563719991326)) (node (lf 48932092846103) (lf 57730333810761) (lf 3219847) (lf 105565330604086)) (node (lf 100617059360903) (lf 1108007568553951382) (lf 3408225) (lf 639585919782993928))) (node (node (node (lf 11208417415) (lf 7674593222366639472676) (lf 11208417415) (lf 11208417415)) (lf 101717107957927) (lf 15638241477) (lf 6715326497336932417564)) (node (node (lf 117108257235091) (lf 101163660410936) (lf 117108257235091) (lf 117108257235091)) (lf 12953575583) (lf 16577880243) (lf 98967589650476)) (node (lf 101165338640520) (lf 100344827939109294114947084) (lf 3326231) (lf 131954281152576)) (node (lf 3154485291) (lf 104576584825608356753915930) (lf 3277175) (lf 7305658325498614562824)))) (node (node (node (node (lf 1161938600137375748) (lf 8781532959386884407304) (lf 1161938600137375748) (lf 1161938600137375748)) (lf 11142328850567594819598) (lf 14832803997) (lf 7822122132363240767512)) (node (node (lf 1155085) (lf 936838888352776228) (lf 1155085) (lf 1155085)) (lf 101717107974297) (lf 16040911047) (lf 109961632350236)) (node (node (lf 47832446984199) (lf 1044943972181147718) (lf 47832446984199) (lf 47832446984199)) (lf 1026937276964864197) (lf 16577650871) (lf 105564793733166)) (node (lf 855771350710796430) (lf 1080987069898653896) (lf 3473723) (lf 123158993305676))) (node (node (node (lf 10000343173) (lf 74775381344264) (lf 10000343173) (lf 10000343173)) (lf 12282405043) (lf 1843297) (lf 98966247473176)) (node (node (lf 1215988393071165446) (lf 7674674288259443916838) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 1548443) (lf 16040943787) (lf 95668115193886)) (node (lf 118209782210711) (lf 44535120453701) (lf 115457138711704186097745982) (lf 8265042163909842763828)) (node (lf 3557138469) (lf 1098995421161226388) (lf 3391829) (lf 131955757547606))) (node (node (node (lf 2617368583) (lf 882783598196326414) (lf 2617368583) (lf 2617368583)) (lf 9002857885867424759956) (lf 1925349) (lf 1245208)) (node (node (lf 1712265) (lf 8781713119864653971494) (lf 1712265) (lf 1712265)) (lf 864795044384964764) (lf 70926084202605) (lf 117658348077086)) (node (lf 48932092846101) (lf 128106595147913) (lf 3482023) (lf 131953610063926)) (node (lf 126456052375686) (lf 48934106603593) (lf 3195235) (lf 8781325793804024987656))) (node (node (node (lf 9740205143286557491204) (lf 747687706687225892) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 135802102669463) (lf 16443547845) (lf 8264852999531353325596)) (node (node (lf 99516339658901) (lf 1098979472739041336) (lf 99516339658901) (lf 99516339658901)) (lf 17114325175) (lf 13724904574675183108148) (lf 105564659515436)) (node (lf 221195) (lf 8117504253868195217548) (lf 3260709) (lf 117660629778496)) (node (lf 11745452171) (lf 1827027) (lf 3187075) (lf 8707610875103090622472)))) (node (node (node (node (lf 1138823) (lf 891787498916200456) (lf 1138823) (lf 1138823)) (lf 16040452263) (lf 6510338135) (lf 7084261376612771282968)) (node (node (lf 13758472331) (lf 9002947946860493013028) (lf 13758472331) (lf 13758472331)) (lf 12416639129) (lf 15503777959) (lf 116558702215196)) (node (node (lf 87421443301523) (lf 8781695123058330501190) (lf 87421443301523) (lf 87421443301523)) (lf 1026937276964839556) (lf 16577896633) (lf 112161863598126)) (node (lf 8191210140077751713934) (lf 16309215443) (lf 3408193) (lf 1736788))) (node (node (node (lf 11074117765) (lf 1062924287440945160) (lf 11074117765) (lf 11074117765)) (lf 1482805) (lf 106390194929471084095537232) (lf 8265006119719660945432)) (node (node (lf 10671480971) (lf 828753599491670054) (lf 10671480971) (lf 10671480971)) (lf 1548349) (lf 1080994217999302828) (lf 98966650126366)) (node (lf 7896026202252887867526) (lf 48933703852103) (lf 1148555360443547838) (lf 131953475846196)) (node (lf 125906229502117) (lf 48934106488855) (lf 3539287) (lf 139654083887216))) (node (node (node (lf 4765048839) (lf 7305649325995941199894) (lf 4765048839) (lf 4765048839)) (lf 31339772698647) (lf 133056612319460) (lf 117657945423896)) (node (node (lf 10134659219) (lf 8707746009480191049784) (lf 10134659219) (lf 10134659219)) (lf 8523358271) (lf 13577380161132323209296) (lf 116558836432926)) (node (lf 48932092846089) (lf 1044949476249747592) (lf 3260681) (lf 8265105215404137693238)) (node (lf 7046750245) (lf 53332287332377) (lf 3375473) (lf 7305649318299359805448))) (node (node (node (lf 10268778629) (lf 8560118002699601379364) (lf 10268778629) (lf 10268778629)) (lf 9076653869361651925158) (lf 7047274567) (lf 8264916049926136627228)) (node (node (lf 117110136316053) (lf 8781541999571487998020) (lf 117110136316053) (lf 117110136316053)) (lf 8657575999) (lf 1103514964915290292) (lf 131952938975276)) (node (lf 1269899) (lf 8707854109071898083468) (lf 3309863) (lf 112163608428616)) (node (lf 11068316684945203691532) (lf 2056403) (lf 3383707) (lf 7305739390291907379208)))) (node (node (node (node (lf 1089541) (lf 9002902895471056437256) (lf 1089541) (lf 1089541)) (lf 1433773) (lf 6376054815) (lf 8855148807692109463576)) (node (node (lf 13758472325) (lf 1062939679261392932) (lf 13758472325) (lf 13758472325)) (lf 12953526425) (lf 15638257865) (lf 139648446742556)) (node (node (lf 100615985504407) (lf 8781713142954398154832) (lf 100615985504407) (lf 100615985504407)) (lf 12027736550504451858438) (lf 135256306679992) (lf 139649654702126)) (node (lf 4362330137) (lf 64327403610181) (lf 3195205) (lf 139652339056726))) (node (node (node (lf 13221798021) (lf 738667310608580620) (lf 13221798021) (lf 13221798021)) (lf 134702322573461) (lf 123709958095056) (lf 7822320290746845429784)) (node (node (lf 11745353871) (lf 891803991590617126) (lf 11745353871) (lf 11745353871)) (lf 4094074925) (lf 140203907735787) (lf 105563719991326)) (node (lf 31337759301653) (lf 48933703852101) (lf 70927023743041) (lf 123157382692916)) (node (lf 1026919682631049348) (lf 122609976533143) (lf 3342681) (lf 828753599156125734))) (node (node (node (lf 13355786375) (lf 9076536757075279380502) (lf 13355786375) (lf 13355786375)) (lf 93694038668630720082395158) (lf 7047258181) (lf 139648178307096)) (node (node (lf 46732801187861) (lf 8707800052675719594040) (lf 46732801187861) (lf 46732801187861)) (lf 4228243487) (lf 16175194345) (lf 131951999451166)) (node (lf 101715094446217) (lf 1679437) (lf 3244303) (lf 139650191573046)) (node (lf 3825508361) (lf 12691760790363645214744) (lf 3277173) (lf 8707601867903835865096))) (node (node (node (lf 900803497552822404) (lf 7305793448880598712356) (lf 900803497552822404) (lf 900803497552822404)) (lf 1515577) (lf 7986798663) (lf 95667980976156)) (node (node (lf 6641530511650192507012) (lf 1044942872669519940) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 106115624304824) (lf 13798732086116386390102) (lf 117659287601196)) (node (lf 103914386137229) (lf 62128917192781) (lf 3391797) (lf 123158724870216)) (node (lf 12684992653) (lf 6510321749) (lf 3506559) (lf 8707691939896383438856))))) (node (node (node (node (node (lf 90117) (lf 882780299661443080) (lf 90117) (lf 90117)) (lf 11142328850567594852390) (lf 15101305037) (lf 7379400274593406222360)) (node (node (lf 11476787339) (lf 7674737337554715590692) (lf 11476787339) (lf 11476787339)) (lf 3825655833) (lf 15638257863) (lf 7822284264148849655836)) (node (node (lf 47832447000599) (lf 8781695121958818873412) (lf 47832447000599) (lf 47832447000599)) (lf 11953940565911115702276) (lf 17114783959) (lf 100067235512366)) (node (lf 1302559) (lf 15101206729) (lf 3359035) (lf 139651667968076))) (node (node (node (lf 4630814725) (lf 1044909887320686600) (lf 4630814725) (lf 4630814725)) (lf 1974465) (lf 17114587351) (lf 95667712540696)) (node (node (lf 112710479093893) (lf 8781695104366632828964) (lf 112710479093893) (lf 112710479093893)) (lf 1564861) (lf 7449976939) (lf 94568603549726)) (node (node (lf 100615985488019) (lf 129750962896984) (lf 100615985488019) (lf 100615985488019)) (lf 1035945575462789254) (lf 2089087) (lf 100067638165556)) (node (lf 6510092317) (lf 1098999269653364932) (lf 3260743) (lf 123159530176596))) (node (node (node (lf 2617319431) (lf 936825696897597452) (lf 2617319431) (lf 2617319431)) (lf 134702322458773) (lf 942183) (lf 112160387203096)) (node (node (lf 1155209) (lf 8707908129171172032550) (lf 1155209) (lf 1155209)) (lf 12685058221) (lf 1144046262788374702) (lf 7896107270340352737310)) (node (lf 1677893641) (lf 57730333745161) (lf 3318163) (lf 109963377180726)) (node (lf 100067236438150) (lf 1108003719927611542) (lf 3490145) (lf 6789068426640514777096))) (node (node (node (lf 13355901063) (lf 747687704002871332) (lf 13355901063) (lf 13355901063)) (lf 105015777091751) (lf 15638241445) (lf 7084261378811794538524)) (node (node (lf 99516339626131) (lf 8707908139066776682552) (lf 99516339626131) (lf 99516339626131)) (lf 17114341567) (lf 1675403390463279188) (lf 7527091331768779194412)) (node (lf 101165338624136) (lf 130306960629957) (lf 3391773) (lf 1572928)) (node (lf 11745468587) (lf 1827037) (lf 3309943) (lf 7674593206973476683784)))) (node (node (node (node (lf 1106053) (lf 9002893888271801679880) (lf 1106053) (lf 1106053)) (lf 11745452199) (lf 14832738461) (lf 8264843990133075312664)) (node (node (lf 42334217674757) (lf 8560226089090658467876) (lf 42334217674757) (lf 42334217674757)) (lf 12416639157) (lf 16040911015) (lf 112160655638556)) (node (node (lf 84023517438318590189256710) (lf 1062958370959065158) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 954875284611965060) (lf 140204310192311) (lf 9371810776238875213870)) (node (lf 999886538786652302) (lf 5839167571) (lf 3522875) (lf 131955086458956))) (node (node (node (lf 11074084997) (lf 8707908112678497615880) (lf 11074084997) (lf 11074084997)) (lf 12148170899) (lf 6510288977) (lf 98966247473176)) (node (node (lf 1215997189164187654) (lf 828753596807315494) (lf 1215997189164187654) (lf 1215997189164187654)) (lf 1564851) (lf 62129722466349) (lf 7895990176750040891422)) (node (lf 6715326495144419672198) (lf 48933166964805) (lf 115457101795695841518534718) (lf 109963242962996)) (node (lf 29140078338053) (lf 1098999269653250196) (lf 3424599) (lf 139652339056726))) (node (node (node (lf 4764852231) (lf 7674584206371291693076) (lf 4764852231) (lf 4764852231)) (lf 9002839869819446395028) (lf 1925351) (lf 139648178307096)) (node (node (lf 114358739894408) (lf 7305793459875714990136) (lf 114358739894408) (lf 114358739894408)) (lf 1564735) (lf 70926084202601) (lf 131951999451166)) (node (lf 3825410057) (lf 128106595131529) (lf 3547567) (lf 1490998)) (node (lf 1035927981531652230) (lf 53332287348809) (lf 3309929) (lf 6125057697579801018376))) (node (node (node (lf 10268778631) (lf 7231952429390097743908) (lf 10268778631) (lf 10268778631)) (lf 135801968418967) (lf 16443547813) (lf 8855148809891132719132)) (node (node (lf 117108525703317) (lf 891820484265033796) (lf 117108525703317) (lf 117108525703317)) (lf 12819226783) (lf 1675403389523623988) (lf 109962706092076)) (node (lf 1286299) (lf 8707800064226900869260) (lf 3309861) (lf 123158187999296)) (node (lf 1053937981860438154) (lf 1827019) (lf 3219847) (lf 8781397851398063046664)))) (node (node (node (node (lf 1204359) (lf 8560181037701221892104) (lf 1204359) (lf 1204359)) (lf 131403384971407) (lf 8523620447) (lf 86871619387416)) (node (node (lf 95118293049483) (lf 9076734923155465437220) (lf 95118293049483) (lf 95118293049483)) (lf 106115288703129) (lf 1908841) (lf 117658213859356)) (node (node (lf 100615582834835) (lf 1062963868517204048) (lf 100615582834835) (lf 100615582834835)) (lf 1630279) (lf 16577798329) (lf 116559910174766)) (node (lf 2080612377) (lf 14430134419) (lf 3522881) (lf 139652204838996))) (node (node (node (lf 13221601413) (lf 1098953084459974664) (lf 13221601413) (lf 13221601413)) (lf 64325255864357) (lf 123709958095056) (lf 8855301930079440338968)) (node (node (lf 11745222795) (lf 882796792335859750) (lf 11745222795) (lf 11745222795)) (lf 4362575925) (lf 1957999) (lf 100066161770526)) (node (lf 7896026205551489900678) (lf 57730333745223) (lf 1148555359906676926) (lf 1474612)) (node (lf 98967590576260) (lf 65426915254295) (lf 3178841) (lf 936838892849070116))) (node (node (node (lf 9597689991) (lf 7674584207470803320854) (lf 9597689991) (lf 9597689991)) (lf 65424767508519) (lf 1876069) (lf 8855446045267516456984)) (node (node (lf 12013723795) (lf 882806690624864312) (lf 12013723795) (lf 12013723795)) (lf 4228309039) (lf 132507192107241) (lf 8855401012569777553438)) (node (lf 84122774184073) (lf 1044949476249731208) (lf 3326217) (lf 117659958689846)) (node (lf 3825524745) (lf 48933972287513) (lf 3457393) (lf 7674584199774221926408))) (node (node (node (lf 13490004101) (lf 8707691955289546227748) (lf 13490004101) (lf 13490004101)) (lf 9076653869361651925142) (lf 7047274535) (lf 8855211860285916020764)) (node (node (lf 99516339626117) (lf 891820486949388356) (lf 99516339626117) (lf 99516339626117)) (lf 8657575993) (lf 2023543) (lf 1409068)) (node (lf 1286173) (lf 1712209) (lf 3375405) (lf 1638472)) (node (lf 11068532865973856059428) (lf 1728667) (lf 3408255) (lf 7674674271766769500168)))) (node (node (node (node (lf 1409359877) (lf 891787501600555016) (lf 1409359877) (lf 1409359877)) (lf 1581231) (lf 8523603999) (lf 86871619387416)) (node (node (lf 11611119757) (lf 1071946878650351652) (lf 11611119757) (lf 11611119757)) (lf 864792845495992472) (lf 16175145189) (lf 116558702215196)) (node (node (lf 118208171548823) (lf 1062963869859545168) (lf 118208171548823) (lf 118208171548823)) (lf 1468229559387742214) (lf 16510681272) (lf 116559910174766)) (node (lf 6509813785) (lf 48933972254741) (lf 3293509) (lf 1835104))) (node (node (node (lf 7231862348606289805445) (lf 7231952416195958210572) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 103916265447589) (lf 15101313232) (lf 7896107267041817853976)) (node (node (lf 783713206178758790) (lf 936839987864404006) (lf 783713206178758790) (lf 783713206178758790)) (lf 4094074909) (lf 140203907735783) (lf 7822284265248361283614)) (node (lf 48929945346069) (lf 57730333745221) (lf 70927023611969) (lf 131953475846196)) (node (lf 3691372583) (lf 135804116066455) (lf 3359067) (lf 630578720528236552))) (node (node (node (lf 10134610055) (lf 8781532967083465801750) (lf 10134610055) (lf 10134610055)) (lf 93696104730989123407855654) (lf 7852630117) (lf 6346391615862070296604)) (node (node (lf 46732801122309) (lf 9002947957855609290808) (lf 46732801122309) (lf 46732801122309)) (lf 8523341871) (lf 16175177961) (lf 139648580960286)) (node (lf 828746454143238280) (lf 59928551710733) (lf 3260687) (lf 112163071557696)) (node (lf 7046897701) (lf 12691792317210438467608) (lf 3309941) (lf 738665114269679624))) (node (node (node (lf 1138699) (lf 7674728330355460833316) (lf 1138699) (lf 1138699)) (lf 35737953558581) (lf 7986798631) (lf 98966515908636)) (node (node (lf 7822122132367603810436) (lf 1062957271447437380) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 46734412161093) (lf 13798732086116386258998) (lf 123156845821996)) (node (lf 846763051944411276) (lf 62128917192777) (lf 3408183) (lf 131954818023496)) (node (lf 8707709974640019669132) (lf 6510321741) (lf 3539327) (lf 8781478916191355863048))))) (node (node (node (node (node (lf 155653) (lf 8560172030501967134728) (lf 155653) (lf 155653)) (lf 11142328842320922066958) (lf 15101304989) (lf 7526974227183351070744)) (node (node (lf 13624270987) (lf 891802892078989348) (lf 13624270987) (lf 13624270987)) (lf 4362543157) (lf 15638257831) (lf 8265006121918684200988)) (node (node (lf 47832446984211) (lf 1062957272789778500) (lf 47832446984211) (lf 47832446984211)) (lf 112713432342661) (lf 17114783927) (lf 100067235512366)) (node (lf 2080563215) (lf 16174948553) (lf 3391803) (lf 116561923440716))) (node (node (node (lf 78582687194285503361908741) (lf 1062924286098604040) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 131954281660588) (lf 14967038111) (lf 9371729699350954491928)) (node (node (lf 1171471) (lf 1044925282094219300) (lf 1171471) (lf 1171471)) (lf 1548467) (lf 16040960235) (lf 8264916051025648255006)) (node (node (lf 118208171532435) (lf 1099008060041363564) (lf 118208171532435) (lf 118208171532435)) (lf 126458200121478) (lf 70927023792239) (lf 105565196386356)) (node (lf 6510092313) (lf 990909030104334484) (lf 3293511) (lf 131955623329876))) (node (node (node (lf 4764803079) (lf 8781713105571002810380) (lf 4764803079) (lf 4764803079)) (lf 6936804533563976614036) (lf 1594336947366314084) (lf 117657945423896)) (node (node (lf 14026907785) (lf 8781695105466144456742) (lf 14026907785) (lf 14026907785)) (lf 12685058205) (lf 1144046262788341934) (lf 112160789856286)) (node (lf 3825410069) (lf 128106595147973) (lf 3449251) (lf 112162400469046)) (node (lf 126456052433063) (lf 1108007568553853078) (lf 3514795) (lf 666607517547266056))) (node (node (node (lf 13356032135) (lf 8560036937906308562980) (lf 13356032135) (lf 13356032135)) (lf 101717107859607) (lf 15906676933) (lf 86871887822876)) (node (node (lf 117108525670547) (lf 1044936277210497080) (lf 117108525670547) (lf 117108525670547)) (lf 12819292335) (lf 1675403390463279156) (lf 100067101294636)) (node (lf 237595) (lf 130305886822541) (lf 3440927) (lf 139650862661696)) (node (lf 11611234443) (lf 1810643) (lf 3342711) (lf 747672310840082440)))) (node (node (node (node (lf 1138821) (lf 882780302345797640) (lf 1138821) (lf 1138821)) (lf 12819226791) (lf 1008927826794610844) (lf 85772107743256)) (node (node (lf 42334217805837) (lf 8707800041680603316260) (lf 42334217805837) (lf 42334217805837)) (lf 106115288719513) (lf 16577781959) (lf 8855355975473992138780)) (node (node (lf 84023517546404981246148614) (lf 108860241805382) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 1026932878649892996) (lf 9372058511608756486326) (lf 109962840309806)) (node (lf 999903581552459926) (lf 14430150867) (lf 3350935) (lf 139651667968076))) (node (node (node (lf 13221568645) (lf 8781695088973470040072) (lf 13221568645) (lf 13221568645)) (lf 12282388627) (lf 8657838169) (lf 100065759117336)) (node (node (lf 1215997190170861574) (lf 8560118003799113007142) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 1564843) (lf 1080994218402152620) (lf 95668115193886)) (node (lf 7895918115861830975622) (lf 57729259987013) (lf 1148555360443678942) (lf 112162266251316)) (node (lf 10773348927599370608644) (lf 1761367) (lf 3473751) (lf 131956428636256))) (node (node (node (lf 2617434119) (lf 828743701202665492) (lf 2617434119) (lf 2617434119)) (lf 9002857885867424645268) (lf 1990887) (lf 8265096191712208519192)) (node (node (lf 1204243) (lf 7674728341350577111096) (lf 1204243) (lf 1204243)) (lf 4362592311) (lf 70926084186193) (lf 1294366)) (node (lf 5972893705) (lf 1044949476249747652) (lf 3178761) (lf 139650191573046)) (node (lf 3825524773) (lf 53332287348761) (lf 3285391) (lf 6789140484234552836104))) (node (node (node (lf 13490004103) (lf 7674674287159932289060) (lf 13490004103) (lf 13490004103)) (lf 135801968320663) (lf 15369543845) (lf 86871887822876)) (node (node (lf 99516071190661) (lf 8560181070686570725444) (lf 99516071190661) (lf 99516071190661)) (lf 17114325167) (lf 16443547829) (lf 116559775957036)) (node (lf 1302683) (lf 8707854109071898132620) (lf 3227943) (lf 131954281152576)) (node (lf 1417261) (lf 2056415) (lf 3416479) (lf 747672313524437000)))) (node (node (node (node (lf 1204363) (lf 8707754990291166740488) (lf 1204363) (lf 1204363)) (lf 131403384938639) (lf 6510338079) (lf 7895918115857467949080)) (node (node (lf 10537246853) (lf 936838891037130788) (lf 10537246853) (lf 10537246853)) (lf 12953526453) (lf 7584161865) (lf 131951865233436)) (node (node (lf 118207768879251) (lf 1071971067906162768) (lf 118207768879251) (lf 118207768879251)) (lf 1468229559387750471) (lf 16443580601) (lf 117659421818926)) (node (lf 4362330141) (lf 1089988771796639890) (lf 3547567) (lf 131955757547606))) (node (node (node (lf 11074183301) (lf 9076473701182937939980) (lf 11074183301) (lf 11074183301)) (lf 64325255864341) (lf 123709958095056) (lf 105563317338136)) (node (node (lf 10671480967) (lf 8707745999584586399782) (lf 10671480967) (lf 10671480967)) (lf 4362575917) (lf 69826572574767) (lf 9371765731446508404766)) (node (lf 7896026205551422750854) (lf 48933166964745) (lf 9408965512754617893054) (lf 139650057355316)) (node (lf 125356406571173) (lf 65426780905495) (lf 3211609) (lf 1130517866685792292))) (node (node (node (lf 10134560903) (lf 738672808166719510) (lf 10134560903) (lf 10134560903)) (lf 65424767508503) (lf 7315726437) (lf 123155503644696)) (node (node (lf 7748434236364146507923) (lf 891813887195267128) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 4228309023) (lf 16175194349) (lf 117658348077086)) (node (lf 101715094462613) (lf 13758980235) (lf 3162383) (lf 123157516910646)) (node (lf 7046897703) (lf 53332287234073) (lf 3482023) (lf 738665111585325064))) (node (node (node (lf 110511187370117) (lf 9002839860469435924516) (lf 110511187370117) (lf 110511187370117)) (lf 9076626847213796245654) (lf 7986864231) (lf 94568469331996)) (node (node (lf 117108525670533) (lf 8781587035567761784900) (lf 117108525670533) (lf 117108525670533)) (lf 11806492703664705601592) (lf 69826975260727) (lf 139649520484396)) (node (lf 1946329101) (lf 53331750395977) (lf 3391789) (lf 116561655005256)) (node (lf 11611234445) (lf 9224371956932425629850) (lf 3441023) (lf 828737104132898824)))) (node (node (node (node (lf 4630585349) (lf 936823495189987336) (lf 4630585349) (lf 4630585349)) (lf 1974447) (lf 15101321431) (lf 94568200896536)) (node (node (lf 13758603405) (lf 1107975676206186532) (lf 13758603405) (lf 13758603405)) (lf 516139) (lf 15638241481) (lf 117658213859356)) (node (node (lf 100615582834823) (lf 1098992666878574672) (lf 100615582834823) (lf 100615582834823)) (lf 126458200129735) (lf 16376463544) (lf 117659421818926)) (node (lf 6510092319) (lf 64327403610133) (lf 3162439) (lf 1966192))) (node (node (node (lf 1105927) (lf 7674674273965792755724) (lf 1105927) (lf 1105927)) (lf 134702591025317) (lf 15101296848) (lf 109961363914776)) (node (node (lf 1171597) (lf 1044926379995103270) (lf 1171597) (lf 1171597)) (lf 4094009373) (lf 140203907735727) (lf 8265006123018195828766)) (node (lf 5972893719) (lf 48933166948361) (lf 70926084087873) (lf 139650057355316)) (node (lf 3691307015) (lf 1108007568553951430) (lf 3318163) (lf 630578723212591112))) (node (node (node (lf 11208351879) (lf 1062931984022339606) (lf 11208351879) (lf 11208351879)) (lf 93696104730989123407855638) (lf 7852564549) (lf 6420178592157042720796)) (node (node (lf 86321931657363) (lf 936849886153408568) (lf 86321931657363) (lf 86321931657363)) (lf 8523341855) (lf 7986913395) (lf 95669054717996)) (node (lf 84122707067016) (lf 59928820162573) (lf 3162391) (lf 117660629778496)) (node (lf 7046733833) (lf 12691792317210304249880) (lf 3211639) (lf 6789149491433807593480))) (node (node (node (lf 1006739467) (lf 882795692824231972) (lf 1006739467) (lf 1006739467)) (lf 3825655861) (lf 6912794663) (lf 98966515908636)) (node (node (lf 7822230218758660702340) (lf 1071964470836396100) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 46734412128261) (lf 13798700558169410289718) (lf 131952938975276)) (node (lf 990878240020267148) (lf 14027432137) (lf 3424567) (lf 139651399532616)) (node (lf 1433647) (lf 6510321693) (lf 5829873772398985314328) (lf 9002839845076273135624))))) (node (node (node (node (node (lf 155659) (lf 8707745983091911983112) (lf 155659) (lf 155659)) (lf 11142328850567594852366) (lf 14832804045) (lf 85772107743256)) (node (node (lf 7453250302387237781643) (lf 9076689887159191650340) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 3825639449) (lf 16577847527) (lf 105563585773596)) (node (node (lf 47832447049751) (lf 936857582734803014) (lf 47832447049751) (lf 47832447049751)) (lf 117111747289221) (lf 16577781975) (lf 105564793733166)) (node (lf 86441664369572064459407374) (lf 16175079633) (lf 3440955) (lf 117661435084876))) (node (node (node (lf 9463472261) (lf 1071931485487562760) (lf 9463472261) (lf 9463472261)) (lf 3691421747) (lf 17114587295) (lf 7379508360984463310872)) (node (node (lf 9961448981879698046982) (lf 1098968477622763556) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 1548459) (lf 16040943819) (lf 94568603549726)) (node (lf 100615985488007) (lf 1646665) (lf 115457138711704186634616894) (lf 105565196386356)) (node (lf 1297071879068287000) (lf 1098999269653364884) (lf 3490125) (lf 139652204838996))) (node (node (node (lf 1543626759) (lf 7674584203072756809742) (lf 1543626759) (lf 1543626759)) (lf 9002857885867424759972) (lf 1892581) (lf 131951596797976)) (node (node (lf 1712269) (lf 1044926381605847078) (lf 1712269) (lf 1712269)) (lf 12684992669) (lf 1974385) (lf 112160789856286)) (node (lf 5972893717) (lf 110514274869385) (lf 3457285) (lf 116560447045686)) (node (lf 126455515504774) (lf 53332287348821) (lf 3539297) (lf 6789077433839769534472))) (node (node (node (lf 4899151881) (lf 8707610890496253411364) (lf 4899151881) (lf 4899151881)) (lf 135802102669479) (lf 15906676901) (lf 7822131141761518780444)) (node (node (lf 86321931657349) (lf 1062950675720011832) (lf 86321931657349) (lf 86321931657349)) (lf 12819292319) (lf 1675403390463148084) (lf 100067101294636)) (node (lf 253979) (lf 8707854109071898132676) (lf 3211553) (lf 116561118134336)) (node (lf 15772000427) (lf 1810635) (lf 3449251) (lf 8560036922513145774088)))) (node (node (node (node (lf 1204357) (lf 7674737322161552801800) (lf 1204357) (lf 1204357)) (lf 11745419407) (lf 1826911) (lf 6346391613663047041048)) (node (node (lf 10537246859) (lf 8781587017975575740452) (lf 10537246859) (lf 10537246859)) (lf 12953526455) (lf 16577781927) (lf 112160655638556)) (node (node (lf 84023517546408279848181766) (lf 8707908146763358076998) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (lf 1026937276696404100) (lf 16577896681) (lf 112161863598126)) (node (lf 999903581552459918) (lf 14295916691) (lf 3375425) (lf 131955623329876))) (node (node (node (lf 10000375941) (lf 1044909888931430408) (lf 10000375941) (lf 10000375941)) (lf 1089971177462849682) (lf 8657838161) (lf 105563317338136)) (node (node (lf 9961448981879698046982) (lf 8707691956389057855526) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 9224227824150015983770) (lf 1080994218401956012) (lf 98966650126366)) (node (lf 7896026205551489900690) (lf 40136939708425) (lf 1148555360443678910) (lf 117659824472116)) (node (lf 99517413499013) (lf 65426915254343) (lf 3490135) (lf 139653010145376))) (node (node (node (lf 4764917767) (lf 8781532965983954173972) (lf 4764917767) (lf 4764917767)) (lf 1499191) (lf 1990891) (lf 116558433779736)) (node (node (lf 1543675923) (lf 882806687940509752) (lf 1543675923) (lf 1543675923)) (lf 4362592303) (lf 13577380161132323242064) (lf 139648580960286)) (node (lf 5973155865) (lf 936859236700815496) (lf 3211529) (lf 116560447045686)) (node (lf 2617548809) (lf 53332287332425) (lf 3342703) (lf 7231862342004387381256))) (node (node (node (lf 110511187370119) (lf 828752497295687716) (lf 110511187370119) (lf 110511187370119)) (lf 7010591510958326464662) (lf 1892455) (lf 94568469331996)) (node (node (lf 117108257235077) (lf 8707755023276515573828) (lf 117108257235077) (lf 117108257235077)) (lf 17114325151) (lf 16443416757) (lf 117659287601196)) (node (lf 1269907) (lf 8707854107422429315212) (lf 3260711) (lf 139650862661696)) (node (lf 59926403915789) (lf 1728715) (lf 3359103) (lf 7231952413996934955016)))) (node (node (node (node (lf 80273610948740) (lf 8781541966586139164680) (lf 80273610948740) (lf 80273610948740)) (lf 8781505959233624260750) (lf 8523604055) (lf 8264852997332330070040)) (node (node (lf 11610988677) (lf 1044925280483475492) (lf 11610988677) (lf 11610988677)) (lf 12416622745) (lf 13282160193960349040712) (lf 1277980)) (node (node (lf 87421443301511) (lf 114357799944272) (lf 87421443301511) (lf 87421443301511)) (lf 1468229558448218118) (lf 16510779576) (lf 1425454)) (node (lf 6509813789) (lf 1744981) (lf 3178821) (lf 1753174))) (node (node (node (lf 13221666949) (lf 7674584201973245181964) (lf 13221666949) (lf 13221666949)) (lf 93089501971846011145191444) (lf 15101313244) (lf 109961363914776)) (node (node (lf 11745222791) (lf 8781532975879558823974) (lf 11745222791) (lf 11745222791)) (lf 4362575901) (lf 110621361578709332567834670) (lf 7527136360068471586846)) (node (lf 1253401) (lf 57729259986953) (lf 70927023743073) (lf 116560312827956)) (node (lf 125355869642884) (lf 103367511432038939215151126) (lf 3293529) (lf 1062939680268189732))) (node (node (node (lf 11208302727) (lf 8707601875600417259542) (lf 11208302727) (lf 11208302727)) (lf 65424633159703) (lf 7852597349) (lf 131951596797976)) (node (node (lf 1220629) (lf 936849883469054008) (lf 1220629) (lf 1220629)) (lf 8523341879) (lf 132507192074449) (lf 9371909846634584522782)) (node (lf 101715094462601) (lf 128656552321162) (lf 3211535) (lf 131953610063926)) (node (lf 7046750217) (lf 12691792317210438565960) (lf 3195253) (lf 8560027915313891016712))) (node (node (node (lf 13490135177) (lf 828752499980042276) (lf 13490135177) (lf 13490135177)) (lf 9076653869361651826838) (lf 7449927751) (lf 95667980976156)) (node (node (lf 117110136348821) (lf 936856483223175236) (lf 117110136348821) (lf 117110136348821)) (lf 12953575609) (lf 69826975031351) (lf 116559775957036)) (node (lf 85837127663780156267462668) (lf 62127843418185) (lf 3457327) (lf 117661166649416)) (node (lf 12684992677) (lf 1810525) (lf 3473791) (lf 8560117987306438590472)))) (node (node (node (node (lf 4630618117) (lf 8781587002582412951560) (lf 4630618117) (lf 4630618117)) (lf 1581229) (lf 17114603743) (lf 8264916047727113371672)) (node (node (lf 13758734477) (lf 90168544133156) (lf 13758734477) (lf 13758734477)) (lf 417835) (lf 16175145161) (lf 131951865233436)) (node (node (lf 118207768879239) (lf 1062977062656868440) (lf 118207768879239) (lf 118207768879239)) (lf 117661167575174) (lf 1040507) (lf 131953073193006)) (node (lf 4362313753) (lf 102762089264516544363790356) (lf 3211591) (lf 2080894))) (node (node (node (lf 1006706695) (lf 828739303156154380) (lf 1006706695) (lf 1006706695)) (lf 134702591025301) (lf 843877) (lf 112160387203096)) (node (node (lf 1171593) (lf 1062940778773020710) (lf 1171593) (lf 1171593)) (lf 12953559221) (lf 1144046262788374758) (lf 8855301933377975222302)) (node (lf 48929945346057) (lf 57729259970569) (lf 3195139) (lf 105565330604086)) (node (lf 10847144912193109417990) (lf 999917328870719638) (lf 3375457) (lf 7305550239107557474312))) (node (node (node (lf 13355835527) (lf 6789149506826970382372) (lf 13355835527) (lf 13355835527)) (lf 93696104730988573316399126) (lf 15906709733) (lf 6641539521041959993372)) (node (node (lf 99516071190675) (lf 1062950674377670712) (lf 99516071190675) (lf 99516071190675)) (lf 12953575607) (lf 16577896691) (lf 98967589650476)) (node (lf 828746454143238280) (lf 59928551661581) (lf 3277079) (lf 123158187999296)) (node (lf 7046897673) (lf 778315) (lf 3252619) (lf 7231871349203642138632))) (node (node (node (lf 9597722763) (lf 8707745998485074772004) (lf 9597722763) (lf 9597722763)) (lf 31339772813337) (lf 16040927463) (lf 100066027552796)) (node (node (lf 7822230220957683957892) (lf 107760730177604) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11953940561512800755716) (lf 13798732086115580952630) (lf 139649520484396)) (node (lf 990895282651873428) (lf 15101206733) (lf 3473719) (lf 131955086458956)) (node (lf 61026049777679) (lf 6241820749) (lf 6346382606463792283672) (lf 828737106817253384))))))
set_option maxRecDepth 524288 in
private def p14972 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x211c03e81ff062e02ac4c285a089f710240be44e58892130225fc3ef07d60ef225bc0210736033c180810d0b2e17a42ae4445912a1114449447783a62182130c5a504c213f2222c99f075e16742f485b309fd10fe1078956868b26542d2403f911e11dc18b401d9116007421f844108a6111444984b7111a00fc436851509f6222444a889110c21174021887b068a120c23f8883111e267c1d7852509c90d1626d804309420d1425f8882896f111422d88910a2a222443681d310c2121425b89af1105111628784451122116c446454f829a13fe21683da89cb169413084f8819b04840b04081808a267a00ec88b0102117c222803f10da1454444889109f6218402184db003a21ec066888309060d1425040cd81021114449803f10da13ec430847b0086145444884dd112a22244cf83af09ca169423f85bd111e178c29284f8803b007406683c4897f267c1d785a50b7a178c25f84f889f714544488889112612140e4895d049e214c2a7888309fe04fc02084fa8a9f04fc23c89ac807f1114449845f03a6218424281c9038e267426d824f041e223c2508847007e22240a889af11060d1443d801d00d2154c2c685e5112a14942218543875a0c92222c45f0902144c444886d03a605444d788611106072413684db134a214c250859900820d142f5887b0a9e007403442ff8bd6172422242618b7a178a040c96d09060bfc449808110c2074c43685151112224426e84ff003a0e641e284e30a86166a040c96d05fe224c241888d0392071c12782e5111212dc436895d04c2214c1d9808109fd12de24181c703fa224c0a8899d041e223c423803f096e176c43d44b788ea128c00e80690aa616342e788950992149425b42ff8906144c43681d310c205e60e48509064903362cc85eb0a9e05340344081827e01043da87b3003a01a42a7854d0bd617a42cc855d078a0bfc180810d11220d7c1cb839b019a20dc425802f047e005c07f808102f20aba27dc01d078a13ec034496d911a220c272846f090a11fc2408861111e224c0e984a310da1454444889511220ebc29284dd12f913960228889135e21b428985151356224c448886108f2267c1d784dd0b3e16942f585bd0bae178c27184e509fa0e5c1cc839d0462095c43d884b10a600dc4b649af808a074c0a88861038e26740fe820f111e211c23b83170b3a16842f485df0a9a15640348003015526b602283b1063216742d185e90b9a15342af89a893570114242895d0392214c1278267112626241da859d0b4617a42e6854d0abe222409f89a980d2001408649a784ce0722252c4a5098125560aa895489a7093c0e444bf8a46149444784d3097d25b60aa843c89ff21ec1a2832089f725b42cc444389fe110c27d49a589061424287832311220d1443d801d0789268e0c28846934312144ae495992b221824cfc479075e0c624cec21112ad266e10881c693330bbc0fcc427031907d60fc81f5055d265e11f80fc932b16f42b8499387d60d9a4c8c26911250f1622e839906010f0e1e183e90789263e032894a931b0e6c18049839312260c086410b8632042c4c1c9830b45262e09f83b10c75262623c83b5063109de2468059064509d613a82ab04ed261e0238185021515b6053856d130b177c2ac49838b9a157a126c05f0641092e12682a504952606200841d0869251e032894692ff046c21283c092fb111427c85c90bd61772393c72702670acc15a86e0825f04cc009812e92b714144ad497b806206ca258c401086912be2588449095d25e60be80d1126925de0f0820692eb11b40dc42a985520a8c210818e92e70b94137412d81a204b2498c2070a3e24c221ec0d101f9072e24781ca887710f41f1843a8b1717ec15085950b1525c612e85e78bea15f62f3857c830305ac0c0496f884210d22ecc1e5002d15a62b485cd0bb125b62f5854e8ad715ac0d642cf859e0bd24b5c0d101f525a621382ef0a65130e17384c28a171484211850b0a61140617185210a0214c20c6c16d0319259e20f876a8f5f0fe41e784308ed7148417185328a831dac3d685390f5d14fe01b830a801300242a0853e92cb018c4b2494f925216fa000c001129d25961dd848d0649258e230830892c3083c4afc491038d257613281c892b70ba42974959890a07224abc485038d255606881308a6b148429a45db868a25421b1c46506c60c422a1c5430bb5254e236803906192546241832082e305c4043494f87b224fc18044bf894a12fa4a6c5210396122c247853492971244190412b891e072207ac0d10255039607a80e5002d03be07080ef002d05fe204817e928705ac4a149498922072a4a0c16b1281251e24881c8928b158c2e045af83e617042bac5ed0ae916ae2e285ae8a8b15142d549438816250616081808ad7166c2de856a927f16642f585b48a5f148429744ad894a12b22e9c5d3099d113e226844f097d17be2238449097d174e2f785f10ba115262a485d292670b3449945638bda158a2bcc5ed0af124f61c583b69277122449cc063064124de16280e9124d24d60c0817d058a03f2499c22704b913160788162898705b408c818c8897130c22584c48b2717ec17a854b8a96164a498c529125f17dc2bbc5d50aed24b60688016925705b40c749298be217ba2c7c5ef0be2163a0bfc16b01d605fa493c16b02fd) (q (ReplayFast.packedGroup 6 0x224c00c81c90916223c44a84cb0a4a125c22084f8803b0074034c861008b006401fc1d510d90076441801910da2224199884b08e2000c02b804510a6033c1d8801d0632224c2d1848f007d01160018057110600644448333000a1112020c1d510c100fe2e6855f09a60432002c26d0255000e00c87d303be21b400180450082220a001c0190fa6075c43081df10da1ecc001805300ca12444a38853038e098c1078847111204fc0028189030a184a002c7d30032077c43681d710c2000c148894680071f4c444814d007e212c00c888308e21f4c19b8005075a0c642d085df0ab216742f4854d03ae21840ef886d0216018402e83c3108e01a4133800303fa02aa085c01909260d443e98883066e075c43081df10da00f41e181550c6d00fe3e9801b0286220c00c84710fa60cdc00283ad05ca0c62002c0190fa6220c19b81d710c2077c436800504ca01844aa81c3109600fc00d859d0b4217a42ef854d0ab2042c09b8068821700643e981d710c201840ef886d04ca070c107884703fa02b609781830159001600c87d311060cdc23881d710c2214c18d805d108e222409f83b1063216742f481850a9a0014085426784ce0c8e24781c48637214c00c87d311060cdc0eb886103be21b4249803d11260ed4444835113160a440e1820d041e1b0a172c59d0bd2153403441cb8bda16a20a8c459131905264498511112104ee030826d039500fe108803e8087251c430404180860104430885300a709944a3403d891e269a00cc03d00320c9c445848305ca054444585151122144c44984dd029211ec444803d00320c9c02683b304ae13f42f2858d0ac2043442580530fa6016417f405382a2222c28988930292095c28a889109ba22241d9803d09060064193833d10f6118425084d909b6223c446845b00a50436067813b02190bfe0ac899085cb24e4429425180c60eec1914149911600f42418019064e05244304151807a222c2418019064e054402c832082a309440a8886084a3222c01e848300320c9c0a4c0650641014e23a84a309fa0bfc2ee403d9116220c0a4803d05ca1f4c02a805710a6218423e805310da144c28a8889112622441d882570635014e441814905ca1f4c02b886108fa014c423805510a600f44458251069211fc240888f112607fc1da83448693052417287d300ae218402a885304a2220c23e8053108e00f400c83271116222419583b110f6118425084d9111e07fc1a2431b89ba13f42f085cd0b460c6a172c88300320cd4444414991060064193888b05ca144c444889511260cd419583af0fa621ec016807902ae0a4442983c3087610b40a4875085cb220c00c8327111621b4444833506561f4c43d8461017e211c02582e5094211bc242847f09022184447889303fe0ebc1298345837e0d1418d42e59112088c44a843b085a0bcc3af42758bd21552130c015017502062f88583054100664458019007a0204032806300b2218442987d304c2144c28a88891126224409f825708f60ecc26e84fd0bc217942e6858d0aa215844d44005800a01a2130c06510c201640a8c7d303a621b2040c019007a222c44181510102015402b885310c211f428985151112224c44883b1133e137412b82608103222c00c815111061f4c2898889112a224c04083af0b3a17a42d9854e82a3220c01e886d02a2015402b805310a62184423825108fa22240a083b10632168c2e6855f030a043a0a8c86d0fa611dc436803d00c201744298847110622241d887d302a2225413a8005130e10b42b0896d07b509d61d8815100d2154c2c685b909fd00761da82551305006600e87d31116006409cc48306920c82028c50904e9006600e87d31116220c09c85130a2a22244498891075e1374172885302ae26844308051133e167c2f585990bae006403c834b10f611741cc84e28033006401683c510f50b9623c804f131216942de85e309fa093c0a4c25712b104e6441886d0272052424c834b11120b94430814f10f6222430a88890a1e22544488399085a0f742da85eb0186166441b801f07890c561d483e507550b96436814f05c908d61cd802107b216d42db85eb0b7a16642f18301088213f20a4c883027208d44368889062a218403c802910960524313850f0c2b185444943159112220c24281c900f209b40168029112621ec42583af0736052431c863b071a0e941f183bc846b04dc0a98889062a218430a889300ee08d230ac051087f0ebc4ce899e846b212c444886d0a1e225421d8891049610b411a8728862b222409b848505cb0724136889308f20ebc4ce8314827321b44418853009e22240a083b10272218423e8251130904e64ca888310a604e444483b110da050424c87b30392071c4ae82e5087e211c0c481850c29269618c899d8b3a17a42d983db085a22524cac077027125b62c685b88273214c436896d026e04e44258991805201e24b6c853110625b4430886d04a211f402788890762261618c85a30b9a157c4bec10f017e268a313c84b10da224412582350c4d25b624281c9110625744298889076212140e481c705ca10fc361c8530f66211c0c481850d85257628483c28f6b051c42545db828e22222e7c13d111117261d683af132204c2003c04b0762061418c810b0b42001c2ef8559014d15760a78888862f014406180bf106e) (ReplayFast.packedGroup 6 0x122418e404b880a25ba024c16f01a9011e290852c808b148429840438a4214ca020c16b02f500fe0b5817c805b05b40c5402782da0642010c16d031100160308004803f1234128401d85d2142a00cc52112d1001e0328948800300044418007009603ec42340038222005a000c001003a000c02980448007000c085801d10c200640ea886d000600841a3887b11120c9c000813700aa01240a3884b00f6030c12781bb106e03d403e801f030602a405382750b2d00860008003003a0154444814f10da0bfc3da40018002000c00e8055129600044448027004221b2013c04100310086001801d02ae01543d9801900f20bfc0168027109621ec41b839b067605d431c84fb0c050006001800110c21244010801d00aa00a40688017064a0ee402181530f6600fc4a381c7111e04a40f480c30436087404383e7086a04343198653033a1862021c04d000500fe001801d00aa266a010c00311120004430849100320d1c43d8327003a0154425839b004216642f585b50155000600c804300060d1c43d845911120c9c00e8047009e00a4068807b0092211c05783ad00020e5c1cc80fd112208fc01f40af803a0344001802900aa04b4056c0b1002d01ee001801d12ca224c023801908e611640ea886d017e030c423883700fa007c03d83ad0152166c2de85710b96178c0df8497088607f40ff84c70a46112c44740a9803a0344001802900321164095407b803211cc001801d00aa0c9409684890306223c0ff856d037d013e00e896511260064239804300060d1c43d845911120c9c02a884b004208d42cd83ad0b7a0c942e58489092e04344474043849e013c021406984720aba027c1bd000622241a3887b003a2594449804704a621b4127805501f6013c42589550772093c001801d00aa03d40c1884704a621b400c84590f6606ec061818f106e0bdc17582ef00fa0a6c31280a7046208fc27a8557112217ac1cc85d709d1013e127801d01f6211c193800311120d1c43d8019008e0e6c01085970b3206ec2f485eb0aaa16d41ec83ad0159011e00c801d0006055c01f401d90a6011c00e404d80ae01a200ec07b1112214c00e8047808e211c026800300ae013c4b0888280d3083c0e3401d90a604f44298003009a007444983b3000e251c12780570922071c0fe8069108e000c0618837030a01f40574069841e01364298889027a033c429886101f6211c0018889009a01a444980c3076620dc0c2807d021e157c2e6855b0151033e429886104ae224c034c00310a62184034804d000e033c1a3887b064e22240618511106e224444a801f073210b41e2893f07b904ae18083c5072e265c44840fb817e000a067c889000604fc0ac884b0216033c026800701f6000c02c89870abe17342b78141009a001c0018059003211cc0df81ff025504fe001804d000e016409f814184ae224c2468320827f0134444800701f6000c02c801905fe01e4425802d10f6116419d84b681f703ec001412b807a223a03dc01910da01ec02040fb875a0ecc13b889280f7000c003805909220c8407d80070922000c02c81c7041e211c10681fd128e093c444885310da050403a812b112609cc1d9822d002e01ec0c280af821e157c2e6855b015d04ae0038491000601640bc410d8032132c44a40fb800e12440018059038e083c423820d1112214c43681410f66086c0c481850c220bcc44a40ab8a860f62010c02102a100f62448320800f001c44487b5000602ac4298019000e04dc3d9802901a200f4229845708aa1164448888d10f60e8407d831106c60d9449a403d8156214c06880030052015400c888311120ccc01e8007026e11c424987b303aa01e4436834d062e030c05f85c9111e20dc423831900fa16942ce85a10b7a17a42ef85cb0b66156424b84c7021a0e5c1eb819b0151043606880fd01f60a2c4bc813107ca0f8c20583bd0a0617bc18840ab911204f4003403d90c2001c01e884b021a000c02b813700521ecc2e780ab10a5043600380458aba21b201ec5db000d007602b803c800f007400c8003000e056443680410006015c00c888308e22224199801d000e054c42983b10632168c2e6855f008a123c0e481c7049e083c4d1810e808b000c444801911060ccc00e800702a6214c1d884710632168c2e6855f02b221b4449825512f9001e00c888311120ccc238800710a60ec44d24007800e006444188890666000c00e847100aa03442e489a4800f0114001886100ae006444188890666007401487b3000e00f4449899f0b42177c2ac80ab10a602fc0618847106e061403e80a881570994068895501ea070c00b842501620bac0c740078006015c00c888311120ccc00e84710156214c1d883190b4617342af80bf108e001c0c281fd021e093c0e140ab8006015c014801909261ecc0688079000a0d3428c80c308d20e844b58311081624d200ec8890156218400e884b1106000c086885302ae04aa086c019066611c41d883190b3a168c2f485cd0b66157c1ec810d073a095c0a4412b9106222400e884b00061ecc09588930a222254448839d018610ec41b842d02ea193427d860a82570064199843e821702fc42340ab803a212c00c888308e2000c02b803d1126222419983af133e16942d185bd0b9a172c2f1855f0156093c132810d10a502ae0018057007a))) (q (q (ReplayFast.packedGroup 6 0x22b40e787f68a5b21c443281d30fad14ae295852d03a207743f2452d8faa075c431452b912e208c0e788bc88f7027423d45298dd60f54310425b85a6096a269c01109a503d620c810701e901ee11381e10f7201ea293c57503e511f616b82b90a3e11f2292c4b50405144601c818509c325ec0c7440981de058a157c6a50326187a135c22700a509a64bd81b3008108be204818081a7034c15741f58142039c02040d384d6034a0b5c48b058214441778427031a09a402d820f003205ac29080d3055e020c0fa804108b62552069c0d309c208ba051c40b01ce028a28ac593072d0e6e0f0839a853b041c14e40d585ae035211bc579046d11f625a81e10755028e051803e80a7078415c8052886b1e2437d84ab0f59105e183803a84bf0b5c21a825e81ab105c06a427382060a72109c2a504e5020e109808287370b4c25a841707350a7616b84f712e20e5a104c46f0232145423e420584120a7410244eb8a12048402880650785139e1c6897e89af0c8c1e2853488d70774472444184fa22c2122c4eb0882139a0dbc2c508d500ae0db802b048911ae074803108850f5e24384d7002d09260ea87ec83d70f5c12c41b7848a09240db40d589ee0352041c08303d500c6124803104890926122846b049107c60f081f08a47127c28e420785b612d41034367880e0d9a28ac05d04e509be3ee87cb03b61f9a129c26f04a609ca0e0c11d0381144617082f884df08a4137405b831a016c495405d891e01721fac5f3072d0e561ca83f48a1b22c43f681d910d1142e1e283230a5d015e02b81c889ff141424544fd8732234a27dc41706d9070e1918007038601841e1410d821a09c2276c4ef01e2092a1b4c49f06a106fe1778427037d0b0e15681fa838f0f8c1b4405d80ba071a0d8c2c3036213b41234003822e000a27cc111071d13d621384c281c7038c079801689d300e418a44e58392085a0dfc94d00ba06fa271c44709c9137e06f801689bb00d40db44db8456005a26bc1e9042d134e00a81308997122c2388018897b109c177853480ff102403f40f7858a03da25bc0f106290ebe16d83ae86db0b6c1b64491882212421cbc2d7072d0d2e163834a81ef102407b44a985c204fa12bc2c102fd09462348250807300e412b44a3807225d224cc2e108cd01fe493818100fe03921cbc417072d0ba620f82e90089125e04d8442892712f400c4491878e24f2245c42705de011223ec11905ce09ba23dc40b0301009e177802684a300dc12844798a060e7223bc1a3033a17f223ac1970c0111ce26d84ae88e3121c260424384861ae40c9862e8487067c0ca86128177002c05d406580ca257a0dcc035037108f6235823d036906e612181b882530b9c2128129031911be1738119004111b6212811b0059119e212811b0319049e1738127004111763ec88a103ae219a0dcc46b03710bb6176845b8a06108c022404f81d6013a221c2c5088503f607e80890195116608f816088af101449b4455813a00fa1dcc2c10771113e20283d8888b0afc14982f8840707840dd8202888703a4020443f89560de41d74439818e10ea21ac5e701a90206040857303e50ffe14a82f8830b119c0da407d837601ee16a816700fa01ec2be857703090f8616083a087bf10041b8436186c20f7c21843dd813a250a0e0c1c112e504ae1bf812a87b70a1417a436d896a02ba1b4c3eb06d90c3e1b48465061d0f6620f843687af15f42b243c589160712100c2c704010e3e1c7804887770e1c21d4201880a0d2a0c2c259030a08021dcc29905f1096e0dd825a876b026c02043b388760e1c3ce43af896a0eba1d8c5770afd0ebe2e980ae847f121c11f43ab844e06ec03d83a98aee080a1cdc51f09ee089c1cd43a185be0a3c17c436b85d60daa1cec48d063903de07b89268737162c06a439789ee033a1b8c41d086d036615c83ff011a036407e436b817204fa1b2c401086d0d8e2d585f8869b0d5c1fa434b813606020d9c03503650d2623181b4868f10144a04345836a06cc223800b038d0c9e20281808637018c18f431985be0a3417c431780b624b2130c05b04c204d2180c41f00890bfe02f803c821b017408642f789ae1282018c031036d0b9623f84a084eb11b413a42a1884a24aa145c033061509de2368039062107ae25481ea84eb00e4187423b80c625420fbc1f7047606ca136c3e30781099e04f818e84cb0454024426387d210d212bc46d036d04e601581b280b3016409c425581d20b142058926842b15ec12e418f86d60f9c1b8410d842a04320c5c18b0762063a129c48f038d05f60be800084a30e84188417782ee214211fc44f0a1908e61538180846b1224192420f85de06fe213892a837b0b04493419185c200820c7c3b51139062e42a83af10b106261168048830f0e941f7836882fb10bc44f417b87d610d20bcc057021d05de1d883b3110d009e213802682eb0d540b841518a3a137c28d414988ca0c320a0c08f002d04fe210892a825b101401f412b880610e2087c211021b122c0e3410b8c62185c0ca860a81fb05940bb40fb84f624ca07ac167030d035628f852a819f147c29340af8a3e14a2055c5950b0102a62e285c2814f17142d340258baa0092029c5ed00a5021e2f885bb07c101f62c382a080f7162415040538b0a0a82012c5470049013e0b584fa809b) (ReplayFast.packedGroup 6 0xcf43f9417d82fa13342ae83ca835b0a14140822f08660e8c0d6817d0a72091428285030e8a1d4c1bb83c9079506b639b81b10e9d008e29e8211004505e600f850f0a26118c22f846107a614a40f686f308a6099c06183d5087606b4142828102f208be39c81b10ea905e61bd853d02f2210c47b835f060506b60d6878906ee23341af883c835b0dec29e88dc803f143c289849d08c6126c22f846107a614a40f686f3090206b4064817d003e08ba0bec4c1073207642af401f8a7211e400f824502fa019c0b08658848b0a14140873d03621d620d6c50f0a261274231846107a614a40f68453035a0324011822f003e09120bec4490fea0a1c2f7850302f909160b082f3048a019c3fa813d0f8d091632785550ca908be17980f9845e03e4467832f0fe903e607c8246845f2354465833d0fe106b629e80c9004708bc1b3833d0fb61ffc4198023050a09142b481ac86cf156c414421186f614f41e7891683db0f4c294807908c2117c24d84630a26143c0f683ef086a089410884ab03de14241b3837b0a7a14b40ec85530192030c42145539042031c3de452d8a5a2372108c3d50ad608442a982f311be1584143455391ce076441845098aca15543c243678f460d9c3c443d58192030c21d818f07aa2364179891a886b10d42a9850910fe0ce419e800101921f622a9c88106720cf400080c90fb51426266800101920bcc435833d0f9910d644f82f310dd0fbe23084630a26143c1f7850905e60e6644088a70732227a1f7c3d30a52118422f849b08c6144c28783ef03b2155c2ac855f03da0324061843b031e154c21a455f845e20cc1cc88288aaf143c289845f08c20f4c29482f307df13042ab83ef0aba133419c88d087df157c06481ef07de158619e88d08abf031c064883b067a0fba2aec8db073223322abc8df03de133441f80c711ad154e1bd853d079e156448b889f0ab607bc06380c90f75130626088e08a5b031c4204529893a1dca284c87510d60e6443741b1845206c227ec40307b1130627e88e887df1fbc1cc87fc87a7126c3ce407988c2117c24d8463093a1124289850f090201e2143c7ff0ff213243fd4233839a1f8a0bec4c1073a05f412381cd042208ca123c7ef06561fc2119c7e106561f7a0bcc0011226245c0e684c9117605e448a4079843e01e43bd86eb04660f4c10d870d048e1cac0d482870c7a15b4255877107ba15941b386890ef214b40b285090a061d0c23e877c850f0a1c0a687cc87a7032421d87790192087c37580c3031e091c3b8872b06f2154a119c3d30ef501e603c823307a50f561bd83770f110f4e10f8247043613041e9873303521bca1e9c899113e132444d43cb800220740ec88d6846708cc064843b043e091c061818f07a60dec1e5800107de0f5437086f90aba140c29b86fe87df10b448d43d38df61ce43c481a906ee0002119c21f04660f4c1f7821b0abe14a4033814f0f9914a629486550aca1554321864f09560bec43f4529879614dc32885030cb10fbe0d482470c560f541f743d38c4214a41e986fb0aaa1bda119c21f048e15b40b0801f01f205f41ea86e10aae0cac40c82330fe1155e40582330fdd0f5625581a90e5a15941b38739079e1cda0bec7cf06561f4203cc21f07661bf43d6817d0f4a0d9c3c5837500f215841e583d50f52195c24c82570db2065c34f4079819201e4000855703521cea2b0c3b30f5a05f43d283670f160dd410f86fd0ac2195c0338825100620741af80c70f7505f61d987ad043e1bf41e7817d0ac2195c03387f5050e091c39d4561848e058439d801f035222143ea832f10f905f61d987ad079e087c37e80c90ac2155c39d81a902f9158606483b30f5a0f3c32b80c3031e091c3c5873b05f60a1c467422f8ac2203207cc33d066a232c0ec887880f30c5401480790026030c12380f9058208ba1d1c40104c60e8a2acc559124915b60b080050ad715ac3ec87f9039a1fa22b5c56b03b2074c433456b90e6073c45743ef829a053c3fc4367880e0e8c1f78367018e0dba2b2c37f0865157e2af833d0ac322040ec88d28abf20343ed87ff0656073440d80650fd90c0e00088f7123a157401183990ad60c0a2aec001123a08cc46e455b913e0764470455992460e644824247857e091c17c4557848e11122aac4010aa910ce2018993086515561d183e9086d09ce11382728aa706a4000448389060c722a8c51f03c2162c1b640f585aa03d227cc0e109f10eae16983aa8a9f04844ae44e981e213bc27484ec8a5b14b43bb83c70ee914b61e583cf0f4106be0d7852c89db0a5c276422b81be08aa2a6c413082a104436b45478e360f1c38e45438daa0f1c3684535800a0ef2196c53110060cb4411424785560a8c123453381d2058a071c0e3124d14c629888f9065e2422196c32d102114c619b833f11d508ae1c9822a8497254c184853f08d2092a019c033061503ce079864f079a1e82079c3d1078e1942019c2c501e600cc020452f852e058a132c13b0779026604c8016845708ac13244df897a0bbc00f818c88ef0ff41fc869a805f00bc26f447588ee11d423b86110342198a23bc1a508ed11d60cd847488cb1194184452d81da00ea15bc2b7056a19d2137c52d0a6214bc0e881dd04dd14c629681df03aa09ba297c7cd03ae217a296c52d0a5e07340ec826e8a5f)) (q (ReplayFast.packedGroup 6 0x2cc05b8016815f1ae4054c21b0053156418b802880ff0b4c1014029805202a403f8710815300a43c6407f8052156403f853704461e2a03fc07f0ab20a84052812905b6104c0148223072602bc2fb8577043e08144bb81bb0dc501fe03f80290c7d01fe014819b0d8900a638b86490ab215fc10383610f3e15b4150841305c210940c6812500fe04a402d83fb028202b4225879d035a2504014837907aa12d41f285f9015210c40a683d104ca1fac0dd874686c30ffc2bc40a787f602a405383608af3066c36743ff833615fc1ff819b0ab215e41bc83d5096a17dc2a484cf043e1a9a2bcc19b0afe1b2a103c5810c9615fc2bc85810ab20a84052864707aa17dc2bb8207043e18722bcc5810af1160e309858183421a5a2bfc2230ab115e63098573832e181a2b8c7210a6e1c7a2b7c4ab0d3d15b629b879c86eb0dd43b9426b85b6147c1354569895618822b2c4ab0d4d158625586e6827704ec1de455f8a7a1e2a049c5d90125150624e8540830f0afc0c3455d814a07722adc1a5033a184a267c4ab099d15663b18557834a19222aac7630aa706940d18606856b0ad416745518c5e066c35c452583421a02275c19b0d6d0aee25a8760856f0adc15d8726897f09640e14047884600740234265800e0992246c115023e028425f848c877f076c41741e583ca05c209dc13b077d08ce00082330fe6073c454423383b208ca0e6c551039a13aa124c52504921ffc0eb88b08943113425042f387f6190a0a8c15105e515460e687e48127005c049817085770aec343453b879e1df2253c53b0f3d127624e853d0a761ec224ec76f0a6e1db21abc3fd07f21a0a01ec3c1077a047c01e424d823610941264311869e0d4424e8310810b129c0428356808b1124022847188e2010a136c3e504d909261248524891b17640b84393896a1dfa1a6c01507260d32050c11f0919024e04980a0888306ec220451d86ea1eba246c115002d116636d83ff8a6e1b62037c01700de11621bdc6590a6e195a182c41307aa0dec4a787ae8143028400b42878222037414342c78a2e007c28e418f860a063a0fac2c703e909260ef8248864b012400b425b844e096a0fcc6ef03521cba0c3c2e307fd017e2038099060e061a013c48d064a259402f802682ff0bbc0fc402182fe013c15282a3012a023c010445d8652027420580a301ba117229ac0e90456110c0a0811f00d605721dac2c7076911e608d846708da0aac151853508f2249c04a83e5009202b229ac0e701ba02b225dc4bb08bd11fe089811d0281008627c80ad00060082181c0ad060511760c082a3015a008423f811708ba000a056c0b5015914c623780ad024f02d409340e581ca083a22ec3eb0471039605a80e480ff0b04170807e837b0b8422e81bc89630a040b544a98952030421d42ff841e0bfc25840e581620394194450781de005c18383a4849b25fc1df8507049914b603b815c8a530dcc21d452591ca20bc0e988c68473050411c81708a27030c287c1e902e107360e687f5039e21ba0e6c1cd03a61f52275c86303b222aa23cc041007e0a8c22ec3e30319077616d893083a311740e888c3039e20aa0e8c1dd03a21fa21e2c2c508f5081e0f0820682f305e44588877039e1ffa191c9470a69011e1e28323008d0a1e143818c860700b401083e308f104c6007800b026103e61c080f885030afc181427f866a0a02122c33d048909ce13f827287ab14dc1ea4051852201421ebc48f07ad0e6e15c839a81c70b1407144df85a61492258c42709bd00ce07b8032862f0b8c22d41f983f20c5c107429d844e0a7212cc29109d5053e20980ae829706ec12c4145870612c20a1c143028e05340a787c28287050c3fa81450f89050e0a5814310991436064843a831710041ec4177831605dc442405182420142284c64706f218fa276c28110010d7e1af895309d912de008800b096d13be210812a89830bac05c8020896f108400180b500590c5e058831680ff24ac02d807e890f107c0be4481880a0dc203ac383087501be03a806f002d11fe495847985460602174c50505d111d60c784a3000106c620e838d03611186089811d0131117e2118503008d114e39686e109561cea157c453055e19c222ac7990e2a12d43ca401f8902007c2504099812202620a0c0950281114e229865b0342183a229c197033617fa1edc2b307b510d605c846e85ef0dec17b836c8867109412343ef883e011a1eac41306d9076e0ef81db0fb50f4e16d8550879712ac1d742478172091a1d1c0b9041d0e6617183b886cf0bbc22d435f89de12da19cc2ef08cd0ca62058454862701dc0b1430385c20ffa17bc94f08610bce278851c85430b84150428787c6249a142c531066a0d0c19e88ec85030cac199880484cf0cec409424785d624aa122c3390656203a117c48709aa1292108c945086107b623f82f6821711d408581ed0332064c34241ed8d7a067c33441b18a0e0ef20d6c2c1008105f6171804482f314340e9817880f301e448388f3067224320bcc1cd0fb501e603c88ff0652245a03cc313066201e207cc09d031d01e647b832b120d008e44c81cd117d007e00f80790ec5007e0f6852907a6118422f846308a6144c28786f3003e05e401181ad01f206c41bb817d04ce1e220bec43307461e1410c817d00ca15aa0d8c3cb119a) (ReplayFast.packedGroup 6 0xaa120c2890799057e1c2815e83b7251c13381c883b307641df87fe83b30764235887683b307640ed88a482ff130412383eb017201c4289800280d3090403440b382fe1e72048c1e901660d54048817084cf123c1e14125894e1d8a079c32d06c20a1413f8266804f018c013405d8142026c017812504460afc0cb805d0c1a0eb407b80f3024a01740c3837b06060f7420882f305910c0e0c3837b0b7e24a418184fb0cad0c0e0c3864a8593142421842bf80ba186a092c05d024a01742ad861080bb066c2c1805d07ba099202ec1a5033610a402e80af0d6d0a061fe860c84930f6c31a40f98db214f436040a1814203e401786c90336065c1248651092e1a4a124c6c90336065c32280310d25028607c809b005e0924111835900520a4c1408359005202841154281843e0d6401483170d4e0a0416982db04b21ad2140c4590db2103c36d424981f209241408197057e1a3c14980a0857f0954115c1970d2d040e081878c82b714ec3d340a1845603a4221808f012a0504050806b02b50a0612480f900520f740cd8572849300bc366414f85b60dbc0a7423588b21b6436d83050da1077e03883d082771b3c25a86ca800f001c09d415f893e01dc1a8851b12ca057a0d6c1ad0d7105fe29e876281f303e4017817d8d9206743ae40f9805e03e40be819d02fe06b60d18664831f0de4362417f8a6a00a20bec19d03460f1433240f9805e1ae407c80290a6a052e0cb868081f300bc35c819702fd026e044870080370bf400d839e8113026c0178088814f1aa40cb8676811303e40c382970e421ab40cb867904aa03a412b81ad0446125c29a83cd0e22151c044871f0ae21b7438e870509560de41cb80a70bf103e6354819d0e0d00c615f829701d20ee40d682ab0061026e380802f0c4609941e2819b0342197202ec3c5021500be017828100ba1c02017c05d005e1c1a02ec02f085203e404d814b0672083c4cc80b1000601c402e8725010b2664088842705de016c107852102da12c428082990ed61024042840d0729017604d842705de052c02d899902220264164820f0162000c03880f9046a0a640be876b043e077c069818f0606007c02e414b813603e411a82490962052c314409b81f21cd411a821f01f20b241da87310dbe14dc25a83d503c217dc04d857709be1c8a1dac0f907fe092611a80f907ba0922164c2230469092633d81a10c5108d607c802f0e4905e60bc83490491009e0138235097907d606f852e81f300bc07c876305c2111207cc02f01f20a04317826502ff0f1434040f9805e0684140862e81770ca40bf8037017603e2041c2c9010500be017873281270ed41a581f501ba0f9c049441b816a02c427c80ef00be02b2207c413087d0ffe132862887b714f432b418f86fa02d40568099031d0ec634983c70d2100be0d185570d2e24dc2218095011e00ba1b1c4f7072e0d8c248408382da148417780190916083c0418998842b089c169805304290d4e1c283528753101c283438f88c2038404c4325858209a214fc3810a2109be0388159064907ee4bd829e83d708cc266856a83bf129422384ac81eb041c0f580f4839b01940e641d7801e002c09a40d38182083a041c08301a5075605f820e8177135400c407380e602ec0ea81df0fd102ee46181d3105501ce47187f903ae22ba006c00d017501b6039806d002d0176065805d04dd02f605e820e831b11940fd404980c20582017c00307ca0f8c0c6802d055602d4056802f00910dbe497807e8607128c27040e1845a03841c740cd8522033214fc4a3030a0dba126c24d08d903ee07d83b112ed026e261846f081e1572049c09b015a0c0c08b8092807f039c01f425f8b1e0f6a06ac41b05b6041c27b80d504be17dc14f83a887c30b4428a43d180d6005a1e6c229036d0e4e148847f02c1037e06f80ed002d09de0a0818083f709dc0fd4245848a24521b0c32d050a13b2122c24511e90abe28183ee852b157c3ad414b815e052a141c1a509d5099605787808297068434541038a6e1e2a057c1a50ec6040c05480af0b0212c4139410384ca0a0c054876300520b8c160819b05f21b5414a828f055e1ac4359821f0436040c2b286a702961ab2157c19b0db10a0e054828285430afc1d04283815e09ce3ce85370f3d084e171850507420a3c109414b83c2089c15c81a90296149c2bd42658342066c33640af834a09943b180af09621602132c2070aa202bc0c3802904ca10441e682730336088c25786a70582066c36c84ab074204bc359810310b909ce0cd81a107f610a4157865f0572086c111865d0cd607841bc84ab035216bc218426583361b52103c21f0ec5052e169814a815f069405741238172091c09384c107c60fac091823901c5052e141814a840b01844ab40af8f3e1d8c20980af01520fec0148205040e0de413283cd086216fc49483d5072e086c3814265805202bc10280a90436087c103837908aa09942fb8549099e1bba132c3d50e29081e3a48795072e13dc13981030bea1514248878f01ee1cc2102c3e1015f02bc0d08698815f02bc0548525079a068420883fb0d2a0de421885bf12520f54101c21b0ced04a61cb8702815f00a40d086928153088c3b14029815210941238028815302a405786128153067405780a90c5d04960ce862e815f06940cd80ae816f)))) (q (q (ReplayFast.packedGroup 6 0xd415c800906b212bc1fd80310f621ea43d2871f0a3e09fc1c58749064a06a4043851d08621dec03b839311320d7441c408783c216fc2e080870aea07cc1ad81f081b3002425580ad004a00d41ac84af00620c940d488988133009400480ad00060e642a6821b006d00d601280ad073200c400180090d6202b410d809b00620b6439d840f0e790096018800900060094115803508221b5201ac66d07f60d6407e80350da100de1ac86db01fa1b641e586ac806b084406c4009801202b41ee8780801302b411180ad00620a6404c803300120b7c06d8197053211dc34786a10d3e038c189807706fa058408980ff006e00d410d81cd069d038e20a868905ee080a004c0ad0532038c171821b0a16065c00440e3832e1a7433f86a104fe1a6a070c50512b6084c138811d021d036e282895b04260c6408e82a5021e09c2067c4b5029d02e624f835280fb078403e40b583521ac2056c763033a026600186cc812b0674366409182ea0f44065408b82761aa203ec22704fa01f2044c0030d45016e018873080ab000c01886ae807f06740d6403b8d02065c0d64033800600c4012c6af032e19ea004c67f088219e2001c0251332083c058800300e200240138021006210a40198085010500ce0128999041e02c4001807105de109c02d800901de044404c8307007603bc204823d0629009e23680b5016203bc08d852d00a90096013802500a600cc01f808902da1d1404580ad05b6103c3ab82230e81022602986e6807f014c3a6403380a600943728027004a00fc0448165075a014c0d1808b005e1d1438282db081e1d5c11180328117014c10d873e8113002402980210cfd014e21a808a807f009404481fd01161d62012c03f004a036c0d18009004219ba012c027007e1e7c209805305ae0024048816503460254056826b0be6033c27984e7004902b638e84990e110256219821b0eb9024600480210d2d014e017843301d100fe3798009004200fc16981fd005e089c3cf83970be6147c02981650d2d00fe0448717007e089c1cb85f50afa13dc16b84c1020209f412e403f806200bc01f821b0cf6068c392408b8522038a044c721007e1a6410d808a804f00c40048089004d022e0d187648113101c261846f024e04641f580b1071e03840fd801701de01c420b402788ba00240188027005e02241118381056e02443b1808b03461a72048c46708da0aac20d408b8116068c07b867e8117068c350408980120224013802f08ba022c04880ad082602542f980b902ca036c135875309321d0206dc6f909321ba205cc68709321a72056c1230f31024601881330f3e104c04a85fb0a960b3c13d81a30cfd022e0048027011200bc22e879f0e960e5c2f9869702ca09ac3794089804e1c5a02ac38d0499009e12384c101220fa408b8111075100263c8800906721e5c04480091332044410780ad00e20ce401384b1011600bc22e84f508220f1c05c805506e61e041ba837906d21e7202ac3f90862171c379874b0ec6152c02a40b98e2e022e1d1800980121bb4044816d0012022c22e879305b61e1420787a504461d9a045c03f0e250026379816d011200fc23c845d00121e64012c769003703b43c3400982da022405c817f0e960e2c1e383f9007e00bc22e8173030604dc3cf839706c617cc2fb8109020a072c13581a702d2159c3c080090356036c17e808b003600920bfc089017200fc381816d011200fc38382c105c20a1c38c8363020206f40c880e7015905b604484790f2e02e401f802f0e960acc07b879e817300fc261812705ce0a441f18209054a08b413b403f848e130405c83e307d6045c0888141047200fc00b412389321d92071c2e701c503de13d83e081db1c7437c82db0446103c3d440e980621cba044c0630112266410780b1000601c427a821b037e00c414c81788113018c34b82230111038e08c8161041201c41168530811301e410d802f09320b84044846f051a04640b0820900e208b4056409586da1e72044c79f02ca1e743cb86f307361d2a03cc21b0e2d018e34b81a30ec5015613d82b480671cfc3ae826b07e900c601883fd07f20fec019805504ca181407b864080ab08c4019805d0436015407b803300620ff414081a50d0d01560198031078a08c402e83f907fa18240d2821b06ad00ce274803107ee24dc23b40318462022402e821d0112025413282410c36022404a82650462017401880330246154c31740338112025413280310c5e08c4044805d0982025401484d30262091c1f182650852154c16280f701c6060402a80630066031c188403380660e2403c863c812b022401883c50aa902260448231005e08740448231005e0a5c2608111022e091c1f6843501720e8c0bf82eb08ce05b40b180ed01be07a40348517047e0f5c27240898112110c04a808f01d20b1414b82670a6503f60c786d8811309040d6803184620a1401882310112086c0174089830e0a4c12082310436088c274808901421a9c36c866d0db608d420881e1057a0b6c207836d096a1dcc0ee86c70be60c4c03b837d014a158c06b80fc848309040ce87628483061c0ce819b057e18bc16480f7057e06743b382c9057e0bcc29a8241033a1d7413f873e85e706743b742c9833a065c34082bf84620a14018822a850b086c02e427f820e0d8a133c06b09b6) (q (ReplayFast.packedGroup 6 0x1bfc3d884ab0f1900de2b286c6806b19cc2b7868c8067000414d4031812e06ba017c15704dd00a63b18199033e19b2000c0010f36007634b80230876034c00e4025832a1a5a011c7970f3e0ecc34b801d0e660b4429c805306d6097c27d8128803b0654366401b86fe10ea001c79b00030004001801d0d2e006c3b14003834a000a00ec1a10002000a00dc00107ba018a00ac27d04b500060118273003a000400a83dd062e006c34e81a10ca1007600a800105c60c5c1118299088a0be415282b10062000410d82e30a16006c10f83dd085e00742458019017a034c11781f908e9005600083170036005402f40238446000200ac00105c60c5c00d842904460e6414c8445043e086c17c82a5056200c42858015003b1a740cb86b10d5600d43694015862e083c0ea80b10109000605981250002006c176879680030004214801500520d9c22d82a308f6042a00ac01b0f2d000600d80250e660004017803f005e00ec000c02f0036000400e817c800300bc00d8025002a0e04110847b0a220a8c000845b0ed100560178015085a006c012819d0d5a1acc36a85030976116c019826d038a0a8c1a581bb04d2008c3534015885a006c01282210a421da421185030976117c22d84b9054609a4019826d0782011c00a81810722114404d81408067116c1518423022a047c0a0818100820f940aa8055007900be00d83670f2d006e00d821b005d008e0d488628037008c00d869703421922011c033005e008c18c82a500630a3417180e0804700bc17184450e6600bc171850b0062006c01180a705c60a6417c82b1043e111400d8035806a05940cb86b30d4e06ec13e822705a602d40f087b9010213241d540358cda19fc33a81bb04fa01ea011c02f043e0b8c14c850b088a00c4011848b0032034c0ea84cb045e11240da81ea806300c4019c02304e500c60178023085e00c40cb86d905c6111427a821f037e083c2658299017e030422481b5046500c6011801b0d2900be059802384460494011819d0036052c011c0230926006c0d6402380361b3401782210462020a00dc429006600d400d83dd0a82092401180e5006d008e01a803300360f7412484290a8201f401883ad004600de0cd80f88047266427f8329026210f200dc0350066006c011837a803700cc01a8037058201f4018816b043e0c94257803707fe006c363819b0c85006e1d6801b0cae186c3108569074206a4097862d020e215a01bc2950036092201ac03300fa00dc24e857107ba0b041dc8319043e0a6408182ab05960b8425781b708b20c940b380770a6e1cf43ac86ff057206a411381e1095600d203bc1670f621d2439d86fd0a3e13dc083827d042900de1cc80b30067088c0928077006602ec366819b0c9100ce03b80bb0702102c04e822300fa028c12a834b08f60ca401982a505460a9c06e8091014a022400086b90e0e1cfc01b872481130a444ad8505021901de111809300ee0224324407780fa024c111802f003213fc4cc848b041e0884259810109e602940568076800310bc0ce8001016a1a9a049c0a9012a02a403e802f003213fc4cc848b0126083c259810109e60294056c2f10e2e1bcc07d874a813701ac24d852a80fb026c03e80948143044c0c4409b84361d8a044c01b050501f621483a3043608742a040038006192203bc0230c5d01be046869880c7000c011864880bf008c322405d82a21284278405b85761d9202ac52300ee02e4128815e80a30aec383403d8a0600f422f40378376089c13e80368007000c10f8763012a000c0498062806f0b5407a401185160632004c00b0011001e00880068067088414f403184620172012c2310141008e09b826480370d64057401582de0d32004c00f00bd001e00a82388007001c00181970111000e056800304ae1a5a003c009032e02b4001803104ae001c33e400980aa001e0568299015a086c01880070352227c2158001019205e40ec820502c1000e00186f2800f06cc09c8162800702b411180070f1e000c05680230732001c1ee821b006e00943c94007804602b4019800900ee086c1cc83c7000e1ec428f809b00b61e540668749057201f438f40078012008c056829900660c4c07380dd00ee0f74257821b073200c4028809b02ce105406782dd003601bc066808f12820f941f18007064a0ae406c83d3081e089c3a240d98e2212ac2b5401b8012008c05683dd078e086c00d80cf815a0e643cf409b815a008c1ee83990436000c01b4051800600c4229809b006e105439a842b075d00ce00480d90f4a000c0568023073200241ee821b01b200dc0ad802585ba1e14207871a804700940118033015a0c5c02881970d3e059c350821b019d03661e78772804b000c0568023062e009401940358f6e0202011c0230012065c1d840238012000c2a14009815a002418b80ad044600240568299006a0f7410d8031064a096425f8023095e06a444c886f04fa02663a480878ac21d12011c4af08a6008c46f40378d8e1b6c2098036806b002401a8051819a01442a78077131d00d601a8033010e02640b381970d3e033e33f847d0cf1026610d80ac810f00d40cb86a0806b00cc00480ad0006009610d82590db6009436c86b302ca11f435640258cd619740678660801302b411180ad004a0e6406c80ad004a086c04c841502ce) (ReplayFast.packedGroup 6 0x20944038067105500e601c88fb009a240201cc06d00ee247a017c53f005d00d60168009006900be0178815104a0144403402f805e23ec02f88ee805f01dc02c890a800b1924017800308760114001841d002a0eec00680c902c200c408f8039008208344a3800504160c8c22684470362121428c83f107e601a42784039800603240188009077612bc0168039007a00d42b540398192002400183bb095e00b401c40458902000a017c00308720154017403f81ba04b2017c0030c9200b40b081d7002a0eec006803101a202dc0658383026a0184163802f004e03ac193844f00ba0a8c15385ef042d00be004800300620eec16381b902c200b4068813500c2009401784af0ad6065401b402f895e00bc2b5403980e600d60128037032a00ba016c003077600b400a800c805f00d433784ab0d1d009600a8762800b00140ed401580060ecc001801b0f020054012800f00f212d400180090446086c22580c7068e12bc3798697095601ea00ac00312ce086c174841f05c6135c0c380150446002402284e3036a1434257808703a100961118009095e000c03a821b00760094225802f1232031c1a388450dea01bc3c1402f805e1e0a012c079002a000c03a821b00121d3404086f505420a3c0298735007e06a44504015800601d403c8223043600241278015083a011c1ef843b038604ac06484af0896012c01d8065010201243c981d1004a06ec01c88b480cb06ec464404b896a014c0dd88c511821fac4b18077116d005600a804b0d9900563cb8079002a06ec04180030f22062c3cf4015820e1064001807500f2088c10d800900ca0214259838b0896121c0c384f3076e16b42d88577015601fc00a86de810b01e40dd80790006259c3cf8083896a0352040c081096a0ecc00140818006086c02289670f3d01f63d587690a721ea203dc08d1089008e1f38022803305642028927054a04b4062808f003a006203bc33d0ee501b619f877280cf0cec3b9406587921dca031c3370ee5017e19a877280b70ccc3b94059865e1dca028c32b0ee501361a18772808b1364022404b8952000a023c003055e140c1b8804300ea24ec136403d88c6137201bc0370db100c60b181430c9100be1bb8772805b0dac001402981e61dca012c2fb0ee5008e1f5843680430dc4026401980d600ba008c1a9046d00361128009800600241108219043e0804011800d096600a400c8021033e1a5402384b50d31003603a822100461dcc012804b0432138c01e841f00220d94095843b0402088410f80c901a600b4018806700a20bec006880480a31aec0cf86668097009401182010012087c00c8028808b138c01ec07505c900c60cc81930d0100b63458193033e1ada014c2430cca066434040258432088422580110046009401488f5019200b2014c025043208842258011004600a4016c809029a23f2014c373004a0864110844b002200b43b9802911e20cc447e402d817e030c01282190442112c008802300ae23f40f28147027a01b442780d110b500a602c8903068223f2012c50d0a52086411080230896009440f814d1229009610c82210896008c1c180250ee600a411d8067104e0cac40b4029808a209c19f8920804b1dcc0338024801b1254006866a804b1f2409e8826803b0f9413140118022008c100821f0051004600484210876031c060837f070604fc01682a912a60ab400e82e7002205241ef813080470024324401d85460b0a006c19f03261afa004c00300ea0024110879c8013000c00e821f004a1ae43b9849504320074100877300aa002400680250d5a017c110805b004600f400f89630026012c018829702c2014429c86da80bf0ddc3624051843208842258055048a134406380c10ba224a424686d509f61b3a025c001008710741de83e506e1004e4a8823b0026002c0b0815d052e03fa01ec44b124220b402283351206244413a80651146073c4624023883e01441ec84e30876012c01183e503da03cc01e804280b712cc028808a804b0804012820680a3107c1f782af0096007c1ce802301e501263c184b50e1d011619d833d105900361bf809f0196003402f402380220c2415180448043014402d870a8013087c3b1800901e203ac001840107b20f7c01140098012031c007c43b0005002600480550432000c024838302c605744c080cb05220982004c07700c6000c007837f0011003e110821f00ee018c007800b000601540b1815d00420a441ef813480430074010876080ef10040014063800610dc1f483a7074a11a400d830c80bf100c09581c707d60c3a02bc3e702f5015628680028097107c15681e303ce11c41804043863a0e7424483ee804f115c324401d8006131c3b98055008e010c1b5844b09de12dc0108027063e012c154843b018e0324193801d052e092c079895700ae017c03184b508aa0f243c9406391e20cd4404405f916623f40ff884880af015c02f832f104e1f940ff87c080bf204446a81d31171015e19e832b102e1f840ff87be809712dc05880c1017e012c0fa801c804f11b412680c107ca25ba010c021004e0d7c00e404389fa083c05889990222077c1b582ff05de10841b28043099610ec224830903da03ca02ac4a90ec5014e24a8772809310840a2404786d61c5a020c0570092072201fc345030a0d2409c80728077))) (q (q (ReplayFast.packedGroup 3 0xd40174005800a000c324800b004e003c1c180c7070e0304001812d01ce0c9c0fb82a705620a8c00484af009e14fc0aa80d70032101413c802d002a00342278013003e0dc4241802f0132009401b84530076004403e853909ee05dc08386f103de20d2008c227059a0a7400882f48027000c2028029131e008410b40118df200442c8400b807a00cc0018649077601541ef800b003e004c021400b80060f7c1dd8055001212bc00580350071002e02a8009095e0c2c184800b088e0c8401a8041008a016c0318824808b2054026890a806700143248015052e00cc01240419056247c02f890e807b01d400140398072) (ReplayFast.packedGroup 2 0x70405b80170046001a005c393000602fc06180c900e201ac193803f00ae005c153817080130014324800b00d6032406180bf0006002400e80570022077c06f80a080230a2411481710a1e0ab4153802b02a6094a005c649000a0a24001802702c21314090800f006200240018383070e092c18d802908e6)) (q (ReplayFast.packedGroup 1 0x400181990ec5000e01686cc8003000c00d8649000a0024003800f019203340008024800f000c00a840500160c9c096803f054a039c1dd8291001a) (ReplayFast.packedGroup 0 0x2a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14972 : (runProg 6 (evenMask 217) (s14972,get4 s14972 0) p14972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4641 := (m.poolC true [38, 61] [16] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6383 := (m.poolC false [17, 53] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h62 h72 h80 h84 h88 h103 h108 h124 h126 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u24 := (R u88 Z1201 88)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4641 u39 39) u62 62) u103 103) u126 126)
  have u81 := (R (R (R (R Z4642 u39 39) u62 62) u103 103) u126 126)
  have u33 := (R (R (R (R Z4643 u39 39) u62 62) u103 103) u126 126)
  have u97 := (R (R (R (R Z4644 u39 39) u62 62) u103 103) u126 126)
  have good : Claims4 f s14972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6839,(R u1 Z3 1),(R u1 Z3 1)⟩,(R Z1169 u24 24),(R u109 Z2356 109),Z4910⟩,⟨⟨(R u65 Z226 65),(R Z7530 u128 128),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u20 Z1418 20),(R u113 Z2603 113),(R (R Z5140 u39 39) u103 103)⟩,⟨⟨Z512,Z7754,Z512,Z512⟩,(R Z1736 u33 33),(R u124 Z3026 124),(R (R Z5513 u39 39) u103 103)⟩,⟨(R Z721 u80 80),(R u72 Z2072 72),Z3579,(R (R (R (R Z5794 u39 39) u62 62) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6862 u128 128),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u88 (R u72 Z1243 72) 88),(R u109 Z2412 109),(R (R Z4964 u62 62) u126 126)⟩,⟨⟨Z290,Z7552,Z290,Z290⟩,(R u29 Z1483 29),(R Z2677 u84 84),(R (R Z5192 u62 62) u126 126)⟩,⟨⟨Z548,(R Z7819 u108 108),Z548,Z548⟩,(R (R Z1814 u97 97) u103 103),(R u109 (R u93 Z3147 93) 109),(R (R Z5586 u62 62) u126 126)⟩,⟨(R u16 Z790 16),Z2182,Z3645,(R (R Z5841 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z6991 u128 128),(R u1 Z90 1),(R u1 Z90 1)⟩,Z1352,(R u49 Z2492 49),Z5022⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z7614 u108 108),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,(R u93 Z1529 93),(R Z2836 u103 103),(R (R Z5266 u62 62) u126 126)⟩,⟨Z575,Z1835,Z3320,(R (R Z5661 u62 62) u126 126)⟩,⟨Z979,(R Z2238 u108 108),Z3759,(R Z6741 u108 108)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z7493,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1388,(R u113 Z2551 113),Z5061⟩,⟨⟨Z489,(R (R Z7717 u108 108) u128 128),Z489,Z489⟩,(R u93 Z1582 93),(R u113 Z2934 113),(R (R Z5441 u62 62) u126 126)⟩,⟨(R (R Z616 u80 80) u108 108),Z1948,Z3430,(R (R Z5728 u39 39) u103 103)⟩,⟨(R u29 Z1044 29),(R u45 Z2312 45),Z3855,Z6809⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6844,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,(R Z1173 u24 24),(R u109 Z2362 109),Z4914⟩,⟨⟨Z247,(R Z7539 u108 108),Z247,Z247⟩,Z1442,(R u113 Z2613 113),(R (R Z5155 u62 62) u126 126)⟩,⟨⟨Z532,(R Z7776 u108 108),Z532,Z532⟩,(R Z1759 u97 97),(R u124 Z3035 124),(R (R Z5540 u62 62) u126 126)⟩,⟨(R Z771 u80 80),(R Z2077 u103 103),Z3594,(R (R Z5809 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z6868 u108 108) u128 128),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u93 Z1281 93),Z2435,(R (R Z4983 u39 39) u103 103)⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z7580,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,(R u93 Z1487 93),(R u113 Z2720 113),(R (R Z5227 u39 39) u103 103)⟩,⟨Z557,Z1819,Z3235,Z5612⟩,⟨(R u20 Z894 20),(R Z2186 u108 108),Z3708,(R (R Z5858 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z7130 u108 108),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1356,(R u113 Z2507 113),(R (R (R (R Z5034 u39 39) u62 62) u103 103) u126 126)⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z7623,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,(R Z1552 u126 126),Z2842,(R (R Z5286 u39 39) u103 103)⟩,⟨Z581,Z1854,Z3335,(R (R Z5683 u39 39) u103 103)⟩,⟨(R (R Z986 u81 81) u84 84),Z2244,Z3767,Z6775⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z7500 u128 128),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1396,(R u113 Z2556 113),Z5068⟩,⟨⟨Z497,(R Z7731 u128 128),Z497,Z497⟩,(R u93 Z1592 93),(R Z2970 u60 60),(R (R Z5462 u62 62) u126 126)⟩,⟨(R u45 (R u29 Z638 29) 45),Z1972,Z3493,(R (R Z5741 u62 62) u126 126)⟩,⟨(R u93 Z1082 93),(R u109 Z2318 109),Z3866,Z6813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z6849 u108 108),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u88 Z1181 88),(R u45 Z2383 45),Z4926⟩,⟨⟨(R u72 Z277 72),Z7543,(R u72 Z277 72),(R u72 Z277 72)⟩,(R u124 Z1449 124),(R u113 Z2617 113),(R (R Z5165 u39 39) u103 103)⟩,⟨⟨Z539,Z7783,Z539,Z539⟩,(R Z1763 u97 97),(R u124 Z3082 124),(R (R Z5557 u62 62) u126 126)⟩,⟨Z776,(R u109 Z2121 109),Z3615,(R (R (R (R Z5821 u39 39) u62 62) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6877 u128 128),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1307,Z2456,Z5007⟩,⟨⟨(R u72 Z328 72),(R Z7587 u128 128),(R u72 Z328 72),(R u72 Z328 72)⟩,Z1500,(R Z2786 u126 126),(R (R Z5245 u62 62) u126 126)⟩,⟨Z562,Z1823,(R Z3260 u128 128),(R (R Z5628 u39 39) u103 103)⟩,⟨Z927,Z2198,Z3724,(R (R Z5871 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z7311,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1368,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z5045 u62 62) u126 126)⟩,⟨⟨(R u65 Z434 65),Z7692,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u29 Z1557 29),(R Z2865 u24 24),(R (R Z5296 u62 62) u126 126)⟩,⟨Z585,(R Z1869 u108 108),Z3355,Z5693⟩,⟨(R u20 Z993 20),Z2255,Z3826,Z6797⟩⟩,⟨⟨⟨(R u72 Z178 72),Z7516,(R u72 Z178 72),(R u72 Z178 72)⟩,Z1408,(R u49 Z2578 49),Z5097⟩,⟨⟨Z501,Z7737,Z501,Z501⟩,(R u16 Z1616 16),(R Z2997 u126 126),(R (R Z5484 u39 39) u103 103)⟩,⟨(R u109 (R u93 Z664 93) 109),Z1976,Z3505,(R (R Z5759 u62 62) u126 126)⟩,⟨(R Z1116 u24 24),(R u109 Z2323 109),Z3881,Z6830⟩⟩⟩,⟨⟨⟨⟨Z35,Z6853,Z35,Z35⟩,(R u88 (R u72 Z1230 72) 88),(R u45 Z2395 45),Z4933⟩,⟨⟨(R u72 Z286 72),(R Z7547 u108 108),(R u72 Z286 72),(R u72 Z286 72)⟩,(R u124 Z1458 124),(R u124 Z2662 124),(R (R Z5171 u39 39) u103 103)⟩,⟨⟨Z544,Z7808,Z544,Z544⟩,(R Z1789 u33 33),(R u124 (R Z3102 u108 108) 124),(R (R Z5565 u39 39) u103 103)⟩,⟨(R u16 Z783 16),Z2150,Z3633,(R (R Z5827 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6952 u108 108),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1343,(R (R Z2485 u80 80) u128 128),Z5014⟩,⟨⟨(R u72 Z334 72),(R Z7598 u108 108),(R u72 Z334 72),(R u72 Z334 72)⟩,(R u29 Z1505 29),Z2815,(R (R Z5260 u39 39) u103 103)⟩,⟨Z568,Z1829,Z3273,(R (R Z5645 u62 62) u126 126)⟩,⟨(R Z934 u81 81),Z2233,Z3732,Z6407⟩⟩,⟨⟨⟨(R u65 Z118 65),Z7318,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1381,(R u49 Z2525 49),(R (R Z5056 u62 62) u126 126)⟩,⟨⟨Z478,Z7707,Z478,Z478⟩,(R u29 Z1567 29),(R u88 Z2873 88),(R (R Z5308 u62 62) u126 126)⟩,⟨Z605,Z1924,Z3385,(R (R Z5707 u62 62) u126 126)⟩,⟨(R u20 Z1003 20),(R Z2266 u60 60),Z3847,Z6801⟩⟩,⟨⟨⟨(R Z191 u84 84),Z7522,(R Z191 u84 84),(R Z191 u84 84)⟩,Z1413,(R u49 Z2589 49),(R (R Z5113 u62 62) u126 126)⟩,⟨⟨Z506,(R Z7748 u108 108),Z506,Z506⟩,(R (R Z1655 u80 80) u128 128),(R Z3020 u60 60),(R (R Z5497 u62 62) u126 126)⟩,⟨Z714,Z2044,Z3564,(R (R Z5781 u62 62) u126 126)⟩,⟨(R u88 Z1135 88),(R u45 Z2330 45),Z3885,Z6834⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z6841 u108 108),(R u1 Z4 1),(R u1 Z4 1)⟩,(R Z1170 u24 24),(R u109 Z2357 109),Z4911⟩,⟨⟨(R u65 Z232 65),Z7531,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u20 Z1421 20),(R u113 Z2604 113),Z5141⟩,⟨⟨Z522,Z7755,Z522,Z522⟩,(R Z1737 u33 33),(R u124 Z3031 124),(R (R Z5524 u39 39) u103 103)⟩,⟨Z724,(R u72 Z2074 72),Z3589,(R (R Z5795 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6863 u108 108),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u88 (R u72 Z1247 72) 88),(R u109 Z2420 109),(R (R Z4971 u39 39) u103 103)⟩,⟨⟨Z291,Z7553,Z291,Z291⟩,(R u93 Z1484 93),(R u49 Z2682 49),(R (R Z5214 u39 39) u103 103)⟩,⟨⟨Z550,(R (R Z7826 u108 108) u128 128),Z550,Z550⟩,(R Z1815 u97 97),Z3211,(R (R Z5590 u39 39) u103 103)⟩,⟨(R u16 Z793 16),(R Z2183 u108 108),Z3647,(R (R Z5845 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z7015 u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,Z1353,(R u49 Z2496 49),(R (R Z5027 u62 62) u126 126)⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z7618,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,(R u93 Z1531 93),(R Z2837 u103 103),Z5271⟩,⟨(R u16 Z576 16),Z1838,Z3326,(R (R Z5670 u62 62) u126 126)⟩,⟨(R (R Z983 u81 81) u84 84),(R Z2239 u108 108),Z3762,Z6753⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z7494 u108 108),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1391,(R u113 Z2552 113),Z5062⟩,⟨⟨Z491,Z7718,Z491,Z491⟩,(R u93 Z1583 93),(R (R Z2967 u60 60) u62 62),Z5445⟩,⟨(R (R Z617 u80 80) u108 108),Z1967,Z3452,(R (R (R (R Z5730 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R u93 Z1070 93),(R u109 Z2313 109),Z3856,Z6810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6845,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u88 Z1175 88),(R u109 Z2364 109),Z4916⟩,⟨⟨Z266,Z7540,Z266,Z266⟩,(R u124 Z1443 124),(R u113 Z2614 113),(R (R Z5157 u39 39) u103 103)⟩,⟨⟨Z534,(R Z7777 u108 108),Z534,Z534⟩,(R Z1760 u97 97),Z3044,Z5541⟩,⟨(R Z772 u80 80),(R u45 Z2084 45),Z3596,(R (R Z5812 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6869,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u93 Z1286 93),(R u16 Z2453 16),(R (R Z4989 u62 62) u126 126)⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z7581 u108 108),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,(R u93 Z1489 93),Z2750,Z5229⟩,⟨Z559,Z1820,Z3237,(R (R Z5615 u62 62) u126 126)⟩,⟨Z900,(R Z2188 u108 108),Z3719,(R (R Z5862 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z7207,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1357,(R u113 Z2511 113),(R (R Z5035 u39 39) u103 103)⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z7688,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,Z1553,Z2845,(R (R Z5288 u39 39) u103 103)⟩,⟨(R u16 Z582 16),Z1860,Z3339,(R (R (R (R Z5685 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R Z988 u81 81),Z2247,Z3799,Z6793⟩⟩,⟨⟨⟨(R u72 Z172 72),Z7512,(R u72 Z172 72),(R u72 Z172 72)⟩,Z1402,(R u113 Z2557 113),Z5069⟩,⟨⟨Z498,(R Z7734 u108 108),Z498,Z498⟩,(R u93 Z1593 93),(R (R Z2972 u60 60) u62 62),(R (R Z5471 u62 62) u126 126)⟩,⟨(R u109 (R u93 Z654 93) 109),Z1973,Z3495,(R (R Z5745 u62 62) u126 126)⟩,⟨(R Z1091 u81 81),(R u109 Z2319 109),Z3868,Z6814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6850,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,(R u45 Z2385 45),(R (R Z4929 u39 39) u103 103)⟩,⟨⟨Z281,Z7544,Z281,Z281⟩,Z1451,Z2628,(R (R Z5166 u39 39) u103 103)⟩,⟨⟨Z541,(R Z7798 u108 108),Z541,Z541⟩,Z1765,(R u124 Z3087 124),(R (R Z5559 u39 39) u103 103)⟩,⟨(R u16 Z778 16),(R u109 Z2122 109),Z3619,(R (R Z5822 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6882 u128 128),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1322,(R (R Z2482 u108 108) u128 128),Z5008⟩,⟨⟨(R u72 Z329 72),(R Z7590 u108 108),(R u72 Z329 72),(R u72 Z329 72)⟩,(R u29 Z1501 29),Z2787,(R (R Z5256 u62 62) u126 126)⟩,⟨Z563,Z1826,(R Z3261 u128 128),(R (R (R (R Z5630 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R (R Z930 u81 81) u84 84),Z2199,Z3725,Z6370⟩⟩,⟨⟨⟨(R u65 Z115 65),Z7312,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1369,Z2522,Z5047⟩,⟨⟨(R u65 Z446 65),(R Z7696 u128 128),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u29 Z1564 29),Z2867,Z5299⟩,⟨Z593,(R Z1870 u108 108),Z3359,(R (R Z5696 u62 62) u126 126)⟩,⟨(R u20 Z997 20),Z2257,Z3829,Z6798⟩⟩,⟨⟨⟨(R u72 Z180 72),Z7517,(R u72 Z180 72),(R u72 Z180 72)⟩,Z1409,(R u49 Z2579 49),Z5098⟩,⟨⟨Z502,(R Z7740 u128 128),Z502,Z502⟩,(R u16 Z1625 16),Z2999,(R (R (R (R Z5486 u39 39) u62 62) u103 103) u126 126)⟩,⟨Z671,Z2030,Z3527,(R (R (R (R Z5766 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R Z1117 u24 24),(R u109 Z2324 109),Z3882,Z6831⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6855 u128 128),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u88 (R u72 Z1235 72) 88),(R u45 Z2398 45),(R (R Z4935 u62 62) u126 126)⟩,⟨⟨(R u72 Z287 72),(R Z7548 u108 108),(R u72 Z287 72),(R u72 Z287 72)⟩,(R Z1460 u84 84),(R u124 Z2665 124),(R (R Z5176 u62 62) u126 126)⟩,⟨⟨Z545,(R Z7811 u128 128),Z545,Z545⟩,(R (R Z1791 u33 33) u39 39),(R (R u124 (R Z3103 u108 108) 124) u128 128),(R (R Z5570 u62 62) u126 126)⟩,⟨(R u16 Z784 16),Z2151,Z3639,(R (R (R (R Z5830 u39 39) u62 62) u103 103) u126 126)⟩⟩,⟨⟨⟨Z87,Z6982,Z87,Z87⟩,Z1344,(R (R (R Z2486 u80 80) u108 108) u128 128),Z5015⟩,⟨⟨(R Z352 u103 103),(R Z7605 u108 108),(R Z352 u103 103),(R Z352 u103 103)⟩,(R u29 Z1506 29),Z2818,Z5261⟩,⟨Z569,Z1832,Z3274,(R (R Z5648 u62 62) u126 126)⟩,⟨(R u20 Z941 20),Z2235,Z3733,(R Z6724 u108 108)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z7358,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1382,(R u49 Z2527 49),Z5058⟩,⟨⟨Z479,Z7709,Z479,Z479⟩,(R u29 Z1568 29),(R u88 Z2879 88),(R (R Z5312 u62 62) u126 126)⟩,⟨(R Z612 u80 80),Z1934,Z3386,(R (R Z5717 u39 39) u103 103)⟩,⟨(R u20 Z1004 20),(R Z2267 u60 60),Z3848,(R Z6805 u128 128)⟩⟩,⟨⟨⟨Z194,Z7523,Z194,Z194⟩,Z1414,(R u49 Z2590 49),(R (R Z5119 u39 39) u103 103)⟩,⟨⟨Z507,(R Z7749 u108 108),Z507,Z507⟩,Z1723,(R Z3022 u60 60),(R (R Z5501 u62 62) u126 126)⟩,⟨(R Z718 u80 80),Z2047,Z3574,(R (R Z5784 u62 62) u126 126)⟩,⟨Z1146,(R u45 Z2331 45),Z3886,Z6835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z6842,(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1171 u24 24),(R u109 Z2359 109),Z4912⟩,⟨⟨(R u65 Z233 65),(R Z7532 u108 108),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u20 Z1424 20),(R u113 Z2605 113),Z5143⟩,⟨⟨Z528,(R Z7762 u128 128),Z528,Z528⟩,Z1751,(R u124 Z3032 124),(R (R Z5530 u62 62) u126 126)⟩,⟨(R u16 Z729 16),(R u72 Z2075 72),Z3591,(R (R Z5800 u62 62) u126 126)⟩⟩,⟨⟨⟨Z61,(R Z6864 u108 108),Z61,Z61⟩,(R u88 (R Z1249 u84 84) 88),(R u109 Z2421 109),Z4978⟩,⟨⟨Z300,(R Z7556 u128 128),Z300,Z300⟩,(R u93 Z1485 93),(R u113 Z2708 113),Z5217⟩,⟨⟨Z551,(R Z7847 u128 128),Z551,Z551⟩,(R (R Z1817 u97 97) u103 103),Z3216,(R (R Z5600 u39 39) u103 103)⟩,⟨(R u16 Z796 16),(R Z2184 u108 108),Z3649,(R (R Z5848 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z7027,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1354,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z5030 u39 39) u103 103)⟩,⟨⟨(R u72 Z392 72),Z7619,(R u72 Z392 72),(R u72 Z392 72)⟩,(R u93 Z1532 93),(R Z2838 u103 103),(R (R Z5277 u39 39) u103 103)⟩,⟨(R u16 Z577 16),Z1847,Z3333,(R (R Z5678 u62 62) u126 126)⟩,⟨(R (R Z984 u81 81) u84 84),(R Z2240 u108 108),Z3763,(R Z6757 u108 108)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z7495,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1394,(R u113 Z2554 113),(R (R Z5065 u39 39) u103 103)⟩,⟨⟨Z492,(R Z7722 u128 128),Z492,Z492⟩,(R u93 Z1590 93),(R (R Z2968 u60 60) u62 62),(R (R Z5446 u39 39) u103 103)⟩,⟨(R u45 (R u29 Z628 29) 45),Z1969,Z3463,(R (R Z5731 u39 39) u103 103)⟩,⟨(R u93 Z1076 93),(R u109 Z2314 109),Z3857,(R Z6811 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z6847 u128 128),(R u65 Z20 65),(R u65 Z20 65)⟩,(R u88 Z1179 88),(R Z2381 u126 126),(R (R Z4919 u62 62) u126 126)⟩,⟨⟨Z267,Z7541,Z267,Z267⟩,Z1445,(R u113 Z2615 113),Z5161⟩,⟨⟨Z536,(R (R Z7781 u108 108) u128 128),Z536,Z536⟩,(R Z1761 u97 97),Z3051,(R (R Z5549 u62 62) u126 126)⟩,⟨(R Z773 u80 80),(R u109 Z2110 109),Z3613,(R (R Z5816 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6870,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1292 93),(R u16 Z2454 16),(R (R Z5000 u62 62) u126 126)⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z7582,(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,(R u93 Z1490 93),(R Z2782 u126 126),(R (R Z5233 u62 62) u126 126)⟩,⟨Z560,Z1821,(R Z3258 u128 128),(R (R Z5623 u62 62) u126 126)⟩,⟨(R Z908 u17 17),Z2189,Z3721,(R (R Z5864 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z7241 u108 108),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1359,(R u113 Z2512 113),Z5037⟩,⟨⟨Z406,Z7689,Z406,Z406⟩,(R u29 Z1554 29),Z2854,(R (R (R (R Z5290 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R u16 Z583 16),(R Z1865 u108 108),Z3351,(R (R Z5686 u39 39) u103 103)⟩,⟨(R u20 Z991 20),Z2249,Z3823,Z6795⟩⟩,⟨⟨⟨(R u72 Z174 72),Z7514,(R u72 Z174 72),(R u72 Z174 72)⟩,Z1406,(R u113 Z2558 113),(R (R Z5071 u62 62) u126 126)⟩,⟨⟨Z499,Z7735,Z499,Z499⟩,(R u93 Z1594 93),(R u124 Z2987 124),(R (R Z5481 u39 39) u103 103)⟩,⟨(R u109 (R u93 Z660 93) 109),Z1974,Z3501,(R (R Z5748 u62 62) u126 126)⟩,⟨Z1095,(R u109 Z2320 109),Z3875,(R Z6817 u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6851,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1193,(R u45 Z2386 45),Z4931⟩,⟨⟨(R u72 Z284 72),(R Z7545 u128 128),(R u72 Z284 72),(R u72 Z284 72)⟩,(R u124 Z1452 124),(R u20 Z2647 20),(R (R Z5168 u39 39) u103 103)⟩,⟨⟨Z542,(R Z7799 u108 108),Z542,Z542⟩,(R (R Z1786 u33 33) u39 39),(R u124 Z3093 124),(R (R Z5560 u39 39) u103 103)⟩,⟨(R u16 Z780 16),(R Z2133 u97 97),Z3620,(R (R Z5824 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6930,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1323,(R (R Z2483 u80 80) u108 108),(R (R Z5010 u62 62) u126 126)⟩,⟨⟨(R u72 Z331 72),Z7592,(R u72 Z331 72),(R u72 Z331 72)⟩,(R u29 Z1502 29),Z2796,Z5257⟩,⟨Z564,Z1827,Z3263,(R (R Z5631 u39 39) u103 103)⟩,⟨(R (R Z931 u81 81) u84 84),Z2209,Z3726,Z6372⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z7313 u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1370,(R u49 Z2523 49),(R (R Z5049 u62 62) u126 126)⟩,⟨⟨Z455,(R Z7698 u108 108),Z455,Z455⟩,(R u29 Z1565 29),(R u88 Z2870 88),(R (R Z5301 u62 62) u126 126)⟩,⟨Z594,(R u109 Z1906 109),Z3382,(R (R Z5700 u62 62) u126 126)⟩,⟨(R u20 Z998 20),Z2260,Z3830,(R Z6799 u108 108)⟩⟩,⟨⟨⟨Z182,Z7519,Z182,Z182⟩,Z1410,(R u49 Z2586 49),(R (R Z5100 u62 62) u126 126)⟩,⟨⟨Z503,Z7744,Z503,Z503⟩,(R Z1628 u24 24),Z3012,(R (R Z5487 u39 39) u103 103)⟩,⟨(R u16 Z682 16),Z2041,Z3528,(R (R Z5772 u62 62) u126 126)⟩,⟨(R u88 Z1124 88),(R u109 Z2328 109),Z3883,(R Z6832 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z6856 u108 108),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u88 (R u72 Z1237 72) 88),(R u109 Z2409 109),(R (R Z4958 u39 39) u103 103)⟩,⟨⟨(R u72 Z288 72),(R Z7550 u108 108),(R u72 Z288 72),(R u72 Z288 72)⟩,(R u29 Z1474 29),(R u124 Z2668 124),(R (R Z5181 u62 62) u126 126)⟩,⟨⟨Z546,(R Z7816 u128 128),Z546,Z546⟩,(R (R Z1812 u97 97) u103 103),(R (R u124 (R Z3104 u108 108) 124) u128 128),(R (R Z5575 u62 62) u126 126)⟩,⟨(R u16 Z787 16),Z2152,Z3642,(R (R (R (R Z5833 u39 39) u62 62) u103 103) u126 126)⟩⟩,⟨⟨⟨Z88,Z6984,Z88,Z88⟩,Z1348,(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z5019 u62 62) u126 126)⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R Z7612 u108 108),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,(R u29 Z1508 29),Z2822,Z5263⟩,⟨(R u16 Z572 16),Z1833,Z3284,(R (R Z5652 u62 62) u126 126)⟩,⟨(R u20 Z944 20),(R Z2236 u108 108),Z3756,(R Z6730 u128 128)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z7391 u128 128),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1383,(R u49 Z2530 49),Z5059⟩,⟨⟨Z486,(R Z7711 u128 128),Z486,Z486⟩,(R u29 Z1569 29),(R u49 Z2895 49),(R (R Z5429 u62 62) u126 126)⟩,⟨(R (R Z613 u80 80) u108 108),Z1940,Z3422,(R (R Z5726 u39 39) u103 103)⟩,⟨(R u20 Z1005 20),(R Z2268 u60 60),Z3852,Z6807⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z7524 u108 108),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u20 Z1415 20),(R u49 Z2591 49),(R (R Z5125 u62 62) u126 126)⟩,⟨⟨Z509,(R Z7750 u108 108),Z509,Z509⟩,Z1730,(R Z3023 u60 60),(R (R Z5504 u62 62) u126 126)⟩,⟨(R Z719 u80 80),(R u72 Z2069 72),Z3575,(R (R Z5788 u62 62) u126 126)⟩,⟨Z1148,(R u45 Z2333 45),Z4904,Z6836⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z6843,(R u1 Z12 1),(R u1 Z12 1)⟩,(R Z1172 u24 24),(R u109 Z2360 109),(R (R Z4913 u39 39) u103 103)⟩,⟨⟨Z244,Z7537,Z244,Z244⟩,(R u20 Z1427 20),(R u113 Z2612 113),(R (R Z5146 u62 62) u126 126)⟩,⟨⟨Z531,(R Z7775 u128 128),Z531,Z531⟩,Z1756,(R u124 Z3033 124),(R (R Z5534 u39 39) u103 103)⟩,⟨Z750,(R u72 Z2076 72),Z3593,(R (R Z5805 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6865 u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u29 Z1255 29),(R u109 Z2424 109),Z4981⟩,⟨⟨(R Z321 u8 8),(R Z7565 u128 128),(R Z321 u8 8),(R Z321 u8 8)⟩,(R u93 Z1486 93),(R u113 Z2719 113),(R (R Z5220 u62 62) u126 126)⟩,⟨Z555,Z1818,Z3234,(R (R Z5606 u62 62) u126 126)⟩,⟨(R u16 (R Z798 u8 8) 16),(R Z2185 u108 108),Z3677,(R (R Z5852 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z7087,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1355,(R u113 Z2506 113),(R (R Z5032 u39 39) u103 103)⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z7622 u128 128),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,(R u93 Z1534 93),Z2840,(R (R Z5283 u62 62) u126 126)⟩,⟨(R u16 Z578 16),Z1848,Z3334,(R (R Z5680 u39 39) u103 103)⟩,⟨(R (R Z985 u81 81) u84 84),Z2243,Z3764,Z6768⟩⟩,⟨⟨⟨(R u20 Z161 20),Z7496,(R u20 Z161 20),(R u20 Z161 20)⟩,Z1395,(R u113 Z2555 113),Z5066⟩,⟨⟨Z496,(R Z7726 u128 128),Z496,Z496⟩,(R u93 Z1591 93),(R (R Z2969 u60 60) u62 62),(R (R Z5452 u62 62) u126 126)⟩,⟨(R u45 (R u29 Z634 29) 45),Z1971,Z3470,(R (R Z5736 u62 62) u126 126)⟩,⟨(R u93 Z1077 93),(R u109 Z2315 109),Z3861,Z6812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6848,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u88 Z1180 88),Z2382,Z4922⟩,⟨⟨(R u72 Z275 72),Z7542,(R u72 Z275 72),(R u72 Z275 72)⟩,(R u124 Z1446 124),(R u113 Z2616 113),(R (R Z5163 u62 62) u126 126)⟩,⟨⟨Z537,Z7782,Z537,Z537⟩,(R Z1762 u97 97),(R u124 Z3080 124),(R (R Z5551 u39 39) u103 103)⟩,⟨(R Z774 u80 80),(R u109 Z2116 109),Z3614,(R (R Z5819 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6873 u128 128),(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1304 u81 81),(R u16 Z2455 16),(R (R Z5004 u39 39) u103 103)⟩,⟨⟨(R Z326 u39 39),Z7583,(R Z326 u39 39),(R Z326 u39 39)⟩,(R u93 Z1499 93),(R Z2784 u126 126),(R (R Z5239 u39 39) u103 103)⟩,⟨Z561,Z1822,(R Z3259 u128 128),(R (R Z5626 u39 39) u103 103)⟩,⟨Z926,Z2197,Z3722,(R (R Z5868 u62 62) u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z7253,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1360,(R u113 Z2515 113),(R (R Z5040 u62 62) u126 126)⟩,⟨⟨(R u1 Z408 1),(R Z7690 u108 108),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u29 Z1555 29),(R Z2864 u24 24),(R (R Z5291 u39 39) u103 103)⟩,⟨(R u16 Z584 16),(R Z1866 u108 108),Z3352,(R (R Z5691 u62 62) u126 126)⟩,⟨(R u20 Z992 20),Z2253,Z3825,Z6796⟩⟩,⟨⟨⟨Z176,(R Z7515 u108 108),Z176,Z176⟩,Z1407,Z2575,(R (R Z5094 u39 39) u103 103)⟩,⟨⟨Z500,Z7736,Z500,Z500⟩,(R u93 Z1595 93),(R u124 Z2988 124),(R (R Z5482 u39 39) u103 103)⟩,⟨(R u109 (R u93 Z663 93) 109),Z1975,Z3503,(R (R Z5752 u62 62) u126 126)⟩,⟨Z1114,(R u109 Z2322 109),Z3880,Z6829⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z6852,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,Z1200,(R u45 Z2394 45),Z4932⟩,⟨⟨(R u72 Z285 72),(R Z7546 u108 108),(R u72 Z285 72),(R u72 Z285 72)⟩,(R u124 Z1455 124),(R Z2649 u60 60),(R (R (R (R Z5170 u39 39) u62 62) u103 103) u126 126)⟩,⟨⟨Z543,(R (R Z7802 u108 108) u128 128),Z543,Z543⟩,(R (R Z1788 u33 33) u39 39),(R (R u124 (R Z3101 u108 108) 124) u128 128),(R (R (R (R Z5564 u39 39) u62 62) u103 103) u126 126)⟩,⟨(R u16 Z781 16),Z2136,Z3632,(R (R (R (R Z5826 u39 39) u62 62) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6951,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1328,(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z5013 u39 39) u103 103)⟩,⟨⟨(R u72 Z332 72),Z7593,(R u72 Z332 72),(R u72 Z332 72)⟩,(R u29 Z1503 29),Z2809,Z5259⟩,⟨Z565,Z1828,Z3272,(R (R Z5636 u62 62) u126 126)⟩,⟨(R (R Z932 u81 81) u84 84),Z2212,Z3730,Z6383⟩⟩,⟨⟨⟨(R u65 Z117 65),Z7315,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1380,(R u49 Z2524 49),(R (R Z5052 u62 62) u126 126)⟩,⟨⟨Z459,(R Z7705 u108 108),Z459,Z459⟩,(R u29 Z1566 29),Z2872,Z5302⟩,⟨Z599,(R (R Z1920 u97 97) u103 103),Z3384,(R (R Z5703 u62 62) u126 126)⟩,⟨(R u20 Z999 20),(R Z2263 u60 60),Z3843,Z6800⟩⟩,⟨⟨⟨(R u72 Z185 72),(R Z7521 u128 128),(R u72 Z185 72),(R u72 Z185 72)⟩,Z1411,(R u49 Z2587 49),(R (R Z5107 u39 39) u103 103)⟩,⟨⟨Z504,(R Z7747 u128 128),Z504,Z504⟩,(R u88 Z1637 88),Z3018,(R (R Z5492 u62 62) u126 126)⟩,⟨Z696,Z2042,Z3540,(R (R Z5777 u62 62) u126 126)⟩,⟨(R u88 Z1132 88),Z2329,Z3884,Z6833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6859,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u88 (R u72 Z1241 72) 88),(R u109 Z2411 109),Z4961⟩,⟨⟨(R u72 Z289 72),(R (R Z7551 u108 108) u128 128),(R u72 Z289 72),(R u72 Z289 72)⟩,(R u29 Z1477 29),(R u124 Z2671 124),(R (R Z5188 u62 62) u126 126)⟩,⟨⟨Z547,(R Z7818 u108 108),Z547,Z547⟩,(R (R Z1813 u97 97) u103 103),(R u45 (R u29 Z3121 29) 45),(R (R Z5582 u62 62) u126 126)⟩,⟨(R u16 Z789 16),Z2158,Z3644,(R (R (R (R Z5837 u39 39) u62 62) u103 103) u126 126)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6985 u108 108),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1349,(R u49 Z2490 49),(R (R Z5021 u39 39) u103 103)⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z7613 u108 108),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,(R u93 Z1527 93),(R Z2834 u103 103),Z5264⟩,⟨Z574,Z1834,Z3319,(R (R Z5655 u39 39) u103 103)⟩,⟨(R Z962 u17 17),(R Z2237 u108 108),Z3758,Z6739⟩⟩,⟨⟨⟨(R u65 Z127 65),Z7490,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1386,(R u113 Z2549 113),Z5060⟩,⟨⟨Z488,(R Z7713 u108 108),Z488,Z488⟩,(R u93 Z1580 93),(R u113 Z2921 113),(R (R Z5435 u39 39) u103 103)⟩,⟨(R Z615 u108 108),Z1943,Z3427,(R (R Z5727 u39 39) u103 103)⟩,⟨(R u20 Z1009 20),(R u45 Z2303 45),Z3854,Z6808⟩⟩,⟨⟨⟨(R u65 Z221 65),Z7526,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1416,(R u113 Z2602 113),(R (R Z5136 u62 62) u126 126)⟩,⟨⟨Z510,(R (R Z7753 u108 108) u128 128),Z510,Z510⟩,(R Z1735 u33 33),(R Z3024 u60 60),(R (R Z5508 u62 62) u126 126)⟩,⟨(R Z720 u80 80),(R u72 Z2071 72),Z3577,(R (R Z5792 u39 39) u103 103)⟩,⟨Z1167,(R u45 Z2334 45),Z4906,(R Z6838 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14972 ok14972)
