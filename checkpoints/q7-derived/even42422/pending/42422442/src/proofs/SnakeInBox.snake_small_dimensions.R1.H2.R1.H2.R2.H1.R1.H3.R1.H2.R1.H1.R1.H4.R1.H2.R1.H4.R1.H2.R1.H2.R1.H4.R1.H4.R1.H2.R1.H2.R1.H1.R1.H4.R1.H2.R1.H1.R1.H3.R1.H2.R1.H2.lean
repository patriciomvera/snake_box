import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s13523 : Store4 := (node (node (node (node (node (lf 1106053) (lf 35737953558569) (lf 16577880247) (lf 7527082315773431414812)) (node (lf 3154255887) (lf 1441187619047702584) (lf 3375425) (lf 7822284274044454305838)) (node (lf 103364630315148) (lf 134704470204565) (lf 918823944650850332) (lf 101165136543766)) (node (lf 11142328850567594852366) (lf 15906709733) (lf 8264961079325340647440) (lf 11142328850567594852366))) (node (node (lf 11074117765) (lf 12416622745) (lf 16376496316) (lf 6641611585233067819048)) (node (lf 12013707411) (lf 8412670172895966150788) (lf 3473755) (lf 8265096207105371308084)) (node (lf 99517413531813) (lf 6510272585) (lf 1008913530458210348) (lf 114362363281476)) (node (lf 12953428137) (lf 1908841) (lf 8264843990133075312664) (lf 12953428137))) (node (node (lf 110511187435657) (lf 1548349) (lf 3375389) (lf 8264925065921484406828)) (node (lf 7822230218758660702340) (lf 100344827939109294114947084) (lf 734172510832263184) (lf 7822338331533634011208)) (node (lf 22542605918217) (lf 6241820749) (lf 918839888039215168) (lf 22542605918217)) (node (lf 1482805) (lf 1067481769849749676) (lf 8264925054926368129048) (lf 1482805))) (node (node (lf 112710479093899) (lf 1548445) (lf 3506477) (lf 7896125292435443646508)) (node (lf 31337759301653) (lf 663569) (lf 878287699444989976) (lf 1146892)) (node (lf 11068316684945203691532) (lf 15101296848) (lf 6641512492847125954576) (lf 11068316684945203691532)) (node (lf 65424633159703) (lf 2007283) (lf 8265105198911463276568) (lf 65424633159703)))) (node (node (node (lf 1597573) (lf 35737953542169) (lf 16577781975) (lf 7822239228152575868956)) (node (lf 95667176464522) (lf 175926223011896) (lf 3506497) (lf 7896125293534955274286)) (node (lf 990895282651824268) (lf 1098995421161226388) (lf 1008895937198424092) (lf 114360215797796)) (node (lf 12819226791) (lf 15906676901) (lf 7822338300747308433424) (lf 12819226791))) (node (node (lf 1105927) (lf 7084382990303170461848) (lf 16510730462) (lf 7896071247040891846696)) (node (lf 46731190542357) (lf 8486466154191170060422) (lf 3490145) (lf 8265006136212335362102)) (node (lf 8412526037914533249156) (lf 761931) (lf 963865988708352046) (lf 127557308317776)) (node (lf 105564794618024) (lf 16040960235) (lf 6420241640352802766872) (lf 105564794618024))) (node (node (lf 7379454317793767399556) (lf 4094074925) (lf 3522845) (lf 7822230229749414133804)) (node (lf 3691192343) (lf 8707854109071898132620) (lf 810737552788455440) (lf 8265105227498765598796)) (node (lf 31338833158153) (lf 14832804045) (lf 1008913531800387648) (lf 31338833158153)) (node (lf 64325255864341) (lf 16040911023) (lf 7084369463003828371480) (lf 64325255864341))) (node (node (lf 112711552868493) (lf 532543) (lf 3457327) (lf 8265105209906579554348)) (node (lf 3825410069) (lf 6510223433) (lf 878301993096364056) (lf 101164599672846)) (node (lf 11068532865973856010252) (lf 1876163) (lf 7895963147455695224848) (lf 11068532865973856010252)) (node (lf 135802505339063) (lf 2007269) (lf 7084324429206577840156) (lf 135802505339063)))) (node (node (node (lf 1597575) (lf 106115288719513) (lf 16510779624) (lf 7896071240443822080028)) (node (lf 9346855575561) (lf 1630403) (lf 3391821) (lf 8265105211006091182126)) (node (lf 319523) (lf 122609976533143) (lf 963877533915988008) (lf 114360350015526)) (node (lf 131403384971431) (lf 7986798631) (lf 8265096187314162008080) (lf 131403384971431))) (node (node (lf 11208302727) (lf 417835) (lf 135255903944894) (lf 7896161319033439420456)) (node (lf 86321931657349) (lf 128106595147913) (lf 3457393) (lf 7527172407557188288576)) (node (lf 100617059377319) (lf 1810635) (lf 878307492533633076) (lf 1949806)) (node (lf 105564660367504) (lf 7315497005) (lf 7895981166252251250712) (lf 105564660367504))) (node (node (lf 909820592747806859) (lf 12953559213) (lf 3473695) (lf 7896026213243641315372)) (node (lf 100615582834823) (lf 1504262754050588742) (lf 878307490117713936) (lf 101164197019656)) (node (lf 3154485291) (lf 14832738461) (lf 954875284275494988) (lf 3154485291)) (node (lf 134702322573461) (lf 202317522370640) (lf 7527136356769936703512) (lf 134702322573461))) (node (node (lf 6346382602072256233604) (lf 12953575607) (lf 3391797) (lf 7822230230848925761582)) (node (lf 101165338640520) (lf 1728595) (lf 1008895936929988632) (lf 1163278)) (node (lf 11611185293) (lf 1892547) (lf 7895981161854204739600) (lf 11611185293)) (node (lf 9076653869361651925142) (lf 16443547829) (lf 8264916049926136627228) (lf 9076653869361651925142)))) (node (node (node (lf 1335443) (lf 106115288703129) (lf 16376463544) (lf 8265060165114212745244)) (node (lf 1225023080250834952) (lf 125907840344261) (lf 3359055) (lf 8265006135112823734324)) (node (lf 1466531) (lf 1108007568553853078) (lf 864785697394393132) (lf 114361557975096)) (node (lf 11745468561) (lf 16040911047) (lf 6715317487938654404632) (lf 11745468561))) (node (node (lf 22541666230281) (lf 1548459) (lf 3211529) (lf 7084333445201925619756)) (node (lf 117110136348821) (lf 630859) (lf 3219847) (lf 8265060184905422045248)) (node (lf 8486322021408760414342) (lf 1810525) (lf 963877534855512118) (lf 8486322021408760414342)) (node (lf 12148170899) (lf 15906676941) (lf 7084333434206809341976) (lf 12148170899))) (node (node (lf 42334217707533) (lf 12685058205) (lf 3375405) (lf 7896071249239915102252)) (node (lf 963870386017198226) (lf 663629) (lf 963877532305375248) (lf 6051171644292049518604)) (node (lf 15772016811) (lf 1843297) (lf 1008923975214694486) (lf 15772016811)) (node (lf 9002839869819446395028) (lf 16443662515) (lf 7822338305145354944536) (lf 9002839869819446395028))) (node (node (lf 7527046286980976582788) (lf 1564855) (lf 3424567) (lf 7527091332868290822190)) (node (lf 1279072873654419468) (lf 14430134419) (lf 783715955829489692) (lf 101165002326036)) (node (lf 15906218125) (lf 1925283) (lf 7895990169053459496976) (lf 15906218125)) (node (lf 1515577) (lf 2023543) (lf 7527055294175667142684) (lf 1515577))))) (node (node (node (node (lf 1138821) (lf 35737953558553) (lf 2023655) (lf 8264952078723155656732)) (node (lf 385039) (lf 1441187619047702584) (lf 3408193) (lf 7896071250339426730030)) (node (lf 120956816359564) (lf 1098999269653364932) (lf 954870333855924252) (lf 91270471270436)) (node (lf 11745452199) (lf 15638241445) (lf 7527136352371890192400) (lf 11745452199))) (node (node (lf 13221601413) (lf 12953526441) (lf 16376365244) (lf 8264925063722461151272)) (node (lf 12013723795) (lf 1630279) (lf 3375457) (lf 8265105214304626065460)) (node (lf 125906229469349) (lf 6510272537) (lf 819750800632234030) (lf 1605700)) (node (lf 11611218065) (lf 15638241449) (lf 7822176175558769311768) (lf 11611218065))) (node (node (lf 110512261243017) (lf 4362575925) (lf 3391773) (lf 7084360466799689891884)) (node (lf 7822230220957683957892) (lf 130305886871693) (lf 878294295977984016) (lf 7896125307828606435400)) (node (lf 57727112241189) (lf 6241820701) (lf 954870336271843392) (lf 57727112241189)) (node (lf 29140480991253) (lf 1957999) (lf 7084360455804573614104) (lf 29140480991253))) (node (node (lf 86321394720901) (lf 1564735) (lf 3522861) (lf 8265060173910305767468)) (node (lf 1677910037) (lf 6510223437) (lf 878294296514854936) (lf 82472901722126)) (node (lf 11068532865973856059428) (lf 942183) (lf 8264825971336519286800) (lf 11068532865973856059428)) (node (lf 93694038668630720082395158) (lf 16443662549) (lf 8264898035527627112476) (lf 93694038668630720082395158)))) (node (node (node (lf 1138823) (lf 31339638497305) (lf 16577650871) (lf 8264961085922410414108)) (node (lf 95667176464518) (lf 106115624304824) (lf 3522881) (lf 8265060175009817395246)) (node (lf 19193643030) (lf 1098999269653250196) (lf 1008913529384468508) (lf 130852890460196)) (node (lf 11745419407) (lf 16443547845) (lf 7896125277042280857616) (lf 11745419407))) (node (node (lf 2617368583) (lf 516157) (lf 16510730430) (lf 8265006128515753967656)) (node (lf 46732801155093) (lf 1035945575395639430) (lf 3514795) (lf 7896125297933001785398)) (node (lf 8412526040113556504708) (lf 190221686292554) (lf 1008901984982138926) (lf 1704016)) (node (lf 95669055717520) (lf 15906726059) (lf 6641602569237720039448) (lf 95669055717520))) (node (node (lf 9597722763) (lf 4094074909) (lf 3359007) (lf 7896017206044386557996)) (node (lf 5838675991) (lf 8707854107422429315212) (lf 878300893047848976) (lf 76974940848136)) (node (lf 57728185999369) (lf 1810645) (lf 954873085252239432) (lf 57728185999369)) (node (lf 93089501971846011145191444) (lf 131407344877742) (lf 7527091320773662916632) (lf 93089501971846011145191444))) (node (node (lf 95118293049477) (lf 4228309039) (lf 3506479) (lf 6715425586424339398702)) (node (lf 84122774184073) (lf 6510223377) (lf 878307490654584856) (lf 114358739402766)) (node (lf 11611234445) (lf 1876131) (lf 8264898028930557345808) (lf 11611234445)) (node (lf 101717107859607) (lf 2007253) (lf 7527046286976412385308) (lf 101717107859607)))) (node (node (node (lf 1204363) (lf 12953526455) (lf 135256306679992) (lf 8265006121918684200988)) (node (lf 44531361898509) (lf 1728707) (lf 3457357) (lf 8264961099116549947444)) (node (lf 1351843) (lf 1108007568553951430) (lf 1008898686447255592) (lf 127554489745446)) (node (lf 8781505959233624260750) (lf 16040927463) (lf 8265105194513416765456) (lf 8781505959233624260750))) (node (node (lf 13355786375) (lf 1414164371881738282) (lf 3482023) (lf 8265096200508301541416)) (node (lf 99516339658901) (lf 114912455598217) (lf 3482023) (lf 7822320312737077985344)) (node (lf 6715398561535624495238) (lf 1827027) (lf 954870335466537012) (lf 1998964)) (node (lf 1466419) (lf 15906726093) (lf 8264916047727113371672) (lf 1466419))) (node (node (lf 1155085) (lf 12953559197) (lf 3490079) (lf 8264961094718503436332)) (node (lf 118207768879239) (lf 1504262754050588686) (lf 900827137522073616) (lf 114358336749576)) (node (lf 11745468587) (lf 1810589) (lf 1008918479804039244) (lf 11745468587)) (node (lf 134702591025301) (lf 202317522337872) (lf 7822284261949826400280) (lf 134702591025301))) (node (node (lf 7526974222789667537028) (lf 12953575599) (lf 3424565) (lf 7896017207143898185774)) (node (lf 101165338624136) (lf 5839167571) (lf 1008913529116033048) (lf 8560027918612425900046)) (node (lf 15906218149) (lf 1892515) (lf 8264916043329066860560) (lf 15906218149)) (node (lf 9076626847213796245654) (lf 16443416757) (lf 6641611578635998052380) (lf 9076626847213796245654)))) (node (node (node (lf 1597587) (lf 12953526453) (lf 16443613405) (lf 8265096193911231774748)) (node (lf 9731956873) (lf 8412670172896167502018) (lf 3457359) (lf 7822338320538517733428)) (node (lf 29140078370853) (lf 9076798001593970114710) (lf 878307491996762156) (lf 127555697705016)) (node (lf 12953444521) (lf 16040911015) (lf 7084252369413516525592) (lf 12953444521))) (node (node (lf 79790579942186610048679940) (lf 1564851) (lf 3408145) (lf 7527055302971760164908)) (node (lf 6641530511650192507012) (lf 15772262603) (lf 3416479) (lf 7896161332227578953792)) (node (lf 8486322024707295297670) (lf 6510321749) (lf 1008906383028650038) (lf 8486322024707295297670)) (node (lf 16308936883) (lf 15906676909) (lf 7527055291976643887128) (lf 16308936883))) (node (node (lf 42334217805837) (lf 1548469) (lf 3391789) (lf 8265006130714777223212)) (node (lf 963870386017198214) (lf 5436448785) (lf 1008895936393117712) (lf 90169349013516)) (node (lf 8633859947400709554314) (lf 193520556802128) (lf 1008923977362178134) (lf 8633859947400709554314)) (node (lf 9002857884217955877012) (lf 16577880243) (lf 7896125281440327368728) (lf 9002857884217955877012))) (node (node (lf 1171471) (lf 1564847) (lf 3473719) (lf 7822239238048180518958)) (node (lf 1279072875734867988) (lf 46734814781461) (lf 810737553593761820) (lf 1212436)) (node (lf 8707709974640019669132) (lf 1990851) (lf 8264925050528321617936) (lf 8707709974640019669132)) (node (lf 35737953558581) (lf 1684411689229533238) (lf 7822203199355556839452) (lf 35737953558581))))) (node (node (node (node (lf 1204357) (lf 31339772715033) (lf 2023639) (lf 7084369465202851627036)) (node (lf 783705509597364358) (lf 175926223028284) (lf 3440961) (lf 8265006131814288850990)) (node (lf 120958896808084) (lf 990909030104334484) (lf 963859940924637212) (lf 101166076067876)) (node (lf 11745452175) (lf 16443613413) (lf 7896071233846752313360) (lf 11745452175))) (node (node (lf 11074183301) (lf 12953526425) (lf 15839494332) (lf 8264952085320225423400)) (node (lf 1220629) (lf 118210990497927) (lf 3408225) (lf 7527136373262611120182)) (node (lf 8412526040113757855906) (lf 6510256201) (lf 864786796906020910) (lf 114362497499206)) (node (lf 12953428113) (lf 15638012073) (lf 7895963151853741735960) (lf 12953428113))) (node (node (lf 7379454313395251101828) (lf 4362575917) (lf 3473693) (lf 7379508371979579588652)) (node (lf 7822230220957885309060) (lf 130306155323533) (lf 774708755769425936) (lf 7896161338824648720460)) (node (lf 31338833174537) (lf 6241755165) (lf 963877535526600768) (lf 31338833174537)) (node (lf 64324987412517) (lf 909359) (lf 7527082313574408159256) (lf 64324987412517))) (node (node (lf 95118293082253) (lf 4362592311) (lf 3359023) (lf 7896161321232462676012)) (node (lf 3825410071) (lf 53331750395921) (lf 783715955561054232) (lf 90169483231246)) (node (lf 11068532857727317475340) (lf 1892581) (lf 7895909104260166680592) (lf 11068532857727317475340)) (node (lf 93696104730989123407855638) (lf 16443662517) (lf 6420241642551826022428) (lf 93696104730989123407855638)))) (node (node (node (lf 1204359) (lf 35737953443865) (lf 16577896633) (lf 7527136358968959959068)) (node (lf 95667109314694) (lf 565315) (lf 3547567) (lf 7896161322331974303790)) (node (lf 19193643022) (lf 1761367) (lf 864783498371137576) (lf 1343524)) (node (lf 16040452263) (lf 16443547813) (lf 8265060158517142978576) (lf 16040452263))) (node (node (lf 9597689991) (lf 499755) (lf 16510599358) (lf 7896125290236420390952)) (node (lf 46732801187861) (lf 4899528773) (lf 3539297) (lf 8265060179407863906358)) (node (lf 30239724216359) (lf 1827037) (lf 1008913530592428078) (lf 1900648)) (node (lf 105564794618000) (lf 1071986469458493610) (lf 6715389545532692463640) (lf 105564794618000))) (node (node (lf 11476770955) (lf 4094009373) (lf 3408159) (lf 8264952087519248678956)) (node (lf 5838921751) (lf 5436399631) (lf 819744752043212816) (lf 90169080578056)) (node (lf 101716168335497) (lf 14832803997) (lf 963880284506996808) (lf 101716168335497)) (node (lf 93091568025198314593337364) (lf 7449944145) (lf 7896026202248525037592) (lf 93091568025198314593337364))) (node (node (lf 112710479093893) (lf 516151) (lf 3522863) (lf 7084360467899201519662)) (node (lf 84122707067016) (lf 123159329734800) (lf 954870333587488792) (lf 127552879132686)) (node (lf 130303739125901) (lf 1925351) (lf 6641602564839673528336) (lf 130303739125901)) (node (lf 135802102669479) (lf 2007221) (lf 7822194192156302082076) (lf 135802102669479)))) (node (node (node (lf 1335435) (lf 12416639145) (lf 16510779576) (lf 7822338307344378200092)) (node (lf 1225023080250851340) (lf 97926681115943859833552900) (lf 3490125) (lf 7527136372163099492404)) (node (lf 1368227) (lf 1108007568553951382) (lf 1008913530189774888) (lf 1359910)) (node (lf 11745468585) (lf 15638257863) (lf 6346382606463792283672) (lf 11745468585))) (node (node (lf 11208417415) (lf 1564861) (lf 3514795) (lf 8265105207707556298792)) (node (lf 117108525703317) (lf 936859236700815496) (lf 3277175) (lf 7822338327135587500096)) (node (lf 8486322024707362447522) (lf 1827019) (lf 963877534721294388) (lf 2015350)) (node (lf 3691421747) (lf 15906726061) (lf 6641611576436974796824) (lf 3691421747))) (node (node (lf 24740957921293) (lf 1581245) (lf 3522847) (lf 7527136367765052981292)) (node (lf 819738705199775878) (lf 1712209) (lf 954870333050617872) (lf 127552476479496)) (node (lf 11611234443) (lf 1843423) (lf 963886881576763476) (lf 11611234443)) (node (lf 9002857885867424759972) (lf 202317388120144) (lf 7896071238244798824472) (lf 9002857885867424759972))) (node (node (lf 7527046280383705464964) (lf 1581247) (lf 3473717) (lf 8264952088618760306734)) (node (lf 1286173) (lf 14430150867) (lf 756694358065217564) (lf 8781388847497343172622)) (node (lf 12684992653) (lf 1990891) (lf 6641611572038928285712) (lf 12684992653)) (node (lf 9076653869361651826838) (lf 16443547861) (lf 6715398554930970476572) (lf 9076653869361651826838)))) (node (node (node (lf 7158066364012550996100) (lf 101716973658265) (lf 16443613373) (lf 8265105201110486532124)) (node (lf 14026940559) (lf 8412634141899923931268) (lf 3539279) (lf 7896125296833490157620)) (node (lf 29140078338053) (lf 6510272597) (lf 918828892922937388) (lf 135252279214136)) (node (lf 11745435793) (lf 16577781927) (lf 7526974227183351070744) (lf 11745435793))) (node (node (lf 84122371432583) (lf 1466539) (lf 3457297) (lf 7822203208151649861676)) (node (lf 7822122132367603810436) (lf 1679437) (lf 3383707) (lf 8265096213702441074752)) (node (lf 1384489) (lf 6510321741) (lf 1008913531129298998) (lf 1384489)) (node (lf 16308953267) (lf 130307497500845) (lf 7822203197156533583896) (lf 16308953267))) (node (node (lf 86321394720907) (lf 12684992669) (lf 3440941) (lf 7527172396562072010796)) (node (lf 963870385950048390) (lf 794705) (lf 1008913528579162128) (lf 101164465455116)) (node (lf 24741897609229) (lf 15101313244) (lf 5756068777307456864272) (lf 24741897609229)) (node (lf 9002857885867424645268) (lf 1108019665060905138) (lf 8265060162915189489688) (lf 9002857885867424645268))) (node (node (lf 3154255887) (lf 1581121) (lf 3391803) (lf 8264961095818015064110)) (node (lf 1279072875734867980) (lf 5704818709) (lf 819744752848519196) (lf 8781388850795878055956)) (node (lf 1433647) (lf 1990819) (lf 7896017190651223769104) (lf 1433647)) (node (lf 31339772813353) (lf 1684411688424226870) (lf 7895990175650529263644) (lf 31339772813353))))) (node (node (node (node (lf 1335429) (lf 35737953542185) (lf 2023607) (lf 7527091322972686172188)) (node (lf 79174434898054) (lf 175926223028280) (lf 3473729) (lf 7822338317239982850094)) (node (lf 120958896808076) (lf 1098999269653364884) (lf 963877533110681628) (lf 108862657576996)) (node (lf 16040452267) (lf 15906676933) (lf 8265006115321614434320) (lf 16040452267))) (node (node (lf 13221666949) (lf 12416524441) (lf 134156258083004) (lf 8264961092519480180776)) (node (lf 29139004497941) (lf 963880284776317062) (lf 3473761) (lf 7896071254737473241142)) (node (lf 8412490009117514285188) (lf 6510256153) (lf 918829992434565166) (lf 1622086)) (node (lf 12953395345) (lf 1049465172316979368) (lf 8264898033328603856920) (lf 12953395345))) (node (node (lf 7379454317793767399558) (lf 4362575901) (lf 3490077) (lf 7527082324569524437036)) (node (lf 1237015) (lf 130305886822541) (lf 878296495001272336) (lf 8265096220299510841420)) (node (lf 57728185999399) (lf 1843421) (lf 1008911880586788928) (lf 57728185999399)) (node (lf 31339638464533) (lf 16040943791) (lf 7896017195049270280216) (lf 31339638464533))) (node (node (lf 112710479126669) (lf 4362592303) (lf 3408175) (lf 8265096202707324796972)) (node (lf 1677893641) (lf 5436448785) (lf 878300893584719896) (lf 91268994875406)) (node (lf 11068532865973856059404) (lf 1990885) (lf 8264843985735028801552) (lf 11068532865973856059404)) (node (lf 135802102669491) (lf 16443662549) (lf 6641602571436743295004) (lf 135802102669491)))) (node (node (node (lf 1335431) (lf 12416639157) (lf 16577798329) (lf 7822284264148849655836)) (node (lf 1187857) (lf 1614019) (lf 3195205) (lf 8265096203806836424750)) (node (lf 157234323701774) (lf 7986667591) (lf 878307491728326696) (lf 101166210285606)) (node (lf 16040452239) (lf 9003074085041038983332) (lf 7896161305839299887120) (lf 16040452239))) (node (node (lf 10134560903) (lf 516139) (lf 15973728446) (lf 8265060171711282511912)) (node (lf 86321931657363) (lf 40136939708425) (lf 3285391) (lf 8265105215404137693238)) (node (lf 88859811120685952352403462) (lf 1810643) (lf 864790095440904244) (lf 1933420)) (node (lf 105564794585232) (lf 1941613) (lf 7084324427007554584600) (lf 105564794585232))) (node (node (lf 13624254603) (lf 12953559221) (lf 3440927) (lf 7084369473998944649260)) (node (lf 118207768879251) (lf 7449747471) (lf 864780748316999696) (lf 91268592222216)) (node (lf 12416524425) (lf 1810637) (lf 1008916280780783688) (lf 12416524425)) (node (lf 93091568025198314593222676) (lf 202317522370664) (lf 8264961083723387158552) (lf 93091568025198314593222676))) (node (node (lf 112711552966797) (lf 516143) (lf 3375413) (lf 7527082325669036064814)) (node (lf 828746454143238280) (lf 123159329702032) (lf 963877532842246168) (lf 130851414065166)) (node (lf 12684992677) (lf 1990887) (lf 7527046280379342618640) (lf 12684992677)) (node (lf 9076653869361651925158) (lf 16443547861) (lf 7895981168451274506268) (lf 9076653869361651925158)))) (node (node (node (lf 1597579) (lf 12416639129) (lf 16510681272) (lf 7896125283639350624284)) (node (lf 1225023080250851336) (lf 117111747322053) (lf 3539277) (lf 7896071253637961613364)) (node (lf 1400995) (lf 1108003719927611542) (lf 819749701120606252) (lf 108863999754296)) (node (lf 12953444525) (lf 16577847527) (lf 6420169582758764707864) (lf 12953444525))) (node (node (lf 13356032135) (lf 1548467) (lf 3547567) (lf 6641611587432091074604)) (node (lf 117110136316053) (lf 1044945627757707400) (lf 3449251) (lf 7896125303430559924288)) (node (lf 8486285992611741450374) (lf 122060556353738) (lf 1008913530995081268) (lf 134153572876356)) (node (lf 12282405043) (lf 130307900154029) (lf 6715398552731947221016) (lf 12282405043))) (node (node (lf 42333143965709) (lf 12685058221) (lf 3260711) (lf 7822284272944942678060)) (node (lf 963853893275631750) (lf 6510223437) (lf 963859940119330832) (lf 1114120)) (node (lf 11745452171) (lf 1827031) (lf 1008922877850550356) (lf 11745452171)) (node (lf 9002857885867424759956) (lf 16577896691) (lf 8265006119719660945432) (lf 9002857885867424759956))) (node (node (lf 7527046286980976582794) (lf 12819292335) (lf 3506485) (lf 7084369475098456277038)) (node (lf 1279055281468375052) (lf 16309215443) (lf 774708756574732316) (lf 114358739402766)) (node (lf 15906349229) (lf 1925315) (lf 7084333429808762830864) (lf 15906349229)) (node (lf 9076653868811560468630) (lf 16443416757) (lf 7084333436405832597532) (lf 9076653868811560468630)))) (node (node (node (lf 10000375941) (lf 12416622761) (lf 16376496348) (lf 8264916056523206393896)) (node (lf 10134659219) (lf 8412670170696942895236) (lf 3359067) (lf 8265060178308352278580)) (node (lf 55528894341157) (lf 5839167513) (lf 1008900885470511148) (lf 1507384)) (node (lf 12953444497) (lf 15503777959) (lf 7895909108658213191704) (lf 12953444497))) (node (node (lf 92919001391241) (lf 104466222563498) (lf 3490065) (lf 7895990184446622285868)) (node (lf 7822230220957885309074) (lf 100344237589254090412032012) (lf 878285499884830736) (lf 8265105220901695832128)) (node (lf 31338833174565) (lf 6510321693) (lf 900827140743299136) (lf 31338833174565)) (node (lf 8929043885775664726162) (lf 15906480301) (lf 7895990173451506008088) (lf 8929043885775664726162))) (node (node (lf 95118293049483) (lf 1548461) (lf 3457325) (lf 7822338316140471222316)) (node (lf 1253401) (lf 6510223377) (lf 734172511369134104) (lf 114358605185036)) (node (lf 59926403915789) (lf 15101313232) (lf 6420151563962208682000) (lf 59926403915789)) (node (lf 1499191) (lf 2007157) (lf 7896161310237346398232) (lf 1499191))) (node (node (lf 139279) (lf 1441187619047702584) (lf 3473723) (lf 7527136368864564609070)) (node (lf 10478164998020038557708) (lf 7852433429) (lf 864780749122306076) (lf 1228822)) (node (lf 11142328850567594852390) (lf 8929278100447367282850) (lf 8264952072126085890064) (lf 11142328850567594852390)) (node (lf 31339772813337) (lf 2023667) (lf 8264925057125391384604) (lf 31339772813337))))))
set_option maxRecDepth 524288 in
private def p13523 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x32439d47e5840208aa3f1c0cb02151f861f684208fbf101420a47dd8e9604323edc351020d1f661df83d68faf015c07e479188061e421cdc38507351f560508310859b009c166478780221e1a3e9c40b03ed076e1f681da8fa30fd409bc74d050500de01b81368f9f117c24343a780820e9a3e6c3e108451f2e1f083dc8ef71dec14444d589b20c7426a439b87520e6a3e4c28f05220ada3e3c36d07811f1613482828f87101418940798696096c03c47c180b603f2257c2d7067a016c07e84af0f751216141847909091efe19f84b68f7b1da400f87a48f770cf4160429f85be07ce19f87bb09360d6a0b4c38b03e60a7c036810882cb05a411681648f77093402a80fc8f730d341f587b784c2108a3a9c3530ea51e961a987a48f6b09143aa47b386a61d5a3d8c27b0f5f10141ab842c8f5b04c40ee47ab86aa1ea613d842e8f4f019c3b447a584c204121cec2610ed20b141eb421984ea086209ac39d02691bce12a83470de6108a3d1c22505151e0e11287828f4309542124219849e0864145417f82a204b40bf418182a2020c0c0479f84ea0a2a3cec26f02a20f1415c808308db060423682d28f370f6c246445388a606023ccc21b05151e5e12481b503fa046c0e5845d02d104961c4812488d7101c216445388a611aa3c1c25305151e062328180871b0e341c484268edb019c3b6475582a2059a3a9c261084911ce130828688bb11cc22e42c185720b023a1c3850f1d1c2e128855e8503081c140470788660b4a37ac35506b91bce13a835505161034216455f8ed20d4c0bc8424897b04840ea406580ca1da225dc2b905a511a63b782d2846706d4096823308d205fa138c27104260a2a25bc0a701f502e605c8104896b0fb421144b387d6108a236c46d093912be249844489530e3409242b180ca041a108c27104220a2a075c05900fa04343c1843d08a1027e075809e85530ac4154448d814206fa233c46703010f36219832a86df020c2af430b86de0c2a188c3d9037d04e601a81eb02710aae18882aa83e7009c0f9439f85760eb209bc39f026d0c561968314875702dc3a943018706049a0b6c3e106fd01360b683ab00990b3e0ac837e859b0c04150404d809a056a153c39307f900ce37282cd054e00cc158870680671b9424680330e120b3c37983cd09521bd2167c0330e120b3c15583990e1512ae23f844089530e6415542cd859a1c22153c6e5054e1236246870883e70c040f942a780660a9a154c033055112361668706872b017400e42a9872a0aa214ac24d0e8501de16b8076851b0a3414a412f83f61d52088c111025d115624684548893123422444a1895612a224ac4ab0929124e2598492887b12cc21e4473896e11ca23ec4bb08f9124625d849088ff12f423f449f895e12d2195c4a1065511fe24f832a846711fc119447d88fa08ca0adc11702b504de08a8136826b045409a412b822604aa094c113025104960898124824f044c0934133822a04ca150c28f05410aa614882a8837f04640df429b851e0a6a3b1c2790f0104ee01b813a8eb70d3c3b1429d870e0a720a6c2770eb500c6018814d0ddd07b608a81ed073a04d2377c1150ddd1e56221827e8ddf0e74377479387021e3a185c37507950c26184832f06150a7e147829e853b0a3c01182c705391e461ff837e8273045409c478f87520f02377c1ed02710ff61d483ca87f710fc226436382b208fa18cc3fd06c60fea0bac18f001505ae0ba816b047d0c5e18b8333063107d617a831483e70a3c37741dd83e608ec0fa41d983ba08dc0ec4307816a0d3418340db865a09e421640d981b6003406c4463880e062222fc4b308bd07a624684628097012c03841e783d2079c11f409f813e035a3c6c0590c311e2e04f80c086c31d9411f83db037d0d7e1b0832d06bd11e625b84788f13012c0434787801e0dfa3c2c18d07950e6e08a839b06fd0afe133828080f30fdc211407785720cf415f400380ee000c03c478385ca02523c0c357081610b23bfc26d0192042a1fac26f010604321f3c3f507ce0dfa3bec35b050a1dee25484ab09111de61a583eb084d1dde13a842e87af0d3c21240c5884610941eb80bf870a0dfa024c0bf000a0312023c0490002011a3bac013001a021a3b9c3ff085a0ccc1ee477184f610c225cc217082d062613c842a830706240c1823e854f0a44153443788aa0d6c21b84ac889712e4225476f8866114225cc4bd09450a1e1a6828685570a44155413b822a0e7c09d4499897a1262247c4b9091d126e21f84a4886710cc24d445b8976116a3b6c3510ed7094c083474786a21d1a3b4c35304c2041a3b3c11b0e0912c621984b08ecb045c08c823e8ec7097c1df8426808b00b40228003010d1d5613287548ec310cc21e80948887120c21fc4bb088510d621a843e8ebf07343aec48308e312ec238475b836e1d660a98257047d1d5e12c80b302091d560da81e48ddf0e2c14f408b810602261e286ee80170224005808a891710dc245446d886e11b2234c4b308d1119625e84648ea70bd4183475184d20a143a7c10d0e9b12043a5c4bd0895114e25584528e9308dc0f7474780de1d1612e8106888f10d4223474380aa03f43a0c0950e7f110c25d843a85130b741ad4287816a0412115c28904560a1a39ec33f048e03ea39dc26902151ce61018265050d) (ReplayFast.packedGroup 6 0x92c1db86630fae0b9c3a041c384aa011c326834f08460fd4226843f0f1a0fac33341b987720fa420f4149829206e20b6c279086105361a783d708460ecc1dc816c8293121402a824d04aa011c0a4867500fa05343f884590ea905260e18055049a09543ff822f0fea059c230843502911ffe02a87ce838701fc13783c503851ff611b81f08ff30fac20c446787d6107a0e1c15108ce01540e147c18eaa204c3e047f5875e0ec41eb868a8fe30ebc1d883d70d3d070e126843f08b611f407b81c302c11f7613487ce8f6b1d341c744858bfe205c0e9429b8ca607ec32d426584ca0a6a1f7c74b0ff904be242812e87c70fbc1f187028f1b092c1a180ad01f51d861328282871f09b41c742078ec21a4c10386a88ec307f4100869880e7005400380728e53023c0d8409984b602641454719811e1c62023c7290ed2011c047846b069e0edc36fc2ed05c21b7a39fc5d70d511ca6090808f008e12d4001427384e61c4e12d87988e070f1c3fa46ed848a059a36ec1d7004a0752093c12708411b3e00b800900e11b2e12d83f70696109a2e7c5cf0901175e02a85d6821301d408445d780fe0b843b084bc8b9f1d2c25ec26d0fe112d61a7846b84b612d21dbc2b30be2015c331409981321eda01cc5b30072187a16dc7b504710ace02a878c84730914142421d84f211aa0e9c151036d06ee05287a4824f07541c481268373023c0d641b7878a114a0a6c26f0fb9052603f881a808f011c090c3ed0f6d02660e987a4808f011c10f809907da1d6c30c82e702920edc309808f008e12f40db88271039026604c8195008d0266023821f0242091c1f6875b0292011c25e81b710020a1424084830e9610fc04c8728824305341d783ed0eb60edc02381210d720d1402b86ed0296029410f81d8829b0fb40a4804704ae109c1a5821f0242095c25e81d9047206e40bd801f017905261db81bb0c26011c10e812107da1d6c0ec86b9014a0d1402b814b088a124c3ea83af05b5011e1db808f029207e42e786dd077e05e40d7814d04420fb4023822b0902120c3a5843f0e52201404cc2470fae1dfc2ee4047811e18ac2eb86130d7200e4173834500ae026436586cf0dbe10ec02382b3061210fc052814a8b9f095c3d281d30b9d1b760a481f9076e095c11083ed041e1de43ad842706721c0c367c62b0bae184c35e86b9007202a4173805702961cfc04c41e586861b3a0a4c3b703ca1b740a4808f07da1d6c38c47038ef2109c19c822b0902120c3a5843f0e52201412387ff01f61f5c05485dc8b9f0d4c3b48179084d05260a685cf0c56175c0a681488dbb0fb43ad83b70f6606ec3098257011e1fe421041e5876e079236ac343048e1b3e05480fa876f086c1db46cd8012006c05e462781221b721dbc257051608ec12b83ed0faa05cc0ea414b80ae03e20a4c2050d51025e13687f1012e11420a2c14b02920514381414b8d9e04fc36641478296051c0a286d482971c4c0a586ce83cb023c0d7413b836e101c0f74135876e0dfa099c0c903c900d609a813b026600d418b45cf8b9e083410186268b9f173c10085a6904f1684101860a8863102c2184825811e002c40cc07f0de1204612382450be11ca6305824710211bb63768444837706ec40c455384ca0a120ddc25b07da08843ea8423065a0d3c3d481bb09571e4c20c41bb87da096c211834f065a1ea413d842d080a0f1c1e48339065e1f543db807904420eec39481bb0aae156c2a9824705e61f5c15c84aa8ee30f243b8482387da096c410c40701b6108a40cc7b31031207e1d781669033023c0d683ed04b6108c19c832d065e1f5411083bb076a207c05288190377142c28487910852104c0dd839306fd206612380fb1032110240fc7d507da0fc60b981d882470fc409181d88f9f0b843f8807f0ec11ed63e787b48e330bb41708718903b0bb438c481b85c20252152c0d3054a0c5a40cc74b1005205e03e85fe8ec31d84228430785ea0c1a40ac07d04de0432409c45f0889204630587d70d59203e2218284901b142c3c84301874a0c02405c4810bc31d2c1fa4299877a0a6211ec0cd0bc108e611e823903a920262e780cb0d5d06ee0dd83dc824f07540eb8025024d147e28f852106fd0f960dd83e50ee51ca613d8728900f0a1424087598e961fc2394c2570eb21d940dd837e88a70fd413784528ddb124c16d46e78e521c240a187108dcb1b9c37281430dd90b3e3b282cf047d20163bf85a09003099c400480384d21fc2400c2650cf91ffe30d87d70d8d1ff61fa86228ff704dc3bf435180460a82083c3510e560b14083443d85da1caa04bc43d012d1fe617086b905da015c0bc86de8fef0bb4170872a8feb0f241bf409785c201fc04b42db85b60b023a8c07f0ea11fce1e3839e8fe301fc086425989160a1205cc25901710e3e066810a85330a641c747ef852e0c223f6c48b04d20a12075c26f01d512be12684ae82d30e2c0b447a384aa1e8a3ddc2d70f75157e12f855e896f092c25b44bd84ae12f23f0c24d0f811f5612d87e0855709543cf409f87320aaa017c02f013d0ac612e82b081730d3405c46f5868e1bd20e8c1d10fa90b361c582cc8f6f0d4c3db42f784c2109c1dc83b3066e0bdc1bf47eb867a0b8c1ad47c1868a1f023f4c1070f7a01d214dc24504fd05a614d835102d11f5e1a287d68fcf)) (q (ReplayFast.packedGroup 6 0x63e1b287c68317020c295418984aa108a0c3c2690ef9061604181d2830701fc16f80d082f3103c38f4177901e1cf20bac43f094a0a220b9c4b707f61f8a0b8c27b085505be1d9839e82d7020c2344169810606da0a5c3450295025e12f8096814709b4051414784961efa0a2c35305ed04f61358232827704ec2a6831d0a9504ee19083250aa9042613487e2820b04141ad4075858e0422009c23b046a0752002c013000a01d209cc353084d04d619e833b0d6904ce19e833b0d0d04be19e833b0b11048e09185d306461aea091c327063a1752088c33f067a0cec30a4109870e0d42082c44b021504060fc80f081db019c3ed40d184d202fe1ad844b021902c63c683fb071d028e066810e813f1f842218238808b0d2c233403380b60ec43e0402f8f6e1d0c3a9400d870a0f02000c045001a0004394400d801a094c13a8799011e00341298275013e028c01782250f5e0364019807f0dc5028e0058175030a1dd41b0842a813f084c017409188ba072a035c381070a104a022c00d011e10c2019c033101100e61368132805f0034129879e800300bc13d8001001a011c01c842b030e09ec13087b707d20f843b2823f04ca1c0a01cc047005e09ec3d78195000200e4006808f07f20ffc201804504c20d4c3db83e90eca053416783db03a2004c0028108808b14842a4853d0ab614dc13480cd049204ba017c039011e06b4006808f001601fc0354001880e085402287ad08c60874047800d0ec6036c13c818d027607240518119046e06f400080d1013e0414143802f082e10541d283a302d20bbc17087030e421c9436982af0a9d00061e483c701ae041400880010f0e03041d183e308250116047846302ea00e400681ad00fe0112035c08f008b1d1c1db4039801a094c13a81a08067032411e4031843e048a016c34d060900ae03580b10201007e05486a0801b02fc047801f027a06bc13d800d0856063c40c400d87fe101c04780bf003e04f40d7803902a6011c006816f103209ec11f8775037d0036015840f081a023c05f801f027a06bc01c802d001a01fc372400d803e04f402380bf0056101c114840307fe023c0d7827b0072063409c80310dde1ea4076800d00020cd40df80c3030605ac0bb825105da0b840e186d301221baa016c40307fe09ec0a9813d008e023c0c5818f0f520cd4088802d00661f2414c804502ee0eb43c88787002a021a022c40307fe101c13d81530eca04d43c881790fe500ce04782ef006500b620183ff080e011401682990f12021c09a8015002e05dc1d687908223023c176803385c21b9a015c08f003e04f405f81af04f605f40238039038e10ac0c6818f078e0f240c4842d065a1ebc023808f03be07bc08c8237037a00ac14b84250e320bb41708173006604fc388402b827a00ac0b88111028e0e0c1bf80090251044637486270da100ae0a2871d0e1e1ba43828391005605040a181110da21c6c22b82a9093e1c5c1878318838f007c05f8047080e0626103871e826b1d9411f817b04ca0ef409a40bf8072065c412409787760fa421040398952062400f813d04ea02fc32980970f4600e205fc08f003e04f40d58189008e095413a8765038e10ac216818707920f1c196823f0f42108c13283d9017d071e12a8275008e007c09e8479031212cc08d8765038e1b6c159805507ae0ecc1dc880c838f095413a8765011e1b3c00183d70766071a259c0470c06175c34941898426023c00f813d0356011c12a847904ea101c0c480db079206341e3818f0f42108c0f78765070a0f6428f87030a161b3c29b8055023601fc36c44a9811e06c409e801e87b70f6c0df4485812a0a2a181c34b060502ae05380aa88fb046c386447989520494210444f80a61da221dc255012910d612181cc88631d1c3fb43ef8cea07ec33e4133889e11e40da81ff02650f3e2af81ac869311c40e6428b8f4a1ef406041c588b611f40e281628343088c145401f8342007c31585e3048e1d4214bc25f0fb1007e14b8195003d0b2e12f87cc85931d343b04297803e097c14b412f83f604ba128c349059609441644297811e0a5c03f800b076f0b84173c2ed0dd5021600a800f01090a5e3ec801e83eb10140fa4251852e0bba0d0c01f032e007c12880470fb206842f186250c5e092c1a2805701fa0fbc220429b881607d214ac0a5039509961bd801b037d055e1378806829310fc3c640ab8156186a098c2090f2a12da04ac34b0965007e0a4801f0c3e011c0cd865b0c9a17c41258803089a1d2c21f84810f1a199c32d8269008e193413f81f902ae0a6a00fc095003e178c02a87dd0c55007e04a8149003e184c02386030262182c0fd85cf04c904c613485090a1604c413b87cf042a101c23181ef07920acc11b814c839308540f741c783721e4200fc01f012a01543ee873e83730d3c0dc401f811e007c00180550387023c36f401f80aa0254023801f0fba1a620abc40700970fac20a401f8292023c1a78277026201541268047042a1b8438f801f0392071c399870d07d2070a00fc6e101ee1bec222801f0962012c038801302ae030c0c983eb0ff20f0c20f83a1075e0f3a0e1c021025502560a480950336178a04ac055049a1ffc117807f05c20a5404a833908761e8422d881e82930524320807d05ce17c404781c303590b9e023864d0be2) (q (ReplayFast.packedGroup 6 0x1d4203dc11702260b02038c053042a0bac0428117022601c4280825f067a1fac0bd80d1094e12b41d7819500f612c424583d109ea0f0c3f2827709f90ad607c824309f6091427b81f387da1d6a0edc7dd01f1024e07c8215067e091c049817501f9024e07c8215048e09a4094828501261d3a07cc2150502045c08984ff05d607cc28c825f01f2014c02b82b502f503e6140821505d613fc0f9851904be0cfc1ad84a5087e046408980fd01f2092c05281db0a5d021610a8281010a149427f8233867e08cc40a4085842a0b3c047808500fa1bc2167c2b709f1085604786f504290b2613a8282850309d41404177848e05da163c24b0fad0a66064852280e30a640384277822a045c13b42c1877e05ea15bc2eb02510ad61df85408567022c27c42b189ea144c157c2dd02510ab6123834501f50aa617181288533015402b851c8527080c3fd42918916006a0e4c115023209e40e4428f848e1e5436a428784d2090c3fd410386a6040a039c37906e610b40398428807f089c01f415b8486056a039c27b079501c627b80590a01001e003801500e20a5c0394131849604c20fac35703e90a0e08c811704c208fa140c2550ec909de13b819284cb0b6425d425187ee0eaa09bc13702150906133809e82df1784220415982b205ba11ec33d05ca061a119c44b03a90316062842c843f1d2c39d40f386a61d4c3db820f001900fe01f80f284370d541a3842d018a10ba0b5c16b07e9085600084da8423108c196842d0eca070a093c25b07da049a107c25f0596025c21283b5036103161cb8425075203120a6c3a9073206c203ac4070971008e011807505420e2c213400980120532103c0090e05077e00482ce838700243c841bb80120e6a0a2c009028906de00483e6818b002406241b180120dfa00ec009003906be1ab8405085105960fd876082b708240d0414182360592031c00900c60e5209ec13d028218cc191863082830c9c18f8634827b168c2d3831d0b4904ee19d818281ab0b7c3be40bb84860824141408781920412019c1410e1900b613a842a803709a411c4017849a00ca008c3b1095d002637a8009002200b400d80bb01aa04ec0438017027a13ac1918544827b04f427484e709de035e0fd824305920e3a05dc087002e00b41bb83710036004413c84070f5e10ac06b83c3079602ec0ad85110646138a0d0c1090e9a1f120adc15b0a6a0c8c273415b8036004406b815b09d61514065c0cb0dfd056e134824305021204243874b09621cec16e812907a206841d78752817708543d64087805a005c00d80110176087c10780d50276056c008802d0036035409d8087002200b400d80d50dfd056e27584e909c613bc3da87e4827b004400d80d5010e1bfa09dc291052604ea05dc02d017504ee1ab8405063502ee1bb8369024201e423587d507da1b341a783f10781021e06480cb0a71005e043819f04ea1c4c043802d04ea1ebc00d801101ae02ec1bd81bf04aa0ddc00b823f034a056a061c0cd0dfd021e16e80c3005a021c25f84d104ea1ebc19184d8818709a4094813b04560a14120802d0036025406186cd09c203a437d413b805a04a400d84810e961cec0d780c3034104a619f8247030d030e0908261090902ee1bb8371080e118c109878503b900b6016804384ea1e8a016c02d038602ec0d780430a06150c123813b01671fb42564043805a070c05d81af063a141c2a28043087e129409d4043851e1e3439e853505fe0bf41f68736805b02f40618043005a1e9c14b81b0805b02f40ef802d06a60484059853305ba1544121833d030d030e01681b70a960d4c05940bd84ea1e0a05dc33f0676140a05bc2eb0ea6098408340a981da01940dd402d816a00b2033c1510106114a023c2d905810026004850b040e0ddc1b480650ed2019c0dd4009801202a437d4009808e152412380f5015202ec1f6825b001202dc2ab834301f610fc24188210aa614f2004c0f5003600240e180bc8177006c00480c2808f0da41b8837704aa086c29680470a6e092c07a80a90036002400083cb09ba0f140d381a50a2a04a4290811b02a21bf409e80bb042214f210dc19f040f000426e4047840e14540d381c1008d081e10c843b01ea006c00484f3017a086c12780a90df20814138853c83770f043a9402d851e0a4c01640a9815206ec28540a9840e13cc052828f0152029c18483f30a6d075e1f6825b03ad081e0dd850b014a081c2ab80ad0a6e08840db854f008e01040794207851e0a4c1a5830483df129424887ba8153155c05484f283431384065850681670a3c05981a082831b5c0a0871481671bd40db837706d2005c3a980b30ed207bc11984d2816702cc37a80430ea60ddc1b480170ed207bc10382338562019c1e0420786d20024094870d0996130c08d855f098d07be3a98261011e000417581070abe1fa20efc1b706d2002429f87b700860fb4094850f0a621c3408d855f0a350756175835a83431c8c17e86fa827704ec148828f06b60b5415a81a10275074e063873a810f004400b80871031030e0e180c2838f0d5c19b41c387d60a3c1498302835f0d5c0d7410584da04120dbc2910e4e0ab41478722835f0a4414987c280870a4414783a500860ada023c4dd008e14da0d0c1af0aaa0c9c17581a109dd06be18e832309da0bac0d0c04109a9) (ReplayFast.packedGroup 6 0x5f6171818682f3122425087ea82970cbc18a414384860592007c0d3001d009e013835a825b10343db406d825a078a007c0cf001d017e202806d062d014602f805106621d12002c005017a015a05bc1d1091a04e41b38276800b015c090843b05160d4c3d0876b02860014162808b016e0d7c00041438e16015a09bc3530379015e37a80568103097c04a4077812e01a202ac06902e1000e00180550dc1015e0dd81430116015c0c58077053e06da03bc17d0bdd015e04581430c22015c14f865880af050c0408611067e022c0ea84a3094a10fc24880570d6e0d3c04e4057867e015c163814b0f7601dc15c8697075e11fc36582fb0d75020604582df02f2022c0a1818101020a7c09b4081810217f20bcc14302f2022a0a1c08b05be050a0dec09d037d050e0de8143037f09ec130812103861edc3a983e107d2063c03981df08c607440df80050205070e13087b7037200241f081c28287022c0de814302fa04da0dec1bd06a6027604b809d0596070e039840302e106f6045829700fe002c17341438116098404a87530d760ebc19d835b0946129c3a584b107a20f0c23181428377000404541b7856e17ba0b3c2610242025406040598fd6091425284ad08b6122c02c822f0471016602c83b102cd06c619f833d0c2d064e1dd83b50029062e04582eb03030a5c21e41798d0608cc308414d878a09920a2c437102900ae12e802a828712f4353405580aa016402b85ee80ab198402a8616826f18fc040c3c50101049e13a8798822f0f1404183f50ede099201cc0390efd027e04f83b100b61f8411788130dd9041e133877c8117022c2af81068117159408b8585048e09a4083825f024e022c14e8578824f041c14b858b0b260bb416b872a822f041c08b81070de6164c14b858b023304fc3f54117832e15e2083c11704c204642c28571020e164c04587530af20ebc09341078232161413485710472122425087eb0b16045c130875305ba041a093c44f03c10466379859305ba10f43798593022e0b743a98253020d045e08c858504d215942b882390906121c21f84b1024e15e4157859301161eac12d83c3078e0f242be878d0b1e045c1d783d105aa0d7a093c1850ae104662b285710de6164c008858b069e06142bc846b0231049600586f0823315c412a857d07ae066c092847d0ad1045e1a58019083d04560dd81dc822706f43e540fd848e033409b40f3878a09bc0c040938eba024a036c1af0ea60e6413081af00120ea4046406181a61da4030806d001d009e3ac84a2804709841a980230206009c16682a1070e04e2071c39d06bd022e13d808a8103020413382df02f21df40ea822d0f02128a031c0af00c5031613a8255069e031206ec0650f4e063c3a94007800e0a62062c0070189030e00381da8153001c0a6409d800e083a046c00701e5022e003821a80c7001c0314009800e0022039c007040d01a600381c2803b001c0a24019800e06da00ac0070361003e00e80078502001c00c837906e6003c00a83cb0a4a023404540078032001c0ce819904f6143428c828309fe01a4093824d000e045408b811305ba0cfc14484a5094e10fc25880fd07aa0f4c0af83c30e1202740c940698742050a00cc019000e0de41b986f500e601a41e5819d033209ec14182b10152030c106822b09021d2c134813703421dfc06382dd022a046409484fd0fa61412061c4df01130b7419f818680d3006437a8073011201a4272809b85ba0f14041817901a102260038115022e044c0ce827b03260a0c04d8033056101a600c86f500e601a404482610582030c3bf874d0e71030e28b81850a4502260078015011a09a405482850566021619f80e280d3006437a8073000e01a412f8765001e0054046827905ba022c29180850a4e0cf4082407386f20dcc007801509e201cc1e5808d0a56062c044407384d2001c1bc837306d604541be8119033a066413d85130a3e083412281a1026e156406380c90fa614ea038c77b0509006637a800706e60dac039807101ba0d5c00c82b1056a0e9c0a14019800e06740e4801880e7001c08a8113043a1c3438a807301ba10140618019033a001c1588065050609ec0d441278dea151a03dc221024d01c6130807080d301a403d4143822a044c386872d02861c52160c2790ec90ad608a811300650a76405828485330954004427786ea0f020f8c401037a07c209cc2610271098e0ba878c84b308840eb421585ba061a071c2470902120c3a5843f0e76038c07d407b84be01ea0e4c4070391071612481c483c3099c16d41db86ae095413a80c4832b0fac18340c5818a1dda0bec2450ea102d61f58261016a1de43f78309053a040a0bdc2750f5d05e6133832905a611b424e822d04b104fe2f084a281f309ec11f40dd82fa0de41b983cb078a1cc2061c143027e05e439640198a46003c00c80dd018614a2054c245048e13da042c29909c901c6003837906d602a2003c07101f20a04267808500e2130412381170232044c13482850906001c38686e1047e097c12d84c5099205740af872f038a1074399408580e203e42608281099e091c1318279099a0a14240874b00e20e3c26b8115080a1c54042873481f30b24141827b079d024e0fd81b5086901c6038828304c61da402987ce810b078439d407181f2024c0ed8071056a)))) (q (q (ReplayFast.packedGroup 6 0xc404a802f0cce06bc18f8668808f08243af80ba807f044c057403784fa0af40188037057a027c0468245008d00de15e827d0062027c0468121005e06bc122803f0036056c240874b006d0236411876308c600bc03ac60302b6187202dc28f0262199c03c864c808f09a4149860a807f09a41498692806f1dfc357402184c20d4c1c68020806300dc35c803103321a2c0328619048e09a414e4031806e059c331803f00d61ab413d86b9048a09a404687b10062186201fc037007e1a2a018c6c901ae0e3c34f844d0e9611ac1f2843f09020cb419c827f0f5203ec1008073014a00c4317403f830a198a01bc167006e00fc12f80470d520ae416c809704da01dc34283c501060b4c24e84550146043c35f80c7035e101418580a8808f066403a403f81b601ac13d865b07620234309805b068a09340238497089207a407f80a5007e1a6423583ed04421f541f2832d03b20e240ed403f828200fc31540db8cb6075434240af8bfe07542f84037806e02bc03bc27b00ed02be0328167010201d408b85ff0d1e0b641a281c906ae06bc3d78405078608ec07e40a9862e052c054842480eb097c203846301b610941538074813b020c0a6403782ce027401b809d04f61ec4035808d0c3a182c05780d70c0502be23583ed04421f5419684ab0f5102361a987a50eae098406e87b7011a02bc0ee409d82260ae404e85f10c8211cc13480830cce05341a0849d08661154195810f05e6031c02f8668813b09141d881d50bfe0d4c3b487a50eae11cc04e87b700a6029433a868f0cfa0fbc1ef8341036a0734074804683bb0c441b1409d81ba1d4c1fe846280ef027419687a9085a0f1c03b40fd81fa1104156878d014a096433a41c98102045c348867d0d1e0e3c058844d0cea10fc0e88221055a08ec0e440378f6200da0edc0730f51044e07c81170c8100de04f8669022e190413d806b0ca60e3c01b820103f6113430f864d087e11ac1f282ad065a02943d4803100e501ae10e840708c6085c199832d07920f1c089801507d201ac20f4193865e0ed40c9841b00ee0f7202dc65b00b6184a0ebc0cd0b31075616c879c82df05bc3c640f9868a0ec407c41678dea059c000856282cf1bd42ee81670b66045c0cc85c082cf1bd42ee83b1022e17040b381d50b41059e13d82610f4a1ef406e808d02ce02841b141d5868a03e20dfc1fb0fa103e63f0805b088a124c02340d184ba03e2043c1a5010d032e065812101a105fe09380cb82fe02fc0df80d1000a036406541bf82fe000c05f80d1009a0c8c355869d03fe1aac34e82870d6d03460bf80bf01b2000c0658617064e034421d86c482ff02fc001817f0646098419380950d8905fe00180bf02fe0c8c30b417f800602fc0e1832301a3021435b409984ea0264026408784aa08744108463065a0fa43c787a080db06d4036400382f202fc001808701a20c8c3f584a30e9605fc3db83e107d201cc231826904721f9c328417f84d202ec090864b037e19ca068c08700ca000c13e80bf03ad033e122817c810f02fc0018087019e034409fc24501cb0cf40be40d1864617ba067c0850005021e05f80030646046413e8057033202142fe4003810e023c19180bf000a000a043c0cf0242034404380bf06461844008865881a3049c067c323017e021c068813f0cb20ec434b87eb094a11c422d80e50c52129c258808b019e0674341413f817e04fc026c25304ea1d4c3d28769033e0aac06e83fd009a00b411f81e70f35034606880bf027f0c8c04540d1810e02fc09f83230c2203443f5413f810e02fc19187eb094a04fc21f819f02fd01b6135806c83a3095c1f687d5012e0ed4108408783a202fc0ea8323067a0b5c04341d78646015a0eac0bf0646075a0e8c82303aa0c8c05f81d083af069404541d5817e0c8c04587eb067a129421f81a50c2212dc34b41d180ca022a036c20500d9072605281d683870954138417f8c7e1f842fe4003811606f40014087810e1a9a072c2490416046c0a0816300a608c4072415588761a320a1c7bd0f161e9205fc7b1017d040e0ba814681d3125423b40e5852a040a042c24701d202143e2844101ca087a074c73d048e021407487c481a312b424584a5087e128c3a5833d0386034439d412b84d605fa07ec49905720b44151831305e211fa05fc17b017d033e16c812a806f09b407e4035806e00d2030c0cf00c1044e2008112824f093c09340bf85ba02fa070c33f067a17e2068c2470e7a03843e240bf81a202fc2dd87630f5e19e411a80c9012a04cc08240bf813602fa068c0bf04d20cf41ad84a3094a12b43a5843f0916042c06381430fce02ec068876303ea19ac33d81210daa17d20a1c0d1017e09a419e835b09461d2c08580c7095a122c24c8357080a1d8c0d785b70786050c15c85b505a211ac151815481a30cf406880bf817e19fc2dc833d06b6128c3a5877f0ec619da05fc763039202fc35280c907ea020c1e2810508a20ca438341c98ba202fe19e826f017d070e3f084b70c8506fe133823882570f141d883d0804b091415f4021825600940108102806f00dc0f681eb062d05b61ab816c82ab0cbc18d405182aa01420dec297031502fe04180be837704fc14441b7869609420c5c35903030bb416e872a81a3020c0684153867e0cec307414585ca051207cc15301f1) (ReplayFast.packedGroup 6 0x2e404d830d0245005e00b81f30195005e001830d003e048425a88230196036437f80cd03ae172c00b85ac800700fc01a801f007e012c03d8219057a000c2d880eb002e022c04c859e80f700fc10c804b096a010203ac33f037501ce0c285ee8097012c00f87b3096a06ec0db8110809712d405f40418196176a01fc03f003e12d402b812100e601d41108041009601ea020c26f048e04a40bb828505c60ba4052848100821b0a03dc1b10c2e033c2f740758196167c15485da80e7048435b80330c22088400b804b0cb10106020874b03a603ba01fc01f0136007c25a80bf036e04d40dd40338196175200fc039006619b400f8035834a06f2019c039007e00d4019403f803e00e42ba82b70be6097409d80950ce100d6032801f807200d4339801f0cda10ec18e8670806b00e400f817b0cd9007e01c801f00670abc2f9401f807218dc00f8021007e15d423987a50ed219c4031803d00660c74339403381a603c411380350066188201fc245007209a400f823d0cde02d401f86708073049c00f803900b70884025c3ed08d607443ea8097065a08ec1da819300d2104c1c98428807301e400f805b00720fb411084b50fbe01cc025831d0c7a027c34340738bfa18fc04f8688807312d401c405b8f66007a026c33f067617ea025c31d0bf500de1718036807f0cec06a40398cfe17dc0088638803f007c01c8673003e0c8c2da403982f6007c336801f0b6a02142f9801f0b6a098404a83270ce1007e01c81210b2e12d405f85bb003e00442d48257012900e625a80ca806f033408240318bce192c239831d0c91007e00f8323064e1a3200fc5bd063a16fa006c00d052e00340cc801f001a0fb43ea83b508d60cb404b806908520a9c208401f801a069400f80770019007e0258037003e00c434982031002003412f80390c06091c13f8483087e079404a86a0803f00e40188209006e037c006825f012a007c0d18228806f00c4006825f006e02543b186bd063e1afa01bc031001a097c13480950ec600dc084844d0e9610fc240803900ea091c0f280bb0d4100de34881170d91007e06f8049006e1be400f86028063003414b81a5006100e6032800c806f012405586f8801b00dc01c865b0086003201cc00d01be00e40cf804c8073003401f80df006e00e402d8713047601ea02dc4b5006100e60d38038807f003401f819f01be01360048030807f003401b803904aa089413881a708f202bc051807303fa1d9a01cc1850d09003601b800d0072196c2d9827500f2199c18f87af0cd100e600684b50072003423587d5065a063c0cf83fd0eed00e60068037030a1a1401c80090d7100e601b812101f2184a006c037001a00e432d85b30c9a1db42f880a704960d3c0c483df034e187c105803f0012190201fc3f502d2113411883488073003401b808700720d3c0c483df0f420ebc061876d007e013400481a700b5021e00480ae80b7029c12480ed00e6082c08d81cf08de11d43a5845f0fc608bc0b1404d8012016a01fc009028100e60c280090d09003601b8167001a196c331864d009a17c41a284b708821d2c3bf80870ca500360b3800d007e00e407c808d03fe1ab2046c24d01f21ab4136877f01ee113201fc0f90d3d00e601b808701f21ae2006c167006e03f406e800d013202340ff86a8801b184c30c860b04ea00fc01c83f9005a10b41e3832d0f4200340c4408d806e059c06e80990d52032404687b1005e1edc06c8171081a1c02046c037011903f634c804d0c05037601b80dd0152067c30940dd8282023604c804b8d72045c34240378096023401b80090cc5023602580dd0ca6190404680370cc6204425a864d04ce06fa06ec04b006e198c04688230c820374074866681bb19340b785f08097012c046803701fa03fc06e40f7814e06d407b40dd9022002413480dc81ff03f4025808d006e208c00486190d3e09a405d813109020d0c3a5810b0d8e1f8c06386c906ae0a6a07ec04b011a204401b80fd01fe12d440080dc81ff02bc40080bb09021d2c3bf80a281fb208c02580af04121d8c046804b102203f40ad80ec81fb068435140e9837202541f58045046e08d43b983b300d2005421583930821012e07487b101d209a413e8031069e0234408804b028211ac05787af021e08d413f80950906052407e40f788e210fc07b81cb039a057c0ae81c481d309f4018834f011a2044025846b04fa00c40748009021d03a6134827d006209fc240800901fd012e411827d00620024134827d0062023408a81f901d2031c20380af009603f4085844d087e1e340a0c1850bfd03a60fc8279069e101c074411584f209a413e8031069e0234408827f09021d2c203805b042e042c06380e98ffa03a2039c1850c45002613d81b900aa002411b811300e6056400a411387c21dca02ac36d07920152087c18507dd03fe3a580ed071e028a07ec1850d1d03b60c2869081d309e4203882103e2118c08a8424811b00dc130808d01da198a046c26101da0232051c1850cf902360468269048a028c01b80dd85261ab2046c26101da023206dc23f032207da057c1850ce9023605180f5011902a601784628147098413e80ed0061016e0c285c0806f00dc15e827d0062028c2f883450be209a405486530406016a054c8230ec619340b98668814700dc130827d057a)) (q (ReplayFast.packedGroup 6 0xd40334007805a00840628357052e001c01f80990646010e03985fc807f00b401ac021052e018a016c00706b200d403d803f017a0b74016403f800e00d403d80430b3a165c025855c806b01040088099052e165c0c28594805b0bb4005803f0ded001e19f8103087605ec19f80f504aa019c0208011034e0a5c00383d708060ebc01683c3006a0c740dd85bc80cf010c033407b852e003c0334071867e040a033c03f0249019613a821308c6101c138818d0e91018e0d5804d84460aaa01bc0830aed00d601a8155064e16fa01ac43b00e6070c1ac813d006a16c41938664806b0544125811b02c611642308465088e04ac0a385cc8067019c2d74031830a190a013c30d063a009c3408117052e021a013c30d063a025c0c2868080471e9c008c011008202fc0098255013201d404a80230062171c2cf85df0fd6126c3c640238022067c0088255012a010403a80990026009c011801300c6046400f8597016216da013c1c30021008e2e285cb0b3a02c42ec40118026010401185d100661fac251874b006a009c2dc81990b5e0044054859a804f0104009802302321742011c04d008201d400980230b8a0cf406781990b55008e02080bf0026090c01b85db063a176401387b90045009e0098026809b010405f8013009a16fc08c8030809b010403a8013009a01942e2813f0b55019600980650486004c19e8027804e061a026c04100ea004c026801f02321712026c01300820134032c09b0b7501360098041009a1ee418e8063823216f2026c33d0486097c03a8013009a0254013804906b61bec25180ad0e960fd42de404d804616742cb82e3020d010600781a5001e066403282dd0082018c19f835b094612943a5843f00990196040800e809b0fd4026406385ba04a4020c00f034a003c0328041001e01dc2fb805585ba06ec1e2832902d5010602a80710082018c04d80e080e3090c10a4063852e003a02ec077001d015601e80418332003a01ec09b003d00ce05f8032806302fc020402785ba059a011c01300f5008606f817e802f070400b401381be032a007c043001e004c3b48053067a0b743a9835b075e07ba007c021011a003c35280270ec6008a013c7b90025003e010808d001e004c0188057032a003c04680210b0609b409a802680631ee4042400f8026008404684730f4a1ef43b486b500ba018c01e8031001e03c402a83250d6100c60098473004702340438021804200dc038402180420234001801300e2090c018856f02ae008c31d40718062008404680030c8e15b419e81828063004c010808d08e61e943b48063007a00c406980f103f2015403e808f048601c2047c0030c920c94322407d8cbe0c9432e403180fa0b5c009802100fa00c4121833d0ed21e94031803d06b6128c256874b09161cec3e280c7020100c607a8003006101f600984730042023432f831d0cc101c60bc87c480ab04b4152402180260234010802f035d00ee007805e8053024c0b2402180261ee412280e50041008e1a9826108460fa41f0806b04f601540ef80b70f49008604680130006008c02b869d00421da4386875300a6046c1d7862d03c20674344402384d2091404680130006008c01080a3005204dc14284810e9601c4086812f00fa04ca014c0df011e1e943b487230e1a018c08f811d023600a401e86d7007610e4247831d0519028e001831d0d350236046809f801206b2046c7a70025013600f878d0d01012e19e81448073002421e401b801217da009c0390026006c025804d0caa045c31c404b8036004c02585e8809b00440c2867e809706142fb401380260cfc00d8039009a004419f82dd06b6112c025404d8f6201ac04f404b8f6201ac35b838f0d49004e00d801301d218343f584a30e961ec403580a28037004c02582af0036026c2f2401b8036122425087eb01d206142fc404b80720abc001804b0bd6179c01bc0370fd5012e00d848909421fac300801b091212843f5804b0f62185a025c0d700d6181a01cc0e9002500de12180b2802700dc0098153009a054c01c815304c6012a026c1bb0d01012e0dd801e807306ec2fb40378026002401b860f0cae004435a403782a6000c01c8175006d00e618e87b10c2100de01b80388027012c1578111009a090c009817d0bd5004e0888013051101360018601019e179a025c2af0096026c00485e48097004c144809b0012013201cc78d0c8500de3f0804b0d6a02b434a4013852212b2001c0750f66000c19c846a8007208c00981c1011a000c18e8079096a182401b86148027070404680030072029c055831d064201d411083ed04b601e425a846b0faa10641968793085e08ec00986dd06021acc12086c0815707040468003063a02ac03c85ec8157208c25a81c1011a000c18e80a7061a027c03c82a90cbd029e03a822108d60cb425a87d507da10643c98776814718141c78610813f193c32a80370cb1025e32b831d0cb1023613d807504420fb423580090faa0cb4255842e810f1adc042c31d0d69009e16f802680eb01d40e08017033206f403ac1210382005c13984b500ea208c06580bf01b21bfc0eb80cd0b960aa42e4407b867e0cf42ce4075819602fc02080330b3e027c2d8404b849a0cfc07d4017824e005a01fc07f06dd00d61c785c8802f007c0018017013600d403a859a806b) (q (ReplayFast.packedGroup 5 0xc002400186aa0002002c35d0001000e1a38001800e000400181210011000e00480050016000c14587a501420344008802a80171ee40044003801600a400780210012001400b815b00ae090c1ab800d04d20d4c13087690f4a1ef4052801b038e013c3f4801505760f7c00c80470026050c0d980350005003e00f800f00550046005802904ce00840048005002e082412187d0801f002c01480210012001400b8209004a0044240400b8386002c004c009004e045c0048027001e00740158023032e03e400f4023804601ac0014023804611341c787b100ad008e21f87e100ee007a007c00f004e002600482970056061400f400f805a005c00e8345005e022c3f18173089a008421f812700f2003c36a8022805f1ec408b802a805b09bc13682690056000c032802880370bd417c80c080170084001800b00561da402987a5014a0d4c3d0819b075e065c00d8797003d002e005804d0035002e3b480530f4a02940018021036a07f4016801f001601bc00b8027019201b423d8433013900b61248151023602440b0400380061602015c0030af500a60018586804f000c2c6402380061642010c0030afd007e0018572803b000c2b3401b800615aa00bc0030ac500362048770800f000c0064005800e001400581af00be0184017401582720b0c00e400b826e002c0158007000a014401d4013848600a2000c0030001001e09b8006802311940794007800e09f41e74007817a001c071800e800f02f4003400f800600042c3400788e61bd400186b90b0e1a1435e807f05720bcc1a083cd0299000e003800300b601d2003c0170022005c0048007002e005403b8013001e16ac2b080590b89001e00380168023002400840078012001c00a801300ba170a00bc017002a00f200bc015003e001c00d80410022005c14b80308037001c0134015804201c4010801300120084011800700360824009829703721c7c0d4814f0dae00b404a8045046e08d41d981130f5e01a400a80430e6a10ac1cc830f0e4d00b606f81c10092039c37d401b8046001c010801300aa006a010c02d002200840048023008200cc12180888067026c2cb402d800e062c14b809e804f002c01b4021804e008c0038021008200442cd833f001206ec2dc4021800e015c0de809f0041009e00380270082004414b80090b720f140194027805a001c0d68081004d008e011818b000e04dc01c40378de201fc01b4039852e06b201ac27b0816036c0b64021817e06f400740078042067c003402d86b20b7401c402186b206040048007800e007c01080410022005c062829706ae00b419181850c9500b60c285aa8043) (ReplayFast.packedGroup 0 0x2)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13523 : (runProg 6 (evenMask 217) (s13523,get4 s13523 0) p13523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [12] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h24 h39 h56 h64 h79 h80 h103 h108 h120 h124 h126 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u45 (R u39 (R u15 Z2397 15) 39) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u126 (R u124 Z3291 124) 126) 127)
  have u13 := (R (R (R (R Z6345 u16 16) u64 64) u80 80) u128 128)
  have u77 := (R (R (R (R Z6346 u16 16) u64 64) u80 80) u128 128)
  have u61 := (R (R (R (R Z6347 u16 16) u64 64) u80 80) u128 128)
  have u88 := (R (R (R (R (R Z7433 u16 16) u24 24) u64 64) u80 80) u128 128)
  have u44 := (R (R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108) u128 128)
  have good : Claims4 f s13523 := ⟨⟨⟨⟨⟨(R u65 Z19 65),Z1418,(R u124 Z3029 124),Z5118⟩,⟨(R u39 Z310 39),(R (R Z1628 u24 24) u64 64),Z3614,Z5535⟩,⟨(R (R Z718 u77 77) u80 80),Z2182,Z4154,(R (R Z7352 u64 64) u128 128)⟩,⟨(R Z1172 u24 24),(R u113 Z2549 113),Z4844,(R Z1172 u24 24)⟩⟩,⟨⟨(R u65 Z67 65),(R u124 Z1455 124),(R (R u126 (R Z3206 u125 125) 126) u128 128),Z5327⟩,⟨(R u65 Z440 65),Z1763,Z3738,Z5633⟩,⟨Z920,(R u44 Z2247 44),Z4352,(R (R Z7445 u16 16) u80 80)⟩,⟨(R u88 Z1238 88),Z2628,Z4916,(R u88 Z1238 88)⟩⟩,⟨⟨Z185,Z1500,Z3451,Z5426⟩,⟨Z509,Z1948,Z3978,Z5754⟩,⟨Z992,(R u45 Z2334 45),Z4518,Z992⟩,⟨Z1307,(R Z2783 u120 120),Z4974,Z1307⟩⟩,⟨⟨Z282,(R u126 (R u93 Z1536 93) 126),Z3533,Z5475⟩,⟨Z568,(R u56 (R u39 Z2040 39) 56),Z4052,(R (R (R (R Z6945 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R Z1116 u24 24),(R (R (R Z2487 u80 80) u108 108) u128 128),Z4738,(R Z1116 u24 24)⟩,⟨Z1380,(R u126 (R u124 Z2973 124) 126),Z5042,Z1380⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1425,(R u127 Z3042 127),Z5131⟩,⟨(R (R Z350 u79 79) u103 103),(R (R (R Z1632 u16 16) u24 24) u64 64),Z3618,Z5553⟩,⟨(R Z722 u77 77),(R Z2186 u108 108),Z4170,(R (R Z7403 u16 16) u80 80)⟩,⟨(R u88 Z1179 88),(R u113 Z2555 113),Z4869,(R u88 Z1179 88)⟩⟩,⟨⟨Z88,Z1460,(R (R u127 (R Z3258 u125 125) 127) u128 128),Z5367⟩,⟨Z472,Z1815,Z3762,Z5658⟩,⟨Z933,(R u45 Z2299 45),Z4398,(R (R Z7462 u16 16) u80 80)⟩,⟨(R (R u88 Z1249 88) u120 120),(R u113 Z2708 113),Z4952,(R (R u88 Z1249 88) u120 120)⟩⟩,⟨⟨Z193,(R u29 Z1505 29),Z3458,Z5436⟩,⟨(R u15 Z518 15),Z1974,Z3998,Z5802⟩,⟨Z1003,(R u109 Z2360 109),Z4536,Z1003⟩,⟨Z1323,(R u127 Z2831 127),Z4991,Z1323⟩⟩,⟨⟨Z289,(R u29 (R u15 Z1556 15) 29),Z3540,Z5494⟩,⟨(R u44 Z581 44),(R u56 Z2047 56),Z4076,(R (R Z7071 u16 16) u80 80)⟩,⟨(R Z1121 u24 24),(R u113 Z2509 113),Z4793,(R Z1121 u24 24)⟩,⟨Z1393,(R u126 (R u124 Z2983 124) 126),Z5091,Z1393⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1445,(R (R u124 (R Z3099 u108 108) 124) u128 128),Z5142⟩,⟨Z354,(R u113 (R u65 Z1701 65) 113),Z3672,Z5572⟩,⟨(R u49 (R u1 Z846 1) 49),Z2233,Z4292,(R (R Z7415 u16 16) u80 80)⟩,⟨Z1187,(R u49 Z2590 49),Z4884,Z1187⟩⟩,⟨⟨(R u65 Z117 65),(R u29 Z1477 29),(R u127 (R Z3263 u125 125) 127),Z5397⟩,⟨Z496,Z1854,Z3829,Z5708⟩,⟨Z967,(R u109 Z2315 109),Z4428,(R (R (R (R Z7485 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R (R u88 Z1253 88) u120 120),(R u56 Z2750 56),Z4960,(R (R u88 Z1253 88) u120 120)⟩⟩,⟨⟨(R Z244 u77 77),(R u93 Z1528 93),Z3464,Z5448⟩,⟨Z546,(R (R u39 Z1998 39) u47 47),Z4008,(R (R Z6782 u16 16) u80 80)⟩,⟨(R u29 Z1044 29),(R u109 Z2364 109),Z4596,(R u29 Z1044 29)⟩,⟨Z1343,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z5003,Z1343⟩⟩,⟨⟨Z294,(R u93 Z1580 93),Z3564,Z5514⟩,⟨(R (R Z616 u80 80) u108 108),Z2083,Z4102,(R (R (R (R Z7081 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R u88 Z1133 88),(R u113 Z2513 113),Z4807,(R u88 Z1133 88)⟩,⟨Z1409,(R u124 Z2987 124),Z5097,Z1409⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1451,(R (R u124 (R Z3104 u108 108) 124) u128 128),Z5160⟩,⟨(R (R Z379 u16 16) u24 24),Z1750,Z3680,Z5603⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z2240 u108 108),Z4326,(R (R Z7436 u16 16) u80 80)⟩,⟨(R u88 Z1230 88),(R u113 Z2613 113),Z4909,(R u88 Z1230 88)⟩⟩,⟨⟨Z158,(R u93 Z1486 93),Z3352,Z5420⟩,⟨Z504,(R u45 (R u39 Z1873 39) 45),Z3868,Z5720⟩,⟨Z986,Z2329,Z4492,Z986⟩,⟨(R u93 Z1286 93),(R u126 Z2777 126),Z4968,(R u93 Z1286 93)⟩⟩,⟨⟨Z263,(R u93 Z1532 93),Z3527,Z5458⟩,⟨(R Z561 u79 79),(R u56 (R u39 Z2033 39) 56),Z4028,Z6887⟩,⟨(R u93 Z1083 93),Z2435,Z4674,(R u93 Z1083 93)⟩,⟨Z1357,(R u113 Z2928 113),Z5022,Z1357⟩⟩,⟨⟨Z299,(R u127 (R u93 Z1592 93) 127),Z3575,Z5523⟩,⟨(R (R Z693 u13 13) u16 16),(R u109 Z2122 109),Z4134,(R (R Z7191 u16 16) u80 80)⟩,⟨(R u88 Z1137 88),(R u113 Z2517 113),Z4820,(R u88 Z1137 88)⟩,⟨Z1413,Z2999,Z5106,Z1413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1419,(R u127 (R u124 Z3030 124) 127),Z5122⟩,⟨(R u39 (R u15 Z320 15) 39),(R (R Z1629 u16 16) u64 64),Z3615,Z5536⟩,⟨(R (R Z719 u77 77) u80 80),(R Z2183 u108 108),Z4164,(R (R Z7398 u16 16) u80 80)⟩,⟨(R u88 Z1175 88),(R u113 Z2552 113),Z4850,(R u88 Z1175 88)⟩⟩,⟨⟨(R u65 Z68 65),(R u124 Z1457 124),(R (R u126 (R Z3207 u125 125) 126) u128 128),Z5335⟩,⟨(R u65 Z446 65),Z1765,Z3758,Z5638⟩,⟨Z924,(R u44 Z2249 44),Z4374,(R (R (R (R Z7452 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R u88 Z1239 88),(R u124 Z2669 124),Z4945,(R u88 Z1239 88)⟩⟩,⟨⟨Z187,(R u29 Z1501 29),Z3452,Z5432⟩,⟨Z510,Z1960,Z3988,Z5755⟩,⟨Z993,(R u45 Z2336 45),Z4528,Z993⟩,⟨Z1315,Z2787,Z4980,Z1315⟩⟩,⟨⟨Z284,Z1553,Z3534,Z5476⟩,⟨(R u44 Z569 44),(R u56 Z2044 56),Z4060,(R (R Z7053 u16 16) u80 80)⟩,⟨(R Z1117 u24 24),(R u49 Z2496 49),Z4746,(R Z1117 u24 24)⟩,⟨Z1381,(R u124 Z2975 124),Z5083,Z1381⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1427,(R u127 Z3044 127),Z5133⟩,⟨(R (R Z351 u79 79) u103 103),(R (R Z1655 u80 80) u128 128),Z3619,Z5554⟩,⟨(R (R (R u15 (R Z747 u13 13) 15) u16 16) u47 47),(R Z2188 u108 108),Z4172,(R (R Z7407 u16 16) u80 80)⟩,⟨(R u88 Z1180 88),(R u113 Z2556 113),Z4870,(R u88 Z1180 88)⟩⟩,⟨⟨(R u1 Z100 1),(R u29 Z1468 29),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z5368⟩,⟨Z475,(R Z1817 u103 103),Z3763,Z5674⟩,⟨Z934,(R (R (R u45 (R Z2312 u13 13) 45) u47 47) u61 61),Z4402,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R (R u88 Z1250 88) u120 120),(R u113 Z2714 113),Z4953,(R (R u88 Z1250 88) u120 120)⟩⟩,⟨⟨(R u65 Z221 65),(R u29 Z1506 29),Z3460,Z5437⟩,⟨(R u15 Z519 15),Z1975,Z4000,(R (R Z6716 u16 16) u80 80)⟩,⟨Z1009,(R u126 (R u109 Z2361 109) 126),Z4564,Z1009⟩,⟨Z1328,(R (R Z2836 u103 103) u120 120),Z4993,Z1328⟩⟩,⟨⟨Z290,(R u29 Z1564 29),Z3542,Z5509⟩,⟨Z593,(R u56 Z2050 56),Z4080,(R (R Z7074 u16 16) u80 80)⟩,⟨(R u88 Z1124 88),(R u113 Z2510 113),Z4794,(R u88 Z1124 88)⟩,⟨Z1394,(R u126 (R u124 Z2984 124) 126),Z5093,Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z1446 124),(R (R u124 Z3100 124) u128 128),Z5143⟩,⟨Z357,(R u113 (R u65 Z1705 65) 113),Z3675,Z5593⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z2236 u108 108),Z4294,(R (R Z7417 u16 16) u80 80)⟩,⟨Z1200,(R u113 Z2602 113),Z4889,Z1200⟩⟩,⟨⟨(R u65 Z118 65),(R (R u29 (R Z1483 u13 13) 29) u61 61),Z3335,Z5398⟩,⟨Z497,Z1857,Z3830,Z5710⟩,⟨Z983,(R u109 Z2318 109),Z4444,(R (R (R (R Z7487 u16 16) u64 64) u80 80) u128 128)⟩,⟨Z1254,(R u126 Z2768 126),Z4961,Z1254⟩⟩,⟨⟨Z247,(R u93 Z1529 93),Z3465,Z5449⟩,⟨Z547,(R (R u39 Z2001 39) u47 47),Z4012,(R (R Z6785 u16 16) u80 80)⟩,⟨(R u93 Z1070 93),(R u126 (R u109 Z2365 109) 126),Z4604,(R u93 Z1070 93)⟩,⟨Z1349,(R (R u56 (R Z2865 u24 24) 56) u64 64),Z5005,Z1349⟩⟩,⟨⟨Z295,(R u93 Z1581 93),Z3566,Z5515⟩,⟨(R (R Z617 u80 80) u108 108),(R u45 Z2084 45),Z4104,Z7089⟩,⟨(R u88 Z1134 88),(R u113 Z2514 113),Z4808,(R u88 Z1134 88)⟩,⟨Z1410,(R u124 Z2988 124),Z5102,Z1410⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z1452 124),(R u126 Z3201 126),Z5173⟩,⟨(R u88 Z385 88),Z1759,Z3684,Z5618⟩,⟨Z894,Z2241,Z4328,(R (R Z7438 u16 16) u80 80)⟩,⟨(R u88 Z1232 88),(R u113 Z2614 113),Z4910,(R u88 Z1232 88)⟩⟩,⟨⟨Z162,(R u93 Z1489 93),Z3393,Z5422⟩,⟨Z506,(R u109 Z1905 109),Z3875,Z5732⟩,⟨Z988,(R u45 Z2330 45),Z4494,Z988⟩,⟨(R u93 Z1287 93),(R u126 Z2778 126),Z4970,(R u93 Z1287 93)⟩⟩,⟨⟨Z267,(R u126 (R u93 Z1533 93) 126),Z3528,Z5459⟩,⟨(R Z563 u79 79),(R u39 Z2034 39),Z4030,(R (R Z6932 u16 16) u80 80)⟩,⟨Z1091,(R (R (R Z2459 u16 16) u47 47) u64 64),Z4676,Z1091⟩,⟨Z1358,(R u113 Z2934 113),Z5023,Z1358⟩⟩,⟨⟨Z300,(R u127 (R u93 Z1594 93) 127),Z3577,Z5525⟩,⟨(R (R Z694 u13 13) u16 16),Z2145,Z4138,(R (R (R (R Z7201 u16 16) u64 64) u80 80) u128 128)⟩,⟨Z1146,(R u113 Z2518 113),Z4821,Z1146⟩,⟨Z1414,(R (R Z3022 u60 60) u63 63),Z5108,Z1414⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1421,(R u127 (R u124 Z3031 124) 127),Z5127⟩,⟨(R Z347 u79 79),(R (R (R Z1630 u16 16) u24 24) u64 64),Z3616,Z5537⟩,⟨(R (R Z720 u77 77) u80 80),(R Z2184 u108 108),Z4166,(R (R Z7400 u16 16) u80 80)⟩,⟨(R u88 Z1177 88),(R u113 Z2553 113),Z4853,(R u88 Z1177 88)⟩⟩,⟨⟨(R u65 Z69 65),(R u124 Z1458 124),(R (R u126 (R Z3208 u125 125) 126) u128 128),Z5347⟩,⟨Z459,Z1800,Z3759,Z5654⟩,⟨Z931,(R u44 Z2253 44),Z4378,(R (R Z7453 u16 16) u80 80)⟩,⟨(R u88 Z1241 88),(R u124 Z2674 124),Z4946,(R u88 Z1241 88)⟩⟩,⟨⟨Z190,(R u29 Z1502 29),Z3455,Z5433⟩,⟨Z511,Z1966,Z3990,Z5796⟩,⟨Z997,(R u45 Z2338 45),Z4532,Z997⟩,⟨Z1316,(R u56 (R u39 Z2797 39) 56),Z4982,Z1316⟩⟩,⟨⟨Z287,(R u29 Z1554 29),Z3536,Z5488⟩,⟨(R u44 Z575 44),Z2045,Z4066,(R (R Z7068 u16 16) u80 80)⟩,⟨(R Z1118 u24 24),(R u113 Z2506 113),Z4762,(R Z1118 u24 24)⟩,⟨Z1383,(R u124 Z2976 124),Z5088,Z1383⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1430,(R u124 Z3082 124),Z5139⟩,⟨(R (R Z352 u79 79) u103 103),(R u49 (R u1 Z1669 1) 49),Z3620,Z5566⟩,⟨(R (R (R u15 (R Z748 u13 13) 15) u16 16) u47 47),Z2189,Z4270,(R (R (R (R Z7410 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R u88 Z1181 88),(R u113 Z2557 113),Z4871,(R u88 Z1181 88)⟩⟩,⟨⟨(R u65 Z115 65),(R u29 Z1470 29),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z5384⟩,⟨Z478,(R u44 Z1820 44),Z3764,Z5675⟩,⟨Z941,(R u109 Z2313 109),Z4404,(R (R (R (R Z7478 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R (R u88 Z1251 88) u120 120),(R Z2731 u125 125),Z4954,(R (R u88 Z1251 88) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),(R u29 Z1508 29),Z3462,Z5438⟩,⟨(R u15 Z531 15),(R u39 Z1984 39),Z4002,(R (R Z6779 u16 16) u80 80)⟩,⟨Z1023,(R u109 Z2362 109),Z4568,Z1023⟩,⟨Z1330,(R u56 Z2846 56),Z4996,Z1330⟩⟩,⟨⟨Z291,(R u29 (R u15 Z1565 15) 29),Z3543,Z5510⟩,⟨(R (R Z613 u80 80) u108 108),(R (R Z2080 u103 103) u120 120),Z4096,(R (R Z7076 u16 16) u80 80)⟩,⟨Z1131,(R u113 Z2511 113),Z4800,Z1131⟩,⟨Z1395,(R u126 (R u124 Z2985 124) 126),Z5095,Z1395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z1448 124),(R (R u124 (R Z3101 u108 108) 124) u128 128),Z5158⟩,⟨(R (R Z377 u16 16) u24 24),Z1737,Z3677,Z5599⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z2238 u108 108),Z4296,(R (R (R (R Z7422 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R u88 Z1228 88),(R u113 Z2604 113),Z4906,(R u88 Z1228 88)⟩⟩,⟨⟨(R u65 Z128 65),(R u93 Z1484 93),Z3337,Z5403⟩,⟨Z498,(R Z1866 u108 108),Z3855,Z5718⟩,⟨Z984,(R u109 Z2319 109),Z4448,(R (R (R (R Z7488 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R u29 Z1255 29),(R u126 Z2769 126),Z4966,(R u29 Z1255 29)⟩⟩,⟨⟨Z261,(R u126 (R u93 Z1530 93) 126),Z3467,Z5455⟩,⟨(R Z559 u79 79),Z2030,Z4024,(R (R Z6787 u16 16) u80 80)⟩,⟨(R u93 Z1076 93),(R u127 (R u109 Z2411 109) 127),Z4652,(R u93 Z1076 93)⟩,⟨Z1355,(R (R u56 (R Z2866 u24 24) 56) u64 64),Z5006,Z1355⟩⟩,⟨⟨Z296,(R u127 (R u93 Z1583 93) 127),Z3568,Z5516⟩,⟨Z671,(R u109 Z2110 109),Z4126,Z7091⟩,⟨(R u88 Z1135 88),(R u113 Z2515 113),Z4813,(R u88 Z1135 88)⟩,⟨Z1411,(R u126 Z2989 126),Z5103,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z1453,(R u126 Z3202 126),Z5178⟩,⟨(R u88 Z389 88),Z1761,Z3688,Z5619⟩,⟨Z900,(R u44 Z2243 44),Z4334,(R (R Z7442 u16 16) u80 80)⟩,⟨(R u88 Z1233 88),(R u113 Z2616 113),Z4912,(R u88 Z1233 88)⟩⟩,⟨⟨Z172,(R u93 Z1493 93),Z3395,Z5424⟩,⟨Z507,Z1924,Z3881,Z5733⟩,⟨Z989,(R u45 Z2331 45),Z4496,Z989⟩,⟨(R u93 Z1293 93),Z2779,Z4972,(R u93 Z1293 93)⟩⟩,⟨⟨Z275,(R u93 Z1534 93),Z3530,Z5464⟩,⟨(R Z564 u79 79),(R u56 (R u39 Z2038 39) 56),Z4032,(R (R Z6935 u16 16) u80 80)⟩,⟨Z1101,(R (R (R Z2484 u80 80) u108 108) u128 128),Z4733,Z1101⟩,⟨Z1359,(R Z2942 u125 125),Z5024,Z1359⟩⟩,⟨⟨(R u15 Z308 15),Z1606,Z3591,Z5527⟩,⟨(R (R Z695 u13 13) u16 16),(R u44 Z2151 44),Z4142,Z7211⟩,⟨Z1148,(R u113 Z2519 113),Z4832,Z1148⟩,⟨Z1415,(R (R Z3024 u60 60) u63 63),Z5109,Z1415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1424,(R u127 (R u124 Z3032 124) 127),Z5129⟩,⟨(R (R Z348 u79 79) u103 103),(R (R (R Z1631 u16 16) u24 24) u64 64),Z3617,Z5552⟩,⟨(R (R Z721 u77 77) u80 80),(R Z2185 u108 108),Z4168,(R (R Z7402 u16 16) u80 80)⟩,⟨(R u88 Z1178 88),(R u113 Z2554 113),Z4854,(R u88 Z1178 88)⟩⟩,⟨⟨(R u65 Z70 65),(R u124 Z1459 124),(R u126 (R Z3209 u125 125) 126),Z5358⟩,⟨Z471,(R Z1813 u103 103),Z3761,Z5657⟩,⟨Z932,(R u44 Z2255 44),Z4386,(R (R (R (R Z7460 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R u88 Z1244 88),(R Z2677 u120 120),Z4947,(R u88 Z1244 88)⟩⟩,⟨⟨Z192,(R u29 Z1503 29),Z3456,Z5434⟩,⟨Z512,Z1969,Z3992,Z5797⟩,⟨Z998,(R u126 (R u109 Z2358 109) 126),Z4534,Z998⟩,⟨Z1321,(R u127 Z2828 127),Z4985,Z1321⟩⟩,⟨⟨Z288,(R u29 Z1555 29),Z3538,Z5489⟩,⟨(R u44 Z580 44),(R u56 Z2046 56),Z4072,(R (R Z7069 u16 16) u80 80)⟩,⟨(R Z1119 u24 24),(R u113 Z2508 113),Z4763,(R Z1119 u24 24)⟩,⟨Z1390,(R u126 Z2978 126),Z5089,Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u124 Z1443 124),(R u124 Z3087 124),Z5141⟩,⟨Z353,(R u113 (R u65 Z1695 65) 113),Z3633,Z5567⟩,⟨(R (R u15 (R Z750 u13 13) 15) u47 47),(R u44 Z2197 44),Z4272,(R (R Z7412 u16 16) u80 80)⟩,⟨(R u88 Z1184 88),Z2574,Z4883,(R u88 Z1184 88)⟩⟩,⟨⟨(R u65 Z116 65),(R u29 Z1474 29),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z5385⟩,⟨Z486,Z1822,Z3823,Z5693⟩,⟨Z962,(R u109 Z2314 109),Z4426,(R (R (R (R Z7482 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R (R u88 Z1252 88) u120 120),Z2734,Z4955,(R (R u88 Z1252 88) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),(R u93 Z1527 93),Z3463,Z5443⟩,⟨Z542,(R u39 Z1987 39),Z4006,(R (R Z6780 u16 16) u80 80)⟩,⟨(R u88 Z1032 88),(R u126 (R u109 Z2363 109) 126),Z4572,(R u88 Z1032 88)⟩,⟨Z1333,(R (R u56 (R Z2862 u24 24) 56) u64 64),Z4997,Z1333⟩⟩,⟨⟨Z293,(R u29 (R u15 Z1567 15) 29),Z3563,Z5512⟩,⟨(R Z615 u108 108),(R (R Z2081 u103 103) u120 120),Z4100,(R (R Z7078 u16 16) u80 80)⟩,⟨(R u88 Z1132 88),(R u113 Z2512 113),Z4804,(R u88 Z1132 88)⟩,⟨Z1408,(R u124 Z2986 124),Z5096,Z1408⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z1449 124),(R (R u124 (R Z3103 u108 108) 124) u128 128),Z5159⟩,⟨(R (R Z378 u16 16) u24 24),Z1749,Z3679,Z5602⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z2239 u108 108),Z4322,(R (R Z7435 u16 16) u80 80)⟩,⟨(R u88 Z1229 88),(R u113 Z2612 113),Z4907,(R u88 Z1229 88)⟩⟩,⟨⟨(R u65 Z130 65),(R u93 Z1485 93),Z3339,Z5418⟩,⟨Z501,(R Z1868 u108 108),Z3861,Z5719⟩,⟨Z985,(R (R u109 (R Z2328 u77 77) 109) u125 125),Z4452,(R (R Z7767 u64 64) u128 128)⟩,⟨(R u93 Z1281 93),Z2770,Z4967,(R u93 Z1281 93)⟩⟩,⟨⟨Z262,(R u93 Z1531 93),Z3503,Z5457⟩,⟨(R Z560 u79 79),(R u39 Z2032 39),Z4026,(R (R (R (R Z6792 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R u93 Z1082 93),(R u127 (R u109 Z2420 109) 127),Z4656,(R u93 Z1082 93)⟩,⟨Z1356,(R u113 Z2921 113),Z5007,Z1356⟩⟩,⟨⟨Z297,(R u93 Z1590 93),Z3569,Z5521⟩,⟨(R (R Z692 u13 13) u16 16),(R u109 Z2121 109),Z4130,(R (R Z7151 u64 64) u128 128)⟩,⟨(R u88 Z1136 88),(R u113 Z2516 113),Z4815,(R u88 Z1136 88)⟩,⟨Z1412,(R u126 Z2991 126),Z5104,Z1412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u124 Z1454 124),(R (R u126 (R Z3205 u125 125) 126) u128 128),Z5322⟩,⟨(R u65 Z434 65),Z1762,Z3733,Z5620⟩,⟨Z901,(R u44 Z2246 44),Z4350,(R (R (R (R Z7443 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R u88 Z1235 88),(R u113 Z2617 113),Z4915,(R u88 Z1235 88)⟩⟩,⟨⟨Z184,(R (R u93 (R Z1499 u77 77) 93) u125 125),Z3397,Z5425⟩,⟨Z508,Z1946,Z3976,Z5738⟩,⟨Z991,(R u45 Z2333 45),Z4516,Z991⟩,⟨Z1304,(R u126 Z2780 126),Z4973,Z1304⟩⟩,⟨⟨Z281,(R u126 (R u93 Z1535 93) 126),Z3531,Z5474⟩,⟨Z565,(R u39 Z2039 39),Z4050,(R (R Z6938 u16 16) u80 80)⟩,⟨Z1114,(R (R (R Z2486 u80 80) u108 108) u128 128),Z4737,Z1114⟩,⟨Z1360,Z2946,Z5036,Z1360⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),(R (R Z1627 u16 16) u24 24),Z3594,Z5533⟩,⟨(R Z696 u13 13),(R u44 Z2152 44),Z4146,(R (R (R (R Z7306 u16 16) u64 64) u80 80) u128 128)⟩,⟨(R Z1170 u24 24),(R u113 Z2521 113),Z4833,(R Z1170 u24 24)⟩,⟨Z1416,(R u127 (R u124 Z3026 124) 127),Z5110,Z1416⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13523 ok13523)
