import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s28811 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139649252352126) (lf 57349) (lf 57349)) (node (lf 34637904994343) (lf 1008893184392724510) (lf 34637904994343) (lf 34637904994343)) (node (lf 1761367) (lf 1080981571198697536) (lf 1761367) (lf 1761367)) (node (lf 13798700558169410289718) (lf 1108015261108060268) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13758472331) (lf 918844288233209928) (lf 13758472331) (lf 13758472331)) (node (lf 7986405427) (lf 139649252048980) (lf 7986405427) (lf 7986405427)) (node (lf 1843423) (lf 10403102856) (lf 1843423) (lf 1843423)) (node (lf 17249067249) (lf 9076861011850404134926) (lf 17249067249) (lf 17249067249))) (node (node (lf 118209782145159) (lf 1008898685977493532) (lf 118209782145159) (lf 118209782145159)) (node (lf 4228309023) (lf 6715425586424339398702) (lf 4228309023) (lf 4228309023)) (node (lf 6912794663) (lf 1062934733740933134) (lf 6912794663) (lf 6912794663)) (node (lf 3342661) (lf 1062940778772955174) (lf 3342661) (lf 3342661))) (node (node (lf 8412526040113556504708) (lf 9372080982320913285148) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 963869282075836468) (lf 57729796874311) (lf 57729796874311)) (node (lf 8855504637150434525356) (lf 1130531060959739942) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 864780749122306076))) (node (node (node (lf 1335443) (lf 1135001675037114412) (lf 1335443) (lf 1335443)) (node (lf 8781505959233624260750) (lf 819749701456150572) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 712777) (lf 1135017065582329928) (lf 712777) (lf 712777)) (node (lf 9372058511608756486326) (lf 129752439521388) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1215997190170861578) (lf 131955086876748) (lf 1215997190170861578) (lf 1215997190170861578)) (node (lf 516157) (lf 1080959579623637036) (lf 516157) (lf 516157)) (node (lf 942181) (lf 129752775065708) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 140749300727856) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020038606860) (lf 8264925057125391384604) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1581121) (lf 9371810776238875213870) (lf 1581121) (lf 1581121)) (node (lf 1621353597059760200) (lf 10403086416) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3514795) (lf 891820483728162884) (lf 3514795) (lf 3514795))) (node (node (lf 6715398561535624495238) (lf 774706002963824670) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1663051) (lf 864791189650931766) (lf 1663051) (lf 1663051)) (node (lf 16175194287) (lf 1130533260654116912) (lf 16175194287) (lf 16175194287)) (lf 1135014318951071772))) (node (node (node (lf 13221798021) (lf 864790095440904244) (lf 13221798021) (lf 13221798021)) (node (lf 132503030833321) (lf 819754099502661684) (lf 132503030833321) (lf 132503030833321)) (node (lf 1728715) (lf 8265105227498765598796) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 1108015259832991852) (lf 2056435) (lf 2056435))) (node (node (lf 11745353871) (lf 131955757965398) (lf 11745353871) (lf 11745353871)) (node (lf 1400987) (lf 9297978762848117375020) (lf 1400987) (lf 1400987)) (node (lf 8929278100447367282850) (lf 747682759690207244) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3178789) (lf 1107982275423682608) (lf 3178789) (lf 3178789))) (node (node (lf 1581215) (lf 9371765730346996776988) (lf 1581215) (lf 1581215)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 16845553744) (lf 7449976939) (lf 7449976939)) (node (lf 3482023) (lf 1107994367903793222) (lf 3482023) (lf 3482023))) (node (node (lf 1044928033423917192) (lf 7379508364282998194206) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 121509793800333) (lf 963870381587464246) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153054011731837160) (lf 1130537660042870852) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 86867056287774))) (node (node (node (lf 13490004103) (lf 1135007172595253302) (lf 13490004103) (lf 13490004103)) (node (lf 16308920467) (lf 131954281611328) (lf 16308920467) (lf 16308920467)) (node (lf 8389369885) (lf 1080987070233313366) (lf 8389369885) (lf 8389369885)) (node (lf 14093884496544902529086) (lf 882786900355088398) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161207443) (lf 1144052856904466556) (lf 14161207443) (lf 14161207443)) (node (lf 12953559213) (lf 1080976072298299436) (lf 12953559213) (lf 12953559213)) (node (lf 16443613413) (lf 1130537656284774412) (lf 16443613413) (lf 16443613413)) (node (lf 3244337) (lf 7305793448880598712356) (lf 3244337) (lf 3244337))) (node (node (lf 10773348927599370608674) (lf 1080976071224557596) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12027736550504451858498) (lf 7379562419573154644020) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 132507057873069) (lf 1044925283906158628) (lf 132507057873069) (lf 132507057873069)) (lf 3383707)) (node (node (lf 90673421238059478307651620) (lf 7896071241543333707806) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130855441318030) (lf 7896107289032050409536) (lf 130855441318030) (lf 130855441318030)) (node (lf 68727329415221) (lf 138004547862608) (lf 68727329415221) (lf 68727329415221)) (lf 105564391891008)))) (node (node (node (node (lf 1106053) (lf 878297596391964716) (lf 1106053) (lf 1106053)) (node (lf 61026049777679) (lf 8265105202209998159902) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116066455) (lf 9298167925027583557696) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 140754334629998) (lf 17114783975) (lf 17114783975))) (node (node (lf 11611119757) (lf 1008916274136809539) (lf 11611119757) (lf 11611119757)) (node (lf 105015642742935) (lf 1144031964371599446) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038111) (lf 91269868093478) (lf 14967038111) (lf 14967038111)) (node (lf 141304358904001) (lf 107762207064132) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 963870385950048390) (lf 6715389547731715719196) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 8523341855) (lf 7084369475098456277038) (lf 8523341855) (lf 8523341855)) (node (lf 15638257831) (lf 1130537656418992142) (lf 15638257831) (lf 15638257831)) (node (lf 3342663) (lf 1153052357631524902) (lf 3342663) (lf 3342663))) (node (node (lf 10847144912193109418018) (lf 864783498035593246) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7047028805) (lf 8265105214304626065460) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 1130534359494672422) (lf 1957999) (lf 1957999)) (lf 918823944650850332))) (node (node (node (lf 2483134469) (lf 819750800632234030) (lf 2483134469) (lf 2483134469)) (node (lf 167130062790702) (lf 963864889532268588) (lf 167130062790702) (lf 167130062790702)) (node (lf 794697) (lf 9371909869724328706120) (lf 794697) (lf 794697)) (node (lf 17248985321) (lf 882796795557085222) (lf 17248985321) (lf 17248985321))) (node (node (lf 1171595) (lf 117653516222531) (lf 1171595) (lf 1171595)) (node (lf 1564861) (lf 7379508371979579588652) (lf 1564861) (lf 1564861)) (node (lf 1990885) (lf 134150821576820) (lf 1990885) (lf 1990885)) (node (lf 3244301) (lf 1062957274131955780) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 7379508363183486566428) (lf 1302559) (lf 1302559)) (node (lf 17248559295) (lf 1080973873409228846) (lf 17248559295) (lf 17248559295)) (node (lf 132506789404841) (lf 129752775164012) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260771) (lf 9002902928456405270596) (lf 3260771) (lf 3260771))) (node (node (lf 97318121824421) (lf 9297933719155262193694) (lf 97318121824421) (lf 97318121824421)) (node (lf 1925323) (lf 9298023804341949300790) (lf 1925323) (lf 1925323)) (node (lf 16040911023) (lf 140749300785200) (lf 16040911023) (lf 16040911023)) (lf 92369580220446))) (node (node (node (lf 4765048839) (lf 1008905279020490804) (lf 4765048839) (lf 4765048839)) (node (lf 12953460905) (lf 98967321477172) (lf 12953460905) (lf 12953460905)) (node (lf 1663131) (lf 1135039061183922252) (lf 1663131) (lf 1663131)) (node (lf 14020088513050675216444) (lf 882786900220870668) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1171593) (lf 1144031961552699459) (lf 1171593) (lf 1171593)) (node (lf 1548349) (lf 7896071249239915102252) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 882790748511567884) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 1062957274266173508) (lf 3309861) (lf 3309861))) (node (node (lf 15101075613) (lf 7896071240443822080028) (lf 15101075613) (lf 15101075613)) (node (lf 97926681115941660810297348) (lf 9298167915131978907694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040943819) (lf 138005085077620) (lf 16040943819) (lf 16040943819)) (node (lf 3252619) (lf 140753058463824) (lf 3252619) (lf 3252619))) (node (node (lf 11745468587) (lf 1080962877219045406) (lf 11745468587) (lf 11745468587)) (node (lf 1062962225558880396) (lf 8265105215404137693238) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153054011731804336) (lf 138001997496390) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 1008895937332641822))) (node (node (node (lf 900812293645844612) (lf 900827140743299136) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 99517816152213) (lf 963880282695057480) (lf 99517816152213) (lf 99517816152213)) (node (lf 16980353229) (lf 9372081014206750490710) (lf 16980353229) (lf 16980353229)) (node (lf 141304358953199) (lf 747675608838094862) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 810733704834072708) (lf 6641539521041959993372) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058205) (lf 1135001672419541036) (lf 12685058205) (lf 12685058205)) (node (lf 16443547813) (lf 738675560569667598) (lf 16443547813) (lf 16443547813)) (node (lf 3522875) (lf 1044925280483409956) (lf 3522875) (lf 3522875))) (node (node (lf 95119098552453) (lf 131951865004060) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 9298023803242437673012) (lf 15503794375) (lf 15503794375)) (node (lf 139104396091621) (lf 1130537657895387172) (lf 139104396091621) (lf 139104396091621)) (lf 734173611149213724)) (node (node (lf 97318390243469) (lf 9371810767442782191646) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 9371846814931498893376) (lf 53331750395977) (lf 53331750395977)) (node (lf 16980549875) (lf 138005219033168) (lf 16980549875) (lf 16980549875)) (lf 112161461657676)))) (node (node (node (node (lf 1597573) (lf 900814494413422636) (lf 1597573) (lf 1597573)) (node (lf 131404458762415) (lf 1080987066475216926) (lf 131404458762415) (lf 131404458762415)) (node (lf 1108003719927611542) (lf 9372081002112122585152) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781943) (lf 10067542152) (lf 16577781943) (lf 16577781943))) (node (node (lf 112710479093893) (lf 1135017070347386952) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107989974220161174) (lf 138554572603516) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1843297) (lf 107762542510148) (lf 1843297) (lf 1843297)) (node (lf 17249050817) (lf 90169886244900) (lf 17249050817) (lf 17249050817))) (node (node (lf 253979) (lf 7895981168451274506268) (lf 253979) (lf 253979)) (node (lf 17114341567) (lf 8264961095818015064110) (lf 17114341567) (lf 17114341567)) (node (lf 16577781959) (lf 10403102868) (lf 16577781959) (lf 16577781959)) (node (lf 3375445) (lf 8707746005082144538672) (lf 3375445) (lf 3375445))) (node (node (lf 100617059377319) (lf 963862689837924382) (lf 100617059377319) (lf 100617059377319)) (node (lf 128106595147913) (lf 1080987067951611956) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203907735787) (lf 1130511270421233712) (lf 140203907735787) (lf 140203907735787)) (lf 107212853379100))) (node (node (node (lf 10000343173) (lf 900827139535339566) (lf 10000343173) (lf 10000343173)) (node (lf 132503030849709) (lf 819750800967778350) (lf 132503030849709) (lf 132503030849709)) (node (lf 1810643) (lf 1135039060915486792) (lf 1810643) (lf 1810643)) (node (lf 16510779624) (lf 107761266982980) (lf 16510779624) (lf 16510779624))) (node (node (lf 1302671) (lf 16107462740) (lf 1302671) (lf 1302671)) (node (lf 2056381) (lf 9297969755648862617644) (lf 2056381) (lf 2056381)) (node (lf 1990887) (lf 17181925512) (lf 1990887) (lf 1990887)) (node (lf 3391773) (lf 135249863295056) (lf 3391773) (lf 3391773))) (node (node (lf 10551960982613777399822) (lf 1080962877084827676) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 565315) (lf 7896125293534955274286) (lf 565315) (lf 565315)) (node (lf 132506789388457) (lf 138005219278966) (lf 132506789388457) (lf 132506789388457)) (node (lf 3228009) (lf 1062957271447371844) (lf 3228009) (lf 3228009))) (node (node (lf 128104984289447) (lf 7379481342685233922078) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162635) (lf 8265042165009354391606) (lf 59928820162635) (lf 59928820162635)) (node (lf 141303419363565) (lf 107762542051396) (lf 141303419363565) (lf 141303419363565)) (lf 878297595452440606))) (node (node (node (lf 13355786375) (lf 1144013272338382900) (lf 13355786375) (lf 13355786375)) (node (lf 8855301943827497320616) (lf 1144013272673927220) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 6510321741) (lf 131955757334612) (lf 6510321741) (lf 6510321741)) (node (lf 141304224653501) (lf 1153011673955860492) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 11879424137) (lf 1135030262339436640) (lf 11879424137) (lf 11879424137)) (node (lf 8389140541) (lf 9371810775139363586092) (lf 8389140541) (lf 8389140541)) (node (lf 7315693605) (lf 85221547048972) (lf 7315693605) (lf 7315693605)) (node (lf 3227943) (lf 127553416003664) (lf 3227943) (lf 3227943))) (node (node (lf 319523) (lf 900805693018800156) (lf 319523) (lf 319523)) (node (lf 125907571875973) (lf 9372080992216517935150) (lf 125907571875973) (lf 125907571875973)) (node (lf 68726792478797) (lf 792723704772952100) (lf 68726792478797) (lf 68726792478797)) (node (lf 3219847) (lf 9076861061328427384936) (lf 3219847) (lf 3219847))) (node (node (lf 15772016811) (lf 819741999237611550) (lf 15772016811) (lf 15772016811)) (node (lf 16040681671) (lf 1080987068085829686) (lf 16040681671) (lf 16040681671)) (node (lf 16577896691) (lf 1130533262130511942) (lf 16577896691) (lf 16577896691)) (lf 1134996726899245086))) (node (node (node (lf 11476770955) (lf 1008911880586788928) (lf 11476770955) (lf 11476770955)) (node (lf 846776247694688404) (lf 1144024267790205000) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1826911) (lf 1144052859924365436) (lf 1826911) (lf 1826911)) (node (lf 9445881521099734106302) (lf 882783597659455502) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 810733704834072708) (lf 8264852999531353325596) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980091037) (lf 9298122878036193493036) (lf 16980091037) (lf 16980091037)) (node (lf 7449944167) (lf 882790748645785614) (lf 7449944167) (lf 7449944167)) (node (lf 3473729) (lf 1107975676206120996) (lf 3473729) (lf 3473729))) (node (node (lf 125905424130181) (lf 1080981568782778396) (lf 125905424130181) (lf 125905424130181)) (node (lf 14430036103) (lf 7896107282434980642868) (lf 14430036103) (lf 14430036103)) (node (lf 139104396091565) (lf 1130500274633703462) (lf 139104396091565) (lf 139104396091565)) (lf 878296495806578716)) (node (node (lf 6936768500368374268044) (lf 8265042151815214858270) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1080976073640476736) (lf 1728595) (lf 1728595)) (node (lf 16980549813) (lf 1130533264412213352) (lf 16980549813) (lf 16980549813)) (lf 117659019796566)))) (node (node (node (node (lf 1597575) (lf 94568939421740) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651750) (lf 1144046257351671838) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839167561) (lf 9298077857433082495048) (lf 5839167561) (lf 5839167561)) (node (lf 135805995245751) (lf 129752305303660) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1171471) (lf 112163272949836) (lf 1171471) (lf 1171471)) (node (lf 4362526773) (lf 7379481350381815316524) (lf 4362526773) (lf 4362526773)) (node (lf 17248821469) (lf 10402988112) (lf 17248821469) (lf 17248821469)) (node (lf 17248952513) (lf 882802293920530480) (lf 17248952513) (lf 17248952513))) (node (node (lf 1269899) (lf 9371720694350722990108) (lf 1269899) (lf 1269899)) (node (lf 12819226783) (lf 7896071250339426730030) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 96767426330672) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 140749300170800) (lf 3318163) (lf 3318163))) (node (node (lf 127005875314855) (lf 6420241643651337650206) (lf 127005875314855) (lf 127005875314855)) (node (lf 1044945627757707400) (lf 1144046258828066868) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175194343) (lf 138000521101360) (lf 16175194343) (lf 16175194343)) (lf 131952335355932))) (node (node (node (lf 11074117765) (lf 1008901984982138926) (lf 11074117765) (lf 11074117765)) (node (lf 12953460911) (lf 963865989043896366) (lf 12953460911) (lf 12953460911)) (node (lf 1827027) (lf 1008918473160163404) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 1044943974328762438) (lf 1024123) (lf 1024123))) (node (node (lf 11745222795) (lf 138546787287107) (lf 11745222795) (lf 11745222795)) (node (lf 2056383) (lf 819749695819005996) (lf 2056383) (lf 2056383)) (node (lf 1925315) (lf 137998642544652) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 90170020462628) (lf 3359007) (lf 3359007))) (node (node (lf 8191210140077751713934) (lf 7896026204447548293148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 9371864819434403758126) (lf 1614019) (lf 1614019)) (node (lf 16175145129) (lf 96767426347056) (lf 16175145129) (lf 16175145129)) (node (lf 3309933) (lf 9076861041537218084932) (lf 3309933) (lf 3309933))) (node (node (lf 128104984289417) (lf 8264925058224903012382) (lf 128104984289417) (lf 128104984289417)) (node (lf 59928551661581) (lf 918834385179476022) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419363505) (lf 1062957274601717828) (lf 141303419363505) (lf 141303419363505)) (lf 864780749256523806))) (node (node (node (lf 11208417415) (lf 1008906378532118582) (lf 11208417415) (lf 11208417415)) (node (lf 12148170899) (lf 131953610522678) (lf 12148170899) (lf 12148170899)) (node (lf 8389369941) (lf 1135030259721961556) (lf 8389369941) (lf 8389369941)) (node (lf 9445872513899808129212) (lf 1153029266142167052) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10134659219) (lf 139654084190334) (lf 10134659219) (lf 10134659219)) (node (lf 4094009373) (lf 1080973873275011116) (lf 4094009373) (lf 4094009373)) (node (lf 15906709733) (lf 1062934733606715404) (lf 15906709733) (lf 15906709733)) (node (lf 3457325) (lf 747687703466000420) (lf 3457325) (lf 3457325))) (node (node (lf 1368227) (lf 9298059818845317169180) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 7896026217641687826484) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13429788191944845590572) (lf 891802896575283236) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3473789)) (node (node (lf 26941055082509) (lf 9297978755151535980574) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040648847) (lf 1144046258962284598) (lf 16040648847) (lf 16040648847)) (node (lf 16309182643) (lf 140754334302278) (lf 16309182643) (lf 16309182643)) (lf 107213927809068))) (node (node (node (lf 42334217805837) (lf 1135012667535679552) (lf 42334217805837) (lf 42334217805837)) (node (lf 9002857884217955877012) (lf 117659019165780) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8523604055) (lf 85221681725454) (lf 8523604055) (lf 8523604055)) (node (lf 17249067261) (lf 891790796914212878) (lf 17249067261) (lf 17249067261))) (node (node (lf 118209782145171) (lf 864783497901375516) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592303) (lf 9371954890327439704108) (lf 4362592303) (lf 4362592303)) (node (lf 7449927751) (lf 85221681266702) (lf 7449927751) (lf 7449927751)) (node (lf 3178821) (lf 1153018272770555942) (lf 3178821) (lf 3178821))) (node (node (lf 6641602578041397330052) (lf 9298167905236374257692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453701) (lf 9371846808334429126708) (lf 44535120453701) (lf 44535120453701)) (node (lf 130307497500845) (lf 1130512369261789222) (lf 130307497500845) (lf 130307497500845)) (lf 878300893853155356)) (node (node (lf 8707709974640019669132) (lf 918821191039942686) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1089988771729391762) (lf 131954280923200) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023543) (lf 140754334580840) (lf 2023543) (lf 2023543)) (lf 16107503651))))) (node (node (node (node (node (lf 286725) (lf 139649252048963) (lf 286725) (lf 286725)) (node (lf 26941189316623) (lf 131951999221790) (lf 26941189316623) (lf 26941189316623)) (node (lf 7986667591) (lf 9298122889031309770816) (lf 7986667591) (lf 7986667591)) (node (lf 17114783987) (lf 1130538762238869612) (lf 17114783987) (lf 17114783987))) (node (node (lf 10537246853) (lf 109956800512067) (lf 10537246853) (lf 10537246853)) (node (lf 7986405415) (lf 1008923975550238806) (lf 7986405415) (lf 7986405415)) (node (lf 17114603743) (lf 16845553800) (lf 17114603743) (lf 17114603743)) (node (lf 17249067233) (lf 1153052356020912142) (lf 17249067233) (lf 17249067233))) (node (node (lf 819742003734659206) (lf 131952670900252) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8523341879) (lf 7084360467899201519662) (lf 8523341879) (lf 8523341879)) (node (lf 16040927463) (lf 1130533258372415502) (lf 16040927463) (lf 16040927463)) (node (lf 3162439) (lf 1071947978161913894) (lf 3162439) (lf 3162439))) (node (node (lf 1368103) (lf 774711505488019486) (lf 1368103) (lf 1368103)) (node (lf 7047028807) (lf 1008905279020630068) (lf 7047028807) (lf 7047028807)) (node (lf 9298240007368015970476) (lf 1062940781927301158) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 878307490923020316))) (node (node (node (lf 1597587) (lf 1135014320024813612) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 900814494748966956) (lf 1450033) (lf 1450033)) (node (lf 6510256201) (lf 1144024264971288648) (lf 6510256201) (lf 6510256201)) (node (lf 17249001717) (lf 17181098120) (lf 17249001717) (lf 17249001717))) (node (node (lf 1215997190170861574) (lf 131955087138892) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 516147) (lf 9297942734051098345516) (lf 516147) (lf 516147)) (node (lf 106994141370981130044981282) (lf 138004548092012) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3514795) (lf 891820488291565636) (lf 3514795) (lf 3514795))) (node (node (lf 10537312397) (lf 9371729701549977747484) (lf 10537312397) (lf 10537312397)) (node (lf 4362575921) (lf 7527172397661583638574) (lf 4362575921) (lf 4362575921)) (node (lf 197919140266056) (lf 16845537360) (lf 197919140266056) (lf 197919140266056)) (node (lf 3539297) (lf 8560181070686570725444) (lf 3539297) (lf 3539297))) (node (node (lf 8486285992611741450374) (lf 7895981169550786134046) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679563) (lf 7896071254737473241142) (lf 1679563) (lf 1679563)) (node (lf 17114718443) (lf 1098975076504469552) (lf 17114718443) (lf 17114718443)) (lf 1144003926019784732))) (node (node (node (lf 1105927) (lf 98966985932852) (lf 1105927) (lf 1105927)) (node (lf 12953460909) (lf 864790095776448564) (lf 12953460909) (lf 12953460909)) (node (lf 2056403) (lf 1080987069562224716) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 140753327161452) (lf 2056427) (lf 2056427))) (node (node (lf 9597722761) (lf 131955757334595) (lf 9597722761) (lf 9597722761)) (node (lf 2056363) (lf 9371765739143089799212) (lf 2056363) (lf 2056363)) (node (lf 1876069) (lf 1130494775330652172) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 891820488425783364) (lf 3195173) (lf 3195173))) (node (node (lf 1843359) (lf 7379562406379015110684) (lf 1843359) (lf 1843359)) (node (lf 46734412161093) (lf 1080981569990737966) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040960235) (lf 138004279771240) (lf 16040960235) (lf 16040960235)) (node (lf 3195253) (lf 140750776565830) (lf 3195253) (lf 3195253))) (node (node (lf 1044931881915957384) (lf 7527082316872943042590) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 130305886822541) (lf 1008906378532257846) (lf 130305886822541) (lf 130305886822541)) (node (lf 9445818464107210014896) (lf 1130538759554515012) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 963859941058854942))) (node (node (node (lf 11342520453) (lf 1144014371850010678) (lf 11342520453) (lf 11342520453)) (node (lf 8929043885775664726162) (lf 1144019869743693888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 15101305037) (lf 9298167937122211463254) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544902398014) (lf 81373390569486) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7748434236364146507923) (lf 756691609286066204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559197) (lf 963864884029325356) (lf 12953559197) (lf 12953559197)) (node (lf 15906676933) (lf 140754333827084) (lf 15906676933) (lf 15906676933)) (node (lf 3359035) (lf 882795692287361060) (lf 3359035) (lf 3359035))) (node (node (lf 10773348923200854310916) (lf 9298077833243826683932) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12027736542807803314182) (lf 864790090139303988) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 139104127639757) (lf 1130531060825522212) (lf 139104127639757) (lf 139104127639757)) (lf 3408255)) (node (node (lf 90673421238059478307651596) (lf 8265006123018195828766) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130856783528078) (lf 8265042170506912530496) (lf 130856783528078) (lf 130856783528078)) (node (lf 68727329169461) (lf 130852286480464) (lf 68727329169461) (lf 68727329169461)) (lf 107215269986368)))) (node (node (node (node (lf 1138821) (lf 810742501865848876) (lf 1138821) (lf 1138821)) (node (lf 91277957943850287122169894) (lf 1080981568916996126) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1108007568553951430) (lf 9371954901322555981888) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 17114783959) (lf 1130538762775740532) (lf 17114783959) (lf 17114783959))) (node (node (lf 13758603405) (lf 1008916280780783688) (lf 13758603405) (lf 13758603405)) (node (lf 135801968320663) (lf 131956429095008) (lf 135801968320663) (lf 135801968320663)) (node (lf 2089183) (lf 137999850471462) (lf 2089183) (lf 2089183)) (node (lf 141304358772929) (lf 10067542096) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 963870386419851398) (lf 7084324429206577840156) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575607) (lf 7379517380278345973806) (lf 12953575607) (lf 12953575607)) (node (lf 16577847527) (lf 1130538755930636302) (lf 16577847527) (lf 16577847527)) (node (lf 3178833) (lf 7305793455477668479024) (lf 3178833) (lf 3178833))) (node (node (lf 10847144907794593103878) (lf 900812295054622750) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7047094345) (lf 1080981570393391156) (lf 7047094345) (lf 7047094345)) (node (lf 69826438324271) (lf 1130537658029604902) (lf 69826438324271) (lf 69826438324271)) (lf 918841536836894748))) (node (node (node (lf 4630618117) (lf 864786796906020910) (lf 4630618117) (lf 4630618117)) (node (lf 97318524526761) (lf 1008900885806055468) (lf 97318524526761) (lf 97318524526761)) (node (lf 778267) (lf 1080987069293789256) (lf 778267) (lf 778267)) (node (lf 140753999134952) (lf 91268592566310) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 11745222791) (lf 117660831105108) (lf 11745222791) (lf 11745222791)) (node (lf 1548467) (lf 810742496564248620) (lf 1548467) (lf 1548467)) (node (lf 1876163) (lf 138005084962932) (lf 1876163) (lf 1876163)) (node (lf 3162383) (lf 1107993270405742660) (lf 3162383) (lf 3162383))) (node (node (lf 1288063580369010702) (lf 7527082315773431414812) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 17248559293) (lf 9298059828740921819182) (lf 17248559293) (lf 17248559293)) (node (lf 15638257865) (lf 138004548190316) (lf 15638257865) (lf 15638257865)) (node (lf 3342691) (lf 9076689904751377694788) (lf 3342691) (lf 3342691))) (node (node (lf 92919941079177) (lf 6641611579735509680158) (lf 92919941079177) (lf 92919941079177)) (node (lf 1663115) (lf 7527172402059630149686) (lf 1663115) (lf 1663115)) (node (lf 17114718383) (lf 140754334122032) (lf 17114718383) (lf 17114718383)) (lf 92369916772382))) (node (node (node (lf 9597689991) (lf 131953476263988) (lf 9597689991) (lf 9597689991)) (node (lf 132504104607913) (lf 1008905283852566580) (lf 132504104607913) (lf 132504104607913)) (node (lf 9224371956932425629850) (lf 1144046260438679628) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 14020088513050138345532) (lf 81373256351756) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11879440521) (lf 131956429054048) (lf 11879440521) (lf 11879440521)) (node (lf 4362575925) (lf 8265006130714777223212) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 1130511268005314572) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 140750642921540) (lf 3326245) (lf 3326245))) (node (node (lf 1843393) (lf 8265006121918684200988) (lf 1843393) (lf 1843393)) (node (lf 97926681115943859833552900) (lf 9371954891426951331886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040943787) (lf 138005219295350) (lf 16040943787) (lf 16040943787)) (node (lf 3277175) (lf 1108015258624950352) (lf 3277175) (lf 3277175))) (node (node (lf 11611234443) (lf 9297969747952281223198) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097464460) (lf 1080981570527608886) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1153054011597586608) (lf 1044943975603830854) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 1008893184392585246))) (node (node (node (lf 1138699) (lf 918839888039215168) (lf 1138699) (lf 1138699)) (node (lf 103915996881045) (lf 1008916278968844360) (lf 103915996881045) (lf 103915996881045)) (node (lf 14832738461) (lf 1135039062526099552) (lf 14832738461) (lf 14832738461)) (node (lf 141304358887615) (lf 1153012773601722382) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 85771907383428) (lf 7379409283991684235292) (lf 85771907383428) (lf 85771907383428)) (node (lf 16980091061) (lf 1144008871808499756) (lf 16980091061) (lf 16980091061)) (node (lf 15369543845) (lf 1130493675953225742) (lf 15369543845) (lf 15369543845)) (node (lf 3350935) (lf 1062939679261327396) (lf 3350935) (lf 3350935))) (node (node (lf 125905692598437) (lf 1134992876326518812) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 9371810779537410097204) (lf 13490512007) (lf 13490512007)) (node (lf 132507057823949) (lf 1130538757407031332) (lf 132507057823949) (lf 132507057823949)) (lf 878288799225069596)) (node (node (lf 130304007577765) (lf 7527172388865490616350) (lf 130304007577765) (lf 130304007577765)) (node (lf 184723389907016) (lf 918839882737614912) (lf 184723389907016) (lf 184723389907016)) (node (lf 16443662517) (lf 17180524571) (lf 16443662517) (lf 16443662517)) (lf 112163273637964)))) (node (node (node (node (lf 1138823) (lf 900827139401121836) (lf 1138823) (lf 1138823)) (node (lf 131403384971431) (lf 9298167906335885885470) (lf 131403384971431) (lf 131403384971431)) (node (lf 1108007568553853078) (lf 918844280784126024) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577650871) (lf 96766956470320) (lf 16577650871) (lf 16577650871))) (node (node (lf 112711552835717) (lf 1144024264971190339) (lf 112711552835717) (lf 112711552835717)) (node (lf 1107986125593821334) (lf 139654084231294) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510338129) (lf 138001863737412) (lf 6510338129) (lf 6510338129)) (node (lf 141304224686305) (lf 1062939681945911332) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 1286299) (lf 8264916049926136627228) (lf 1286299) (lf 1286299)) (node (lf 12819292335) (lf 9371765740242601426990) (lf 12819292335) (lf 12819292335)) (node (lf 16577781927) (lf 16845553812) (lf 16577781927) (lf 16577781927)) (node (lf 3359067) (lf 1044931877553176624) (lf 3359067) (lf 3359067))) (node (node (lf 96218610196615) (lf 1008898686111711262) (lf 96218610196615) (lf 96218610196615)) (node (lf 128106595131529) (lf 9298167918430513791028) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194347) (lf 891809493645049904) (lf 16175194347) (lf 16175194347)) (lf 963856087936163868))) (node (node (node (lf 11074084997) (lf 918829992434565166) (lf 11074084997) (lf 11074084997)) (node (lf 106114751783081) (lf 864786797241565230) (lf 106114751783081) (lf 106114751783081)) (node (lf 1810635) (lf 1144046260170244168) (lf 1810635) (lf 1810635)) (node (lf 17181884648) (lf 1044942874817134660) (lf 17181884648) (lf 17181884648))) (node (node (lf 1433743) (lf 16106815555) (lf 1433743) (lf 1433743)) (node (lf 1564851) (lf 9371756731943835041836) (lf 1564851) (lf 1564851)) (node (lf 1892547) (lf 698136016963354636) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 17181081680) (lf 3473693) (lf 3473693))) (node (node (lf 10671546511) (lf 9297969746852769595420) (lf 10671546511) (lf 10671546511)) (node (lf 581699) (lf 8265060175009817395246) (lf 581699) (lf 581699)) (node (lf 15638241481) (lf 17181925524) (lf 15638241481) (lf 15638241481)) (node (lf 3309929) (lf 1098986069003206724) (lf 3309929) (lf 3309929))) (node (node (lf 128104447402121) (lf 7527055295275178770462) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 1080973873946099766) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192107185) (lf 138001863278660) (lf 132507192107185) (lf 132507192107185)) (lf 810737553727979550))) (node (node (node (lf 10134610055) (lf 864791194952532022) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 900819992307105846) (lf 1466419) (lf 1466419)) (node (lf 8389402717) (lf 1135024762163740756) (lf 8389402717) (lf 8389402717)) (node (lf 9445872513900345131228) (lf 792710505600253964) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1450125) (lf 1135030259721961539) (lf 1450125) (lf 1450125)) (node (lf 4094074925) (lf 7527172396562072010796) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 137998105182220) (lf 7852564549) (lf 7852564549)) (node (lf 3260711) (lf 17181098064) (lf 3260711) (lf 3260711))) (node (node (lf 352291) (lf 7896107269240841109532) (lf 352291) (lf 352291)) (node (lf 125907840311429) (lf 7084369478396991160372) (lf 125907840311429) (lf 125907840311429)) (node (lf 68726792478765) (lf 1130500274499485732) (lf 68726792478765) (lf 68726792478765)) (lf 3375485)) (node (node (lf 15771984011) (lf 7896026205547059920926) (lf 15771984011) (lf 15771984011)) (node (lf 13624729743) (lf 9298167919530025418806) (lf 13624729743) (lf 13624729743)) (node (lf 16443662547) (lf 1130534361642156102) (lf 16443662547) (lf 16443662547)) (lf 1135014319085289502))) (node (node (node (lf 11476787339) (lf 1008911876090257472) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675319574692) (lf 112161461010508) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 6510338135) (lf 138004279394331) (lf 6510338135) (lf 6510338135)) (node (lf 9445881521099733975230) (lf 8560172033800502018062) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 98966516703364) (lf 1080950782456741916) (lf 98966516703364) (lf 98966516703364)) (node (lf 9298023808193998979228) (lf 9371909854331165917228) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 7986815079) (lf 1130511268139532302) (lf 7986815079) (lf 7986815079)) (node (lf 3506497) (lf 140748494864420) (lf 3506497) (lf 3506497))) (node (node (lf 99517413499013) (lf 9298122869240100470812) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 8265042163909842763828) (lf 15503777927) (lf 15503777927)) (node (lf 132507057627309) (lf 882796796832153638) (lf 132507057627309) (lf 132507057627309)) (lf 783715955829489692)) (node (node (lf 8707709976289488486564) (lf 1080973872335487006) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16309215443) (lf 9298077853035035983936) (lf 16309215443) (lf 16309215443)) (node (lf 16443547829) (lf 1130534363923857512) (lf 16443547829) (lf 16443547829)) (lf 117660831776854)))) (node (node (node (node (lf 1204363) (lf 1008900885470511148) (lf 1204363) (lf 1204363)) (node (lf 8781442908838841073806) (lf 9372080983420424912926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 712789) (lf 963880277192114248) (lf 712789) (lf 712789)) (node (lf 140204310323415) (lf 17181081736) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 9961448981879698046982) (lf 963882476215304259) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 450613) (lf 783720898799976492) (lf 450613) (lf 450613)) (node (lf 140752589668572) (lf 16845439056) (lf 140752589668572) (lf 140752589668572)) (node (lf 17248821441) (lf 96766956011568) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 6715398554930970476572) (lf 1286173) (lf 1286173)) (node (lf 17114325167) (lf 8265006131814288850990) (lf 17114325167) (lf 17114325167)) (node (lf 1621353597059760200) (lf 138000521658416) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3375457) (lf 9003074054247129382960) (lf 3375457) (lf 3375457))) (node (node (lf 127004935774343) (lf 6641602572536254922782) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044945627757707400) (lf 9372080995515052818484) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 132507192058031) (lf 1044931880975925296) (lf 132507192058031) (lf 132507192058031)) (lf 131951864864796))) (node (node (node (lf 13221601413) (lf 131953073610798) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607919) (lf 1008901985317683246) (lf 132504104607919) (lf 132504104607919)) (node (lf 1827019) (lf 131955086229580) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 140750777024582) (lf 1040507) (lf 1040507))) (node (node (lf 96217938911367) (lf 139646433132611) (lf 96217938911367) (lf 96217938911367)) (node (lf 1466539) (lf 7896026213243641315372) (lf 1466539) (lf 1466539)) (node (lf 1925283) (lf 137998776762380) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 792724803949035558) (lf 3408159) (lf 3408159))) (node (node (lf 1302685) (lf 8264961085922410414108) (lf 1302685) (lf 1302685)) (node (lf 1630403) (lf 963865983540953134) (lf 1630403) (lf 1630403)) (node (lf 132506789159081) (lf 138000521674800) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162479) (lf 1044943972181082182) (lf 3162479) (lf 3162479))) (node (node (lf 792726454291169416) (lf 1080959578684112926) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 130305886871749) (lf 8265060179407863906358) (lf 130305886871749) (lf 130305886871749)) (node (lf 141303419347177) (lf 1130533261996294212) (lf 141303419347177) (lf 141303419347177)) (lf 864777994370547742))) (node (node (node (lf 13355901063) (lf 131953610481718) (lf 13355901063) (lf 13355901063)) (node (lf 16308936883) (lf 900825489865244736) (lf 16308936883) (lf 16308936883)) (node (lf 6241820701) (lf 138554572243028) (lf 6241820701) (lf 6241820701)) (node (lf 9335178535360133824700) (lf 1062926485121794060) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 12013707411) (lf 139654084452478) (lf 12013707411) (lf 12013707411)) (node (lf 8389107757) (lf 9298059827641410191404) (lf 8389107757) (lf 8389107757)) (node (lf 16443580645) (lf 1130533258238197772) (lf 16443580645) (lf 16443580645)) (node (lf 3359023) (lf 792723699739787300) (lf 3359023) (lf 3359023))) (node (node (lf 1400995) (lf 9371846795140289593372) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 8264961099116549947444) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429720636300764741676) (lf 1130512369127571492) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3506557)) (node (node (lf 59926672416805) (lf 9371765731446508404766) (lf 59926672416805) (lf 59926672416805)) (node (lf 16040845455) (lf 9372080996614564446262) (lf 16040845455) (lf 16040845455)) (node (lf 9224480056519836713138) (lf 127553751547984) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 95668787241006))) (node (node (node (lf 9887797121270128132100) (lf 1144019869408149568) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1098981675319459988) (lf 123156577386580) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6376054815) (lf 137998239858702) (lf 6376054815) (lf 6376054815)) (node (lf 141304359002353) (lf 1062927584633421838) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 100615985488007) (lf 900812294920405020) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592287) (lf 1135039059036438572) (lf 4362592287) (lf 4362592287)) (node (lf 7449927719) (lf 137998239399950) (lf 7449927719) (lf 7449927719)) (node (lf 3195205) (lf 7305793449980110340134) (lf 3195205) (lf 3195205))) (node (node (lf 8412526040113757855906) (lf 9371954881531346681884) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4899528773) (lf 918833285667848244) (lf 4899528773) (lf 4899528773)) (node (lf 139104127393965) (lf 91269867634726) (lf 139104127393965) (lf 139104127393965)) (lf 819744752848519196)) (node (node (lf 8707709976289488437388) (lf 8265060166213724373022) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7852433491) (lf 1135012667535818816) (lf 7852433491) (lf 7852433491)) (node (lf 69826975260759) (lf 1071986464089030764) (lf 69826975260759) (lf 69826975260759)) (lf 16107503779))))) (node (node (node (node (node (lf 90119) (lf 139651064332414) (lf 90119) (lf 90119)) (node (lf 61026184060967) (lf 1134993975838146590) (lf 61026184060967) (lf 61026184060967)) (node (lf 118211661586583) (lf 9371909865326282195008) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 140754334613612) (lf 16577880279) (lf 16577880279))) (node (node (lf 11610988677) (lf 109964249694280) (lf 11610988677) (lf 11610988677)) (node (lf 65424633258023) (lf 131955758006358) (lf 65424633258023) (lf 65424633258023)) (node (lf 1827031) (lf 90170356465700) (lf 1827031) (lf 1827031)) (node (lf 17249067201) (lf 91269532647462) (lf 17249067201) (lf 17249067201))) (node (node (lf 963857191810515078) (lf 1134999475544096796) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 4228243487) (lf 7896017207143898185774) (lf 4228243487) (lf 4228243487)) (node (lf 16577798375) (lf 1071941932995690510) (lf 16577798375) (lf 16577798375)) (node (lf 3227975) (lf 140748629082150) (lf 3227975) (lf 3227975))) (node (node (lf 30239724199943) (lf 783718704742776862) (lf 30239724199943) (lf 30239724199943)) (node (lf 5436416069) (lf 131953475616820) (lf 5436416069) (lf 5436416069)) (node (lf 9298226494919463764140) (lf 1130533259983028262) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 900805692213452828))) (node (node (node (lf 7158066364012550996100) (lf 1144008874291871788) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 35737416622125) (lf 918828893258481708) (lf 35737416622125) (lf 35737416622125)) (node (lf 794709) (lf 8265105225299742343240) (lf 794709) (lf 794709)) (node (lf 16577896681) (lf 90169080938532) (lf 16577896681) (lf 16577896681))) (node (node (lf 10671480971) (lf 1135019264605519939) (lf 10671480971) (lf 10671480971)) (node (lf 417835) (lf 9371729710346070769708) (lf 417835) (lf 417835)) (node (lf 1892581) (lf 130852286693486) (lf 1892581) (lf 1892581)) (node (lf 3547567) (lf 107762072289348) (lf 3547567) (lf 3547567))) (node (node (lf 14832345237) (lf 6715425576528734748700) (lf 14832345237) (lf 14832345237)) (node (lf 1441187619047702576) (lf 900815588623450158) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 197919140249672) (lf 127553751908456) (lf 197919140249672) (lf 197919140249672)) (node (lf 3162467) (lf 8707755023276515573828) (lf 3162467) (lf 3162467))) (node (node (lf 8486322021408760414342) (lf 8264916051025648255006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15772262603) (lf 8265006136212335362102) (lf 15772262603) (lf 15772262603)) (node (lf 16040943791) (lf 1130537658700693552) (lf 16040943791) (lf 16040943791)) (lf 1144000075715338268))) (node (node (node (lf 2617368583) (lf 98961684193332) (lf 2617368583) (lf 2617368583)) (node (lf 132504104607917) (lf 900818892795478068) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728667) (lf 9298167931624653324364) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 140753461379182) (lf 2072701) (lf 2072701))) (node (node (lf 1171597) (lf 1135024764781297750) (lf 1171597) (lf 1171597)) (node (lf 2056347) (lf 7379562415175108132908) (lf 2056347) (lf 2056347)) (node (lf 7315726437) (lf 792718755963994124) (lf 7315726437) (lf 7315726437)) (node (lf 3227941) (lf 107762206507076) (lf 3227941) (lf 3227941))) (node (node (lf 1581213) (lf 7527136358968959959068) (lf 1581213) (lf 1581213)) (node (lf 97926681115943860034904130) (lf 9298122879135705120814) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15906726091) (lf 138004548206700) (lf 15906726091) (lf 15906726091)) (node (lf 3277173) (lf 9076861042636729712710) (lf 3277173) (lf 3277173))) (node (node (lf 1044931881915941000) (lf 810734799982854174) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1062970472097464516) (lf 131953609834550) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1085498367919587504) (lf 140754334285892) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 963857187447791646))) (node (node (node (lf 13490004101) (lf 1144014369366499382) (lf 13490004101) (lf 13490004101)) (node (lf 1482805) (lf 918844286421270600) (lf 1482805) (lf 1482805)) (node (lf 16980386013) (lf 9371954913417183887446) (lf 16980386013) (lf 16980386013)) (node (lf 14093884496544365527102) (lf 140747555848206) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 99516339626131) (lf 6346391615862070296604) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980123837) (lf 1008900880974118956) (lf 16980123837) (lf 16980123837)) (node (lf 15906676901) (lf 137998642561038) (lf 15906676901) (lf 15906676901)) (node (lf 3391803) (lf 8707745998485074772004) (lf 3391803) (lf 3391803))) (node (node (lf 10773348927598900822020) (lf 963856087936303132) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 98531217821732469624815622) (lf 8265006135112823734324) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139104127639725) (lf 1062939682415673380) (lf 139104127639725) (lf 139104127639725)) (lf 3506559)) (node (node (lf 130304007577771) (lf 1080969474288910366) (lf 130304007577771) (lf 130304007577771)) (node (lf 130856783495310) (lf 1080973874617188416) (lf 130856783495310) (lf 130856783495310)) (node (lf 13724936101522781798484) (lf 138004682096720) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 109962438402120)))) (node (node (node (node (lf 1204357) (lf 819749701120606252) (lf 1204357) (lf 1204357)) (node (lf 97318524477583) (lf 9298122870339612098590) (lf 97318524477583) (lf 97318524477583)) (node (lf 999917328870719638) (lf 1135039060378615872) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 17114783927) (lf 140754334695542) (lf 17114783927) (lf 17114783927))) (node (node (lf 13758734477) (lf 131954817695811) (lf 13758734477) (lf 13758734477)) (node (lf 855784546461073558) (lf 1135030262674980960) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1826975) (lf 96767426232368) (lf 1826975) (lf 1826975)) (node (lf 17249050865) (lf 129752439619692) (lf 17249050865) (lf 17249050865))) (node (node (lf 7896026205551422750854) (lf 7379472334386467536924) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575599) (lf 819750795330633774) (lf 12953575599) (lf 12953575599)) (node (lf 16040911047) (lf 140747891392526) (lf 16040911047) (lf 16040911047)) (node (lf 3211601) (lf 882802289357127728) (lf 3211601) (lf 3211601))) (node (node (lf 10847144912192639614982) (lf 918826693564137502) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147973) (lf 9298122882434240004148) (lf 128106595147973) (lf 128106595147973)) (node (lf 69826438291503) (lf 140754334040102) (lf 69826438291503) (lf 69826438291503)) (lf 89620667334684))) (node (node (node (lf 4630814725) (lf 878307492130979886) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783085) (lf 131952939434028) (lf 106114751783085) (lf 106114751783085)) (node (lf 104576584825608356753915930) (lf 9298167929425630068808) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140753999134952) (lf 140748629540902) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1171591) (lf 123156241842260) (lf 1171591) (lf 1171591)) (node (lf 1548459) (lf 8264952087519248678956) (lf 1548459) (lf 1548459)) (node (lf 1876131) (lf 138005219180662) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 140750642905156) (lf 3244303) (lf 3244303))) (node (node (lf 1288081172555055118) (lf 7896017197248293535772) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 17248559281) (lf 9371846805035894243374) (lf 17248559281) (lf 17248559281)) (node (lf 15638257833) (lf 130852286791790) (lf 15638257833) (lf 15638257833)) (node (lf 3178857) (lf 1153030369411907652) (lf 3178857) (lf 3178857))) (node (node (lf 128104447402149) (lf 6715398556030482104350) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772246155) (lf 900819986669961270) (lf 15772246155) (lf 15772246155)) (node (lf 9372026984762366017710) (lf 891820488761327684) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 774708756708950046))) (node (node (node (lf 10134560903) (lf 131954483036212) (lf 10134560903) (lf 10134560903)) (node (lf 16174686377) (lf 131953476304948) (lf 16174686377) (lf 16174686377)) (node (lf 1810525) (lf 9372081008709192351820) (lf 1810525) (lf 1810525)) (node (lf 114852565098911132447113276) (lf 140747555831820) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1450127) (lf 131956428505155) (lf 1450127) (lf 1450127)) (node (lf 4362575917) (lf 1080969475228434476) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 891797947766325260) (lf 7852630117) (lf 7852630117)) (node (lf 3162407) (lf 108861718134854) (lf 3162407) (lf 3162407))) (node (node (lf 123158188507292) (lf 1080969474154692636) (lf 123158188507292) (lf 123158188507292)) (node (lf 125907840344261) (lf 1135039059170656302) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224444023324234301610) (lf 17181925526) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342711) (lf 140753326932048) (lf 3342711) (lf 3342711))) (node (node (lf 15772000427) (lf 7084369466302363254814) (lf 15772000427) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 9298122883533751631926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 1130531063107223622) (lf 7986913395) (lf 7986913395)) (lf 131951999082526))) (node (node (node (lf 1006739467) (lf 105564055699520) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 131954818482248) (lf 134702859460757) (lf 134702859460757)) (node (lf 16980353181) (lf 1144046261780856928) (lf 16980353181) (lf 16980353181)) (node (lf 140204310388927) (lf 1153018271159943182) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 98966516703378) (lf 711654508668895260) (lf 98966516703378) (lf 98966516703378)) (node (lf 12684992669) (lf 8265105209906579554348) (lf 12684992669) (lf 12684992669)) (node (lf 9003074085041038983332) (lf 747682759824424974) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375425) (lf 1071946878650286116) (lf 3375425) (lf 3375425))) (node (node (lf 99517145063557) (lf 1144000075715477532) (lf 99517145063557) (lf 99517145063557)) (node (lf 127008023060679) (lf 7527172400960118521908) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823917) (lf 140754334023716) (lf 132507057823917) (lf 132507057823917)) (lf 92369916755996)) (node (node (lf 130304812916909) (lf 900806792530427934) (lf 130304812916909) (lf 130304812916909)) (node (lf 184724396580936) (lf 7896125303430559924288) (lf 184724396580936) (lf 184724396580936)) (node (lf 139104664576181) (lf 17181925456) (lf 139104664576181) (lf 139104664576181)) (lf 11275624532)))) (node (node (node (node (lf 1204359) (lf 918828892922937388) (lf 1204359) (lf 1204359)) (node (lf 131403384938639) (lf 9371954882630858309662) (lf 131403384938639) (lf 131403384938639)) (node (lf 9076798001593970114710) (lf 8265060189303468556360) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310421719) (lf 107762072748100) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 112711552966797) (lf 1144024269602144328) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220062870) (lf 1144052855092527228) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1585320401457348688) (lf 108862054137926) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 141304224686273) (lf 882796796362391590) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1302683) (lf 1080958479038251036) (lf 1302683) (lf 1302683)) (node (lf 12819292319) (lf 7527136368864564609070) (lf 12819292319) (lf 12819292319)) (node (lf 15503777959) (lf 137999716352036) (lf 15503777959) (lf 15503777959)) (node (lf 3391835) (lf 1062946276331094064) (lf 3391835) (lf 3391835))) (node (node (lf 127005338443943) (lf 131952670916638) (lf 127005338443943) (lf 127005338443943)) (node (lf 127556839325892) (lf 9371954894725486215220) (lf 127556839325892) (lf 127556839325892)) (node (lf 132507192090799) (lf 1130512369932877872) (lf 132507192090799) (lf 132507192090799)) (lf 1008895937198424092))) (node (node (node (lf 13221568645) (lf 918841538044854318) (lf 13221568645) (lf 13221568645)) (node (lf 11879702697) (lf 900815594260594734) (lf 11879702697) (lf 11879702697)) (node (lf 2056413) (lf 9372081006510169096264) (lf 2056413) (lf 2056413)) (node (lf 17181868264) (lf 140750642806852) (lf 17181868264) (lf 17181868264))) (node (node (lf 96217938911371) (lf 16107724884) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564843) (lf 7084369473998944649260) (lf 1564843) (lf 1564843)) (node (lf 1892515) (lf 1130481581190922252) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 1099008061383540844) (lf 3490077) (lf 3490077))) (node (node (lf 12819095703) (lf 7084369465202851627036) (lf 12819095703) (lf 12819095703)) (node (lf 614467) (lf 1080976072432517166) (lf 614467) (lf 614467)) (node (lf 15638241449) (lf 137999716368420) (lf 15638241449) (lf 15638241449)) (node (lf 3195245) (lf 1107993268392165444) (lf 3195245) (lf 3195245))) (node (node (lf 97318121808009) (lf 783713202218582046) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388872717) (lf 9298059833138968330294) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419363561) (lf 1044942876092203076) (lf 141303419363561) (lf 141303419363561)) (lf 819744752982736926))) (node (node (node (lf 11208351879) (lf 100066497560630) (lf 11208351879) (lf 11208351879)) (node (lf 3691421747) (lf 963870387090407478) (lf 3691421747) (lf 3691421747)) (node (lf 6510321693) (lf 1144031961552699476) (lf 6510321693) (lf 6510321693)) (node (lf 9445872513900345131196) (lf 1153018271025725452) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1450121) (lf 1144037459110920259) (lf 1450121) (lf 1450121)) (node (lf 4094074909) (lf 900814489111822380) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 1044920335097200652) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 140753058840680) (lf 3309863) (lf 3309863))) (node (node (lf 417827) (lf 8265042150715703230492) (lf 417827) (lf 417827)) (node (lf 1026932878649893058) (lf 7379517383576880857140) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68726792429645) (lf 882795697320525860) (lf 68726792429645) (lf 68726792429645)) (lf 3391869)) (node (node (lf 8633859947400709554314) (lf 8264961087021922041886) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040845511) (lf 9371954895824997842998) (lf 16040845511) (lf 16040845511)) (node (lf 16577880275) (lf 1130537660177088582) (lf 16577880275) (lf 16577880275)) (lf 1144021518340046878))) (node (node (node (lf 7453250302387237781643) (lf 131954281570368) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1098981675319574676) (lf 1008918477992099916) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8523620447) (lf 85221547507724) (lf 8523620447) (lf 8523620447)) (node (lf 9445881521099197104318) (lf 8707745986390446866446) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 100615985488019) (lf 9297870667660967264284) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564735) (lf 1080987067414741036) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 891797947900542990) (lf 7047274567) (lf 7047274567)) (node (lf 3522881) (lf 9076861023945032040484) (lf 3522881) (lf 3522881))) (node (node (lf 125906229502117) (lf 9371909845535072895004) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 1080973873811882036) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127590605) (lf 1130511269750145062) (lf 139104127590605) (lf 139104127590605)) (lf 878297595318222876)) (node (node (lf 8707655931444491223180) (lf 9298059819944828796958) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 963875879145603136) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461493) (lf 1130537662458789992) (lf 139104664461493) (lf 139104664461493)) (lf 123156577935456)))) (node (node (node (node (lf 1335435) (lf 1008913530458210348) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715651726) (lf 783720904437121068) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 6510272585) (lf 1008916274136907848) (lf 6510272585) (lf 6510272585)) (node (lf 140204310323383) (lf 107762206965828) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1215988393071165446) (lf 1008918477656555596) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 532535) (lf 7895990184446622285868) (lf 532535) (lf 532535)) (node (lf 843877) (lf 127553751810152) (lf 843877) (lf 843877)) (node (lf 9482770506746634698944) (lf 1062946279015678000) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1279072873654468620) (lf 7084333436405832597532) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 17114325151) (lf 1080969475362652206) (lf 17114325151) (lf 17114325151)) (node (lf 197919140266084) (lf 138001863835716) (lf 197919140266084) (lf 197919140266084)) (node (lf 3408225) (lf 9076861030542101807152) (lf 3408225) (lf 3408225))) (node (node (lf 100617059360903) (lf 6715389548831227346974) (lf 100617059360903) (lf 100617059360903)) (node (lf 127556839325832) (lf 7379562420672666271798) (lf 127556839325832) (lf 127556839325832)) (node (lf 17114734831) (lf 1130531061630828592) (lf 17114734831) (lf 17114734831)) (lf 1134996726765027356))) (node (node (node (lf 11074183301) (lf 1144009973803499566) (lf 11074183301) (lf 11074183301)) (node (lf 16174686383) (lf 131953073651758) (lf 16174686383) (lf 16174686383)) (node (lf 2056415) (lf 1135019264605585484) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 127552476479568) (lf 2072827) (lf 2072827))) (node (node (lf 10671480967) (lf 1008923970718318659) (lf 10671480967) (lf 10671480967)) (node (lf 1466523) (lf 8264961094718503436332) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 738675560435449868) (lf 1990851) (lf 1990851)) (node (lf 3490079) (lf 882796796496609318) (lf 3490079) (lf 3490079))) (node (node (lf 12953313437) (lf 1080963976596471836) (lf 12953313437) (lf 12953313437)) (node (lf 1663171) (lf 131953072963630) (lf 1663171) (lf 1663171)) (node (lf 15638012073) (lf 138001863852100) (lf 15638012073) (lf 15638012073)) (node (lf 3285391) (lf 1062958370958999622) (lf 3285391) (lf 3285391))) (node (node (lf 1044931881915957412) (lf 9297942726354516951070) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 112713566560397) (lf 1080976072969388086) (lf 112713566560397) (lf 112713566560397)) (node (lf 141303419347121) (lf 1071964473856475204) (lf 141303419347121) (lf 141303419347121)) (lf 900806791725080606))) (node (node (node (lf 13356032135) (lf 131953609695286) (lf 13356032135) (lf 13356032135)) (node (lf 12282388627) (lf 105564391243840) (lf 12282388627) (lf 12282388627)) (node (lf 8389369933) (lf 139654083887188) (lf 8389369933) (lf 8389369933)) (node (lf 2089087) (lf 140746884251660) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 1144052854756982908) (lf 14161191059) (lf 14161191059)) (node (lf 8389107741) (lf 918828887621337132) (lf 8389107741) (lf 8389107741)) (node (lf 15638241477) (lf 1071941932861472780) (lf 15638241477) (lf 15638241477)) (node (lf 3178801) (lf 8707655926492527198244) (lf 3178801) (lf 3178801))) (node (node (lf 1466531) (lf 918820091528314908) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 1080963978207084596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 139104396091627) (lf 90170356006948) (lf 139104396091627) (lf 139104396091627)) (lf 3539325)) (node (node (lf 59926672416781) (lf 7379562407478526738462) (lf 59926672416781) (lf 59926672416781)) (node (lf 130856783528134) (lf 7527172407557188288576) (lf 130856783528134) (lf 130856783528134)) (node (lf 2007157) (lf 138004279394384) (lf 2007157) (lf 2007157)) (lf 98967322124340))) (node (node (node (lf 10537246859) (lf 1144019866924638272) (lf 10537246859) (lf 10537246859)) (node (lf 1499191) (lf 16107503700) (lf 1499191) (lf 1499191)) (node (lf 8523603999) (lf 10403086472) (lf 8523603999) (lf 8523603999)) (node (lf 141304359002337) (lf 1071934784022380558) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 118208171532423) (lf 92369446404124) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523358271) (lf 1144046258291195948) (lf 8523358271) (lf 8523358271)) (node (lf 7986798663) (lf 1044920335231418382) (lf 7986798663) (lf 7986798663)) (node (lf 3227973) (lf 882796791798988838) (lf 3227973) (lf 3227973))) (node (node (lf 8412490009117514285188) (lf 1135039057962696732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 8265060178308352278580) (lf 57729259987013) (lf 57729259987013)) (node (lf 9298240007368016167116) (lf 137999850012710) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 819740898585133084)) (node (node (lf 1433647) (lf 1080976071358775326) (lf 1433647) (lf 1433647)) (node (lf 7852433477) (lf 1144019866924777536) (lf 7852433477) (lf 7852433477)) (node (lf 69826975162455) (lf 1130534364192292972) (lf 69826975162455) (lf 69826975162455)) (lf 16107724968))))) (node (node (node (node (node (lf 548871) (lf 783720904101576748) (lf 548871) (lf 548871)) (node (lf 61026184060943) (lf 1144001175227105310) (lf 61026184060943) (lf 61026184060943)) (node (lf 122609976533143) (lf 1080987068756918336) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577880247) (lf 1130537662861443182) (lf 16577880247) (lf 16577880247))) (node (node (lf 13758472325) (lf 963880284506996808) (lf 13758472325) (lf 13758472325)) (node (lf 135801968418967) (lf 1135024765116842070) (lf 135801968418967) (lf 135801968418967)) (node (lf 17114587351) (lf 137999716253732) (lf 17114587351) (lf 17114587351)) (node (lf 141304358904033) (lf 96767090786352) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 963870386419851410) (lf 1144006674798854172) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341871) (lf 8264952088618760306734) (lf 8523341871) (lf 8523341871)) (node (lf 15638257863) (lf 1130534357884059662) (lf 15638257863) (lf 15638257863)) (node (lf 3293511) (lf 9076861025044543668262) (lf 3293511) (lf 3293511))) (node (node (lf 10846928735012479320070) (lf 810740302507048990) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 57729796874309) (lf 1135006070466052148) (lf 57729796874309) (lf 57729796874309)) (node (lf 9298240007367613317292) (lf 1071947981182058534) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 900827138327379996))) (node (node (node (lf 1089541) (lf 810743601377476654) (lf 1089541) (lf 1089541)) (node (lf 167129056133164) (lf 94569274966060) (lf 167129056133164) (lf 167129056133164)) (node (lf 696393) (lf 9298122893429356281928) (lf 696393) (lf 696393)) (node (lf 17249001705) (lf 140748495323172) (lf 17249001705) (lf 17249001705))) (node (node (lf 11745222795) (lf 1144026466477916236) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124558540946620442) (lf 7084360466799689891884) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1925349) (lf 138004682309742) (lf 1925349) (lf 1925349)) (node (lf 3383707) (lf 1044942875622441028) (lf 3383707) (lf 3383707))) (node (node (lf 8117414155484147122316) (lf 7084360458003596869660) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575601) (lf 8265042160611307880494) (lf 12953575601) (lf 12953575601)) (node (lf 16175145191) (lf 138004279754856) (lf 16175145191) (lf 16175145191)) (node (lf 3195235) (lf 8781541999571487998020) (lf 3195235) (lf 3195235))) (node (node (lf 8486322024707295297670) (lf 1080958479172468766) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13758980235) (lf 1080969475899523126) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 1130538758212337712) (lf 17114718439) (lf 17114718439)) (lf 1144021518205829148))) (node (node (node (lf 4764852231) (lf 1008905283517022260) (lf 4764852231) (lf 4764852231)) (node (lf 16174686381) (lf 918833291304992820) (lf 16174686381) (lf 16174686381)) (node (lf 2056395) (lf 9371954907919625748556) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675347516) (lf 82473305341964) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11879440525) (lf 1135024762163740739) (lf 11879440525) (lf 11879440525)) (node (lf 9224227824150015983770) (lf 864785692092792876) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 1130500272888872972) (lf 7852597349) (lf 7852597349)) (node (lf 3260709) (lf 1044942875756658756) (lf 3260709) (lf 3260709))) (node (node (lf 1843357) (lf 864776895999770652) (lf 1843357) (lf 1843357)) (node (lf 97926681079912863791333380) (lf 1080987067548958766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906726059) (lf 138004682424430) (lf 15906726059) (lf 15906726059)) (node (lf 3211639) (lf 1108013059601662032) (lf 3211639) (lf 3211639))) (node (node (lf 3154485291) (lf 8264952079822667284510) (lf 3154485291) (lf 3154485291)) (node (lf 990904631520952460) (lf 1144014369366638646) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1153054011731837104) (lf 108862053679174) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 963877533244899358))) (node (node (node (lf 13490266249) (lf 900825483422752832) (lf 13490266249) (lf 13490266249)) (node (lf 7852171301) (lf 109962437754952) (lf 7852171301) (lf 7852171301)) (node (lf 15101304989) (lf 1135039061855010902) (lf 15101304989) (lf 15101304989)) (node (lf 115457101795695841518534718) (lf 738668409583337486) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 99516339626117) (lf 6420178592157042720796) (lf 99516339626117) (lf 99516339626117)) (node (lf 12685058221) (lf 131952938745900) (lf 12685058221) (lf 12685058221)) (node (lf 16443547845) (lf 137998776778766) (lf 16443547845) (lf 16443547845)) (node (lf 3506491) (lf 891802891542118436) (lf 3506491) (lf 3506491))) (node (node (lf 99517413531813) (lf 1008892084881096732) (lf 99517413531813) (lf 99517413531813)) (node (lf 14430052551) (lf 1080969475765305396) (lf 14430052551) (lf 14430052551)) (node (lf 130307900154029) (lf 1130533259848810532) (lf 130307900154029) (lf 130307900154029)) (lf 3539327)) (node (node (lf 130303739125901) (lf 9298023791147809767454) (lf 130303739125901) (lf 130303739125901)) (node (lf 1071978770662473870) (lf 9298059838636526469184) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13724904574675183108148) (lf 138005084799056) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 109964250382408)))) (node (node (node (node (lf 1335429) (lf 864785697394393132) (lf 1335429) (lf 1335429)) (node (lf 131403519221927) (lf 9371909846634584522782) (lf 131403519221927) (lf 131403519221927)) (node (lf 1108007568553951382) (lf 1144046259633373248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577781975) (lf 882783601417551886) (lf 16577781975) (lf 16577781975))) (node (node (lf 95118293049477) (lf 1135017065582231619) (lf 95118293049477) (lf 95118293049477)) (node (lf 1107989974220161190) (lf 1144037461929738336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114587295) (lf 138000521560112) (lf 17114587295) (lf 17114587295)) (node (lf 17249050849) (lf 882795696850763812) (lf 17249050849) (lf 17249050849))) (node (node (lf 237595) (lf 774704903452196892) (lf 237595) (lf 237595)) (node (lf 12953575583) (lf 7896026214343152943150) (lf 12953575583) (lf 12953575583)) (node (lf 16040911015) (lf 140754333843470) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 8560172052492199690288) (lf 3244369) (lf 3244369))) (node (node (lf 88859811120685952352403462) (lf 92369580621854) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 110514274869385) (lf 9371909858729212428340) (lf 110514274869385) (lf 110514274869385)) (node (lf 1648378493627318318) (lf 882802294390292528) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 85767544659996))) (node (node (node (lf 9463472261) (lf 900815593925050414) (lf 9463472261) (lf 9463472261)) (node (lf 11879702701) (lf 1144008874627416108) (lf 11879702701) (lf 11879702701)) (node (lf 1827037) (lf 9371954905720602493000) (lf 1827037) (lf 1827037)) (node (lf 17181884660) (lf 891820487486259268) (lf 17181884660) (lf 17181884660))) (node (node (lf 11745353871) (lf 123151745450051) (lf 11745353871) (lf 11745353871)) (node (lf 1548443) (lf 1080962878158569516) (lf 1548443) (lf 1548443)) (node (lf 1925351) (lf 17181139080) (lf 1925351) (lf 1925351)) (node (lf 3375389) (lf 127553281785936) (lf 3375389) (lf 3375389))) (node (node (lf 1288081174635470874) (lf 8264952078723155656732) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 1153027620231151792) (lf 918829987132964910) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16175145189) (lf 138005085061236) (lf 16175145189) (lf 16175145189)) (node (lf 3211625) (lf 1044942872669454404) (lf 3211625) (lf 3211625))) (node (node (lf 97318121824393) (lf 7084333437505344225310) (lf 97318121824393) (lf 97318121824393)) (node (lf 1679437) (lf 7896107283534492270646) (lf 1679437) (lf 1679437)) (node (lf 132507192107241) (lf 1130512371275055172) (lf 132507192107241) (lf 132507192107241)) (lf 783715955963707422))) (node (node (node (lf 11208302727) (lf 1135006073083625524) (lf 11208302727) (lf 11208302727)) (node (lf 16174817457) (lf 1135006073419169844) (lf 16174817457) (lf 16174817457)) (node (lf 6510321749) (lf 1008923970718318676) (lf 6510321749) (lf 6510321749)) (node (lf 141304224719085) (lf 738667310071709708) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1155209) (lf 131956429316192) (lf 1155209) (lf 1155209)) (node (lf 4362575901) (lf 9298023798844391161900) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 1130512367516958732) (lf 7315693637) (lf 7315693637)) (node (lf 3211559) (lf 140750777139270) (lf 3211559) (lf 3211559))) (node (node (lf 303139) (lf 9371810766343270563868) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 1144046258425413678) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941613) (lf 747687708499165220) (lf 1941613) (lf 1941613)) (node (lf 3187075) (lf 140753461166160) (lf 3187075) (lf 3187075))) (node (node (lf 11745452171) (lf 7379517371482252951582) (lf 11745452171) (lf 11745452171)) (node (lf 1062970472097415308) (lf 9371909859828724056118) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7852679219) (lf 1062958374113345606) (lf 7852679219) (lf 7852679219)) (lf 131954482855966))) (node (node (node (lf 9597722763) (lf 105558753960000) (lf 9597722763) (lf 9597722763)) (node (lf 134702322458773) (lf 1135017068535447624) (lf 134702322458773) (lf 134702322458773)) (node (lf 1135030266232406172) (lf 9372081019704308629600) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 9445881521099734106334) (lf 7305793436785970806798) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 98966046916740) (lf 7895918118056491204636) (lf 98966046916740) (lf 98966046916740)) (node (lf 16980091053) (lf 1080981569856520236) (lf 16980091053) (lf 16980091053)) (node (lf 1892455) (lf 1130494775464869902) (lf 1892455) (lf 1892455)) (node (lf 3408193) (lf 1098968476817162276) (lf 3408193) (lf 3408193))) (node (node (lf 125906229469349) (lf 8265105201110486532124) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503909063) (lf 900818887158333492) (lf 15503909063) (lf 15503909063)) (node (lf 139104396091597) (lf 792724804284579878) (lf 139104396091597) (lf 139104396091597)) (lf 774708756574732316)) (node (node (lf 130303739076749) (lf 7896107270340352737310) (lf 130303739076749) (lf 130303739076749)) (node (lf 1513262256791060552) (lf 8265060184905422045248) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16980549861) (lf 1062977065811017832) (lf 16980549861) (lf 16980549861)) (lf 13087604820)))) (node (node (node (node (lf 1335431) (lf 918841537910636588) (lf 1335431) (lf 1335431)) (node (lf 7010555477762724118670) (lf 1135039058096914462) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 6510272597) (lf 1080976074177347656) (lf 6510272597) (lf 6510272597)) (node (lf 140204310421687) (lf 9933226064) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 7527046286980775231620) (lf 112155823800387) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 9076653868811560468630) (lf 7084333445201925619756) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248821471) (lf 138001997955142) (lf 17248821471) (lf 17248821471)) (node (lf 17248952545) (lf 91269397872678) (lf 17248952545) (lf 17248952545))) (node (node (lf 1269907) (lf 9297933718055750565916) (lf 1269907) (lf 1269907)) (node (lf 17114325175) (lf 864786791604420654) (lf 17114325175) (lf 17114325175)) (node (lf 9076870068535266164902) (lf 137999850569766) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539291) (lf 1071953475720052784) (lf 3539291) (lf 3539291))) (node (node (lf 100616656707719) (lf 1134999475678314526) (lf 100616656707719) (lf 100616656707719)) (node (lf 110514207752328) (lf 1135039059573309492) (lf 110514207752328) (lf 110514207752328)) (node (lf 140203907735783) (lf 96767425773616) (lf 140203907735783) (lf 140203907735783)) (lf 1008892084880957468))) (node (node (node (lf 10000375941) (lf 963865983540813870) (lf 10000375941) (lf 10000375941)) (node (lf 132503030849705) (lf 918829992770109486) (lf 132503030849705) (lf 132503030849705)) (node (lf 1810587) (lf 963882476215369804) (lf 1810587) (lf 1810587)) (node (lf 2056315) (lf 108860778610758) (lf 2056315) (lf 2056315))) (node (node (lf 10671480971) (lf 138549404860500) (lf 10671480971) (lf 10671480971)) (node (lf 1564827) (lf 7379517379178834346028) (lf 1564827) (lf 1564827)) (node (lf 1990891) (lf 85222084411404) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 140753864130676) (lf 3522845) (lf 3522845))) (node (node (lf 14966579351) (lf 7379517370382741323804) (lf 14966579351) (lf 14966579351)) (node (lf 680003) (lf 9298077843139431333934) (lf 680003) (lf 680003)) (node (lf 16175145161) (lf 137999850586150) (lf 16175145161) (lf 16175145161)) (node (lf 3244397) (lf 140750642348100) (lf 3244397) (lf 3244397))) (node (node (lf 128104447385737) (lf 7895990176750040891422) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928820162573) (lf 9371846809433940754486) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507192074417) (lf 1130531062973005892) (lf 132507192074417) (lf 132507192074417)) (lf 819741998096760862))) (node (node (node (lf 13355835527) (lf 100061195821110) (lf 13355835527) (lf 13355835527)) (node (lf 12282405043) (lf 1008906383364194358) (lf 12282405043) (lf 12282405043)) (node (lf 6241820749) (lf 131956428505172) (lf 6241820749) (lf 6241820749)) (node (lf 9445872513900345000124) (lf 8707745985290935238668) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 96766553849992) (lf 138554572562556) (lf 96766553849992) (lf 96766553849992)) (node (lf 8389107765) (lf 8265042159511796252716) (lf 8389107765) (lf 8389107765)) (node (lf 6778560549) (lf 1130531059214909452) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 1108015260772515948) (lf 3326247) (lf 3326247))) (node (node (lf 1351843) (lf 1080973872201269276) (lf 1351843) (lf 1351843)) (node (lf 918844288368394372) (lf 7527091336166825705524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 68726792233005) (lf 1130511269615927332) (lf 68726792233005) (lf 68726792233005)) (lf 3416479)) (node (node (lf 1417261) (lf 1080963976730689566) (lf 1417261) (lf 1417261)) (node (lf 14966907023) (lf 1135039059707527222) (lf 14966907023) (lf 14966907023)) (node (lf 16577880243) (lf 1130538759688732742) (lf 16577880243) (lf 16577880243)) (lf 94569275613228))) (node (node (node (lf 1155085) (lf 1135012670153392192) (lf 1155085) (lf 1155085)) (node (lf 1098977826827436180) (lf 131955086917708) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6510338079) (lf 137998105640972) (lf 6510338079) (lf 6510338079)) (node (lf 9408965512754617893054) (lf 1153029266276384782) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 118208171532435) (lf 810740302372831260) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592311) (lf 9298167914032467279916) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 1130512367651176462) (lf 7047274535) (lf 7047274535)) (node (lf 3547567) (lf 792724799251415078) (lf 3547567) (lf 3547567))) (node (node (lf 125906229436549) (lf 1080987066340999196) (lf 125906229436549) (lf 125906229436549)) (node (lf 1646665) (lf 9298059832039456702516) (lf 1646665) (lf 1646665)) (node (lf 139104127590573) (lf 891803996086911014) (lf 139104127590573) (lf 139104127590573)) (lf 810737553593761820)) (node (node (lf 8707709976289488486540) (lf 9371846796239801221150) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16309182611) (lf 1008911876090396736) (lf 16309182611) (lf 16309182611)) (node (lf 1135041812513980596) (lf 1130538761970434152) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 123158389915744)))) (node (node (node (node (lf 1597579) (lf 131952939393068) (lf 1597579) (lf 1597579)) (node (lf 8781505959783715618958) (lf 810742502201393196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 794711) (lf 131954817794120) (lf 794711) (lf 794711)) (node (lf 140204310192311) (lf 10067443792) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1215997189164187654) (lf 1008918473160097859) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 532533) (lf 8264925065921484406828) (lf 532533) (lf 532533)) (node (lf 876645) (lf 138004279656552) (lf 876645) (lf 876645)) (node (lf 3187075) (lf 1098975076034707504) (lf 3187075) (lf 3187075))) (node (node (lf 1279072875734867994) (lf 7895990175650529263644) (lf 1279072875734867994) (lf 1279072875734867994)) (node (lf 9371810785588483047582) (lf 9298023799943902789678) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1621353597059760200) (lf 138001998053446) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3490145) (lf 1153052358302613552) (lf 3490145) (lf 3490145))) (node (node (lf 127005875364007) (lf 7379472335485979164702) (lf 127005875364007) (lf 127005875364007)) (node (lf 127556839309448) (lf 7527136373262611120182) (lf 127556839309448) (lf 127556839309448)) (node (lf 140203907735727) (lf 1062946279485440048) (lf 140203907735727) (lf 140203907735727)) (lf 1134992876326379548))) (node (node (node (lf 13221666949) (lf 819754099167117364) (lf 13221666949) (lf 13221666949)) (node (lf 11879686313) (lf 1144009974139043886) (lf 11879686313) (lf 11879686313)) (node (lf 1826971) (lf 1144026463994544204) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 17180983376) (lf 2089211) (lf 2089211))) (node (node (lf 11745222791) (lf 1008923977362178134) (lf 11745222791) (lf 11745222791)) (node (lf 2056371) (lf 1080963977670213676) (lf 2056371) (lf 2056371)) (node (lf 1990819) (lf 1130493675819008012) (lf 1990819) (lf 1990819)) (node (lf 3522847) (lf 91269532090406) (lf 3522847) (lf 3522847))) (node (node (lf 15100797085) (lf 9297978754052024352796) (lf 15100797085) (lf 15100797085)) (node (lf 1728707) (lf 1144009971320127534) (lf 1728707) (lf 1728707)) (node (lf 8855486620552901755048) (lf 138001998069830) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3342703) (lf 1098987168514834502) (lf 3342703) (lf 3342703))) (node (node (lf 8560081976655523119240) (lf 9371729702649489375262) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 130306960629957) (lf 9371864823832450269238) (lf 130306960629957) (lf 130306960629957)) (node (lf 141303419314353) (lf 1130534361507938372) (lf 141303419314353) (lf 141303419314353)) (lf 900827138461597726))) (node (node (node (lf 11342520455) (lf 131954483052598) (lf 11342520455) (lf 11342520455)) (node (lf 16308953267) (lf 1008911880922333248) (lf 16308953267) (lf 16308953267)) (node (lf 6241755165) (lf 1144052852273938516) (lf 6241755165) (lf 6241755165)) (node (lf 14093884496544902529118) (lf 9076861010750892507148) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013723795) (lf 1144052852273938499) (lf 12013723795) (lf 12013723795)) (node (lf 12953559221) (lf 8265060173910305767468) (lf 12953559221) (lf 12953559221)) (node (lf 15638241445) (lf 1130534357749841932) (lf 15638241445) (lf 15638241445)) (node (lf 3211569) (lf 1153018272636338212) (lf 3211569) (lf 3211569))) (node (node (lf 1351717) (lf 8265060165114212745244) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 9371765743541136310324) (lf 1630279) (lf 1630279)) (node (lf 132507057873101) (lf 137999715794980) (lf 132507057873101) (lf 132507057873101)) (lf 3359103)) (node (node (lf 59926403915789) (lf 864777995511398430) (lf 59926403915789) (lf 59926403915789)) (node (lf 122059348295822) (lf 900825484228100160) (lf 122059348295822) (lf 122059348295822)) (node (lf 68727329415253) (lf 129752774836304) (lf 68727329415253) (lf 68727329415253)) (lf 100066833752118))) (node (node (node (lf 11610988683) (lf 918844280247222339) (lf 11610988683) (lf 11610988683)) (node (lf 3691405351) (lf 138549740404820) (lf 3691405351) (lf 3691405351)) (node (lf 15101321431) (lf 16845537416) (lf 15101321431) (lf 15101321431)) (node (lf 141304359002305) (lf 140747018469390) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 118209782210711) (lf 963862689703706652) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 9372080991117006307372) (lf 4228309039) (lf 4228309039)) (node (lf 7986798631) (lf 1130531059349127182) (lf 7986798631) (lf 7986798631)) (node (lf 3293509) (lf 8707745999584586399782) (lf 3293509) (lf 3293509))) (node (node (lf 8412526037914533249156) (lf 1144046257217454108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 1080976072835170356) (lf 5436416071) (lf 5436416071)) (node (lf 9298240007368016167084) (lf 1044926383417786406) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 878301993364799516)) (node (node (lf 26941189349415) (lf 963857187447930910) (lf 26941189349415) (lf 26941189349415)) (node (lf 12544308438262509879364) (lf 8265105220901695832128) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826975031351) (lf 1130537662727225452) (lf 69826975031351) (lf 69826975031351)) (lf 138549740724348))))))
set_option maxRecDepth 524288 in
private def p28811 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b4c0c68189008a399c1ec8eed040a3b6c0dc85bf0a7d0d6e01f835aa0c73ba43a6809b06ee38940d98e9100ba42527e5c4751f951d3671290630e991cd63a887348e9b3b9c04d837b1dc63ba41bb8e25213a3b64024850120a63bc4201828320121b5c375874d0c0217348345053a0a63ba284fc3a30895427601a83e5836601a21f0c3e108760f9284dc09f21331d3c355509783ba133c1dc9078a12b00c4034473f8dae1bac39f509382660412371c7610dc60a9a848c37700d1421e29a84c08137421c04d508f81a607e282cc15120b14236240849aa10f3894831c04d1d713e4e26c85430b5e16020c7c49d06c5026e7128ee901360e440c7908c9c9f05647c9418f8a0e0cec1c88375036606e476c8edb20c23ae42048ef109fe054406780c91c9e399c0368203008a063c817809e834b184c149409b9c4a3ba47738eb920c614f429581a51db2033c72780d501923b6c04d8e66834b05640d281a3051607f477880cf1c9e0324733804700da421a831cee7211e3b6483e9062a11f06cc846c06900623a4283ec04920f9422e17081f0a1130ce41ad50878e0a4152842c3630e0b027c3568704a107110421d840a8137140402481510666080c036818b01361b5c09486eb0e120d94200901d1d2142060648e66a0ff11042055075867200ec83a507da0aa413c804507b87460f8a804c1512011418614190611de141e62a0855aa0ef12cc25a8024a09f413c383507587860d62839c3c1077a112a27cc4f906c541c630184c0a0df0e3429f506d8ea21c9c251506b82b20692834ceef0c523bca804c4ff2011419e200827d0211419627f9063a0a63bc2830c4091d71417e35886baa0bb0744163505b82a214040c650598406062a82bc123006e3f8282ac33309fa100c1b250538c4e3bca828c009002a03aa827c7190da9413625b85aca09713142905049a0861482823c521208b0d8c821cfef0e59410609180eaa07f08140c5503d8662134c1fe834888270cec1c78ff28823104421c8412a077174427384c08e4b0ce43925039826e407214ac04d00d10a4e14982b3052940de019903580a201a2819c0b1020d40c60a88283031a3fe4291409b82a2080c0c5809b205f1b44356c7490d5940b60068009020509ee004810484ef09ec1558276a057044431d84750612198c7ac812ea05312141b3840a9f2701747c94f9f891616743374b6986363e7a085c10b16d20b6c553410b85a20b2c1668ab0820f042c00a81069f8318347e0502782ae00e40bc475987460f7a2c3c0d901d1160e2c384a70b051d060f187590db31d0436c502589ea1482811c4eb030140862a185aca03f0c4c146501d81b2041280dc4a5094e16b280cc4e31f05405e3a7870306c5058e0a7802903be058a80ac0d901dd404e0ac81a78a26069a7e9c30d1fa5404619c846306b91ba63b382a70dee1ba2807c33909d60d72806c15b03960092805c6690b594026141818ca00f005c260466b8a020d8e19983628423084433585aca00b0ccc02483648d8f1b1c3a2c73d0e89400e12b82c6a00300fc0754fff82b2143c2604ffd8e621b863a486e09ff7147c0c58ff98dea1cb27fbcfef0e153fd60e482169fe700d41ad4ff1898219042ea844a8c8f0b44323434786620d1a7f7c74f0e053fb621b8449078d3fae1418a529fd3053c0b146478c72191a2e9c6410ba53f9e19884c9070e0d1a7f2c6a90d89174e2e9844a9fc713241c485209fc303640754fdf891e0c7433a4fdd8c7e121c30f86729fb70444180812e9fb314dc2e54fbb85f23eea7ebc2db0aae192a7eac495064a1c7c39086f29fa70724116821c9fa30c4433a411f821e047a32cc4690cb13f3e1d486430916168c33a82b50a9903ce31e86570cb2174427084c081db03b400680f29f9b00fc1ab4fcb892a19943af871a9f930c6c33b4fc789ba0d527e2c4f10a453f0e26581629f830c5c3384fbf84be0b1a7dec257051d3eee16883249f7300fc0774fb182263ec27dbc0d9021119de31f86769f6b0ce40ab804100491cee3a7873a9a0b341c682844a9f671b0c39746ff89d601041ac46cb8e321bfa361c7510d851a8635086ca80eb046403a4fb188960ac40934faf88c63e861d183c68d733e8435c4fad8b120872353c6b90d4e1c6c24a4fab8a2606927d4c159034d3e9e06f81029f4b03640814fa3818208727d0c7610e353e7e31f848b0b5619d27cec1590a2a069a7cdc6fd0d531d2435447378e921cda7ccc463078d3e5e31e86589f2b1d4437d4f938a2a06927c8c7370e921bf27c7c6b10e393e363aa871c9f171bfc38c86c89f130b847bb46718c7e19c2003c007000213241a38f878a423e1637d87510e5d3e0e2a1857e9f03072410c4f7f8d461d6a7bec0770a9e3dda7bdc75f0ea53de60ad815d058d3dde0e481f69eeb18f4177857b0cb53d8631c8f609ee71bbc358c7570d613dc60b382e703e13dbe19e833f08953db6049817303f13dae12b8f669ed30b4416789589ecf072417382c69ecb043c230811e9ec71d543774f6188c21922392c4e706b51bd63a786cc8d4b1a9437a469f8d3e1c9425146db8ec21b6a7afc0d900491d563ab87549ebb1bb47adc7610d713d663b286bd8e421af23afc7610ebd3d5e17381f28d6b1d7c3b086ec8d471a8c35a4f55821e1154167811e9ea7044423b82fb025d) (q (ReplayFast.packedGroup 6 0x430e275817ca18307a40be50bf890a41ea85ec4f701863e1472f43cf9e723a047e683ce8dd700b437581649f9b13dc7e643cf81aa3c721e4c3c908660f3a85dc5010092081436b50b98a2a02cc0d150b78ae61712395c4c90e563e7285acfa1074610bc1ee50b3842a143c7d450b1842a3b827c2cf851f3942be18a82908e1b17a4260470b86160cba0c7c02b076a0fac386870b1f2a3fbc0c7470587860d7227cc04709f2081c38250ad81b23ee2855c25704e142a628981a28147074426040a1887211041f140058146001405050499fde4122853c43f08920f7a2c7c2070b1d42762468138a103152c038c07103a93f5e7ce83b51fad411e27a84c9208d41a6267806d005607747cdc07b1f360d1a833c49102993f9e1d98fe6a0c30e8c1e2505b862e0b1a827c757211941263968fc69f9b3f3476d5043893a1cb481dcfef0cd540e626385209f3b00ac7ce50318e1e1cc424e502f891a0c5409c5023806a13741ac500f80da027e101809e9ff70d8c821849c9ff305640124525835e013c7714523809e427224ec525093a148a7fbc4e321413fce02887609fbf123c09c4fdd874e01d26adcd591ab6112a0c7c18f068d3f5e37e8fd18e1e0faa7c2cf851f8d3f367fc8fc69db7011476d4fc78992147a7e1c50d06e93eae27a83631fee0fb27cfc66b209e38927cec3b51fcd3dd631a85d10c653d8614e8b5a9de3011c38446d78dae19aa777c43908820f7a775c4dd21113b9e03e8024813f027c817818a8e1319ac28082030daf1c2436b818a9dc7083c770c50f03453b661c2837f1dc11d5e21787569d7312043ac4e918a2a0dd23b0c50706e91d5e21983de8e97115408f47499ede418239ec4f720611ca627b8ffa8e4313dc834471f8082403a38cc339207508462dc8210829f053c7e146f78c723f5a095c1110255193631c864c82c3053c0b04165829e0592090c10f02410476087811c868b0cc41a24131822204c2097c111025d04b6088812c830f05440c3436586660d920c5c151031506260a881888cc318ec33046678c76199a331c63b0cc5197e31d865e8c9318e4324464b8c72192a332c63b0cc91afe37b86be8d6f1bdc35b47178e421c7a383c7190e0d1b9e3ab86e68dcb1d5c37247138ec21c4a38ac73d0e951c3e3a4870e89471ca4251442d8e2e10b2389c71308591b9e38a842c854f1b9c15346e58dca0a9a733c4b70afd13e602384f89c4b012482d4d5f82ae408a0b1c4d102c5357631f8f9e8cd7012433546598c7a19623a8c3391f991d3e31f8fd08e4f0ce47e340e3822e038a2edc6410bb507560ad81d48cdf18fc33746738c7e19ca33ac63f0ce9068e0ac81a2824f044c093418182ae06020bfc15702fd05ee0ab817a82fb055c0be41a182b206821abc33906ad0d7619c835c8a9b190c2a646578c7a195a32ac63d0ca9194e31e865286eb0cec1ba426382ba098a1fcc33f07f105e60ab81788273045409c465b8c7a196a381c2dd1ec10d6619c835886ab0ce41aa46ff80b23eaa37dc48b0e4d0d2e288834a8d9b0c5c7ee46ab8c7e3f7a1b0c05d1f3907ee19c86fe831b11a47ba413385760ad4147409b9c4a026c7738703008e4202092c4f5066641241b0409d86723fca04dce251d72013419d818d024a3a4406c815900620094035809b071e3b8c264837706ce3bac80e8ef1025204cc2798e670a421cb43a786ab013a026c7128eb9031a0494748804d06ce3bac77884f306ee0e3c77184c920720cec06c8159006200941d585210e5e1d4437d8d5d1abe000481e8eee824b389475c851502b20cec0268d5d1abe0dd420284071d2200c406c80250756112c0928fe0831b026c7129067071e3b8c76c84f71d723f8c748872d01b21d3c366809b09ee05447128eb9009a0d9c0fd8105031a04cc0228e66a0cf389475c804d0136146483340a5814a009224fc49f0b1d3bbe7f08eef024a4182852c6510d3907ee1b3827d1c4a3ae4026810901b23a420fac1f5055a07ea851c43307c541d62d085c4a0cf3a4484a80d503794156036809e9f8b150c2be4747806a0e52381ce911c4a1d1c04d8eb9009a3b9c27a838301b21c0c3a7872d0a453dae27190749ddb0c4c7b547479db23a443a38eb89dd7036485146eb84ca03ba36bc6eb0dad1c0e0a883330d9a1c0c0c6906706c91d1e77380d920aa1c1c38c873301360e0c27a8fe3204a1d1c8258fc51dc6130c7778eeb1dda0ce42a18fb90bd63ffa82ace25009e026c1c184f506660d9482a84011de2428e1458108a1430e8c1e54ffb82a208147fd4fc9890e3f22834d00920cb3fe42904fab82b20a2c7d5506387460f721adc33906b541862e9844b01c20fe21a4c3310691414e0a8818c834f01640ac828b034d411627a8362a07f048c0744ef381720092774c151207d3b6e27b90588e9b1324278851e8e8f131c812474389ea4112395cf8520491c9e2d58fc88bcb1b5c25186eb0e550f5e1eb844a86970cec02d840906e9026e77490631db241947748edb09b63bbc26e8ee307fa0cc426c8eeb0986418c76c874d0a0e026c1bb833b1c4a01441ba9061080205448298ef10b9a18043a3874b0ea21cf439386fb0e861b4c25185e5031a1544000834a9db7418c76c90531de213fc3a68ee90a0e026c1bb833b1c4a01441ba90610802054477986291dde1734300874b0e7a) (ReplayFast.packedGroup 6 0x377c19c8025097e12b425a84bb0fae207c1ac806702e1463e1ec8ccd19a2045c08c81571f6a00946648ddf06f21fac45191811101462e0338398a303019c29d8398902f05f40ab84ab0049205608b8119102a205c0124ddf9bbe0edc1d98cc89bbf33441dc8db09b9f0abc16081f7022e04646e780251bbe36e466c81571aca07643eb84ad231246041ac5189889210dc1e54f1d889210dc78e83cb06b13c761c7838d037d377e15782c103ee055c6b28cd903b2112421b8341079a461c40a4dcf855e0b040fb917f19b2112421b8339079a36e46e791891ac9373e255817d1b9e37bc0db8ca09b9f360c19d8dcf0092140419c8db906fa132478e85010e663bd46ef517f8892045c21b811902b2009419c84ab079a45fc66c918b1aca05f48c6c1ab1941462e19c8db92313076440b9187876a377a8c2c1d90fb206cc65051838676373c19c8db906fa204c3ec918180ce32828bfc43708920ce41e6917f22f9053e291814ea2ff10dc2248339079a076c40b917f19920ecc668517f867245fa8bec4ab067245f40ee881722ff0ee41db8db0a2fb32f40be81ab18e945ee66e8cd9098a0abc16081f7198a045c15b811919820864102880903b632f40ab8fb5004a332419d8ccd00920df43944809822e04644048807004945e60ed8cbca193145402e90c882e314ec0df8157004a05c4260455f8abe15ac260512b8d1a44aa8bbc4890c2603fc20751758d1a0bc4236915b1f2e17a48b345498c861524225517382b6056410b517181ee03f4012516f88ea18ec08784550dcd45b61379156a2d7073c10e516986720cf41e251678ad2157426045f58bda17d426051658122049a8afc23722bd458e2fc902aa2c311d423b89e8a2bf064410d515d815a0dc41f0515b85e2195a8acc46d2255452e16682252295455e2748180a2ab16ac10d421f8c16121c339421b843e0ad410d51538166168411e821ca2a31a043058d5ca29f182c37d514d80ae0dd28a5c1c703c545262b783c4a2871a1c2cf9142a28f06448a2c1330431450e18d8674a2831ad4331513f87ea038a89ec3710eb144ee1728f96a273393c1f0513786963a441475135861211f43325133875601d2898c4e502f94136258904c9f5b02647d6417b89ca05ea897c60d0ce544b631d8639186944ae1788f968def117437b51298d02167c7e051278b4202cc1f151258d1e448e2f88656a2431624332511f875602a403a511d833a407a88dc6170c3a44662b685610981445e17e8662a22b0b5c2f18648a21f02148875113839208bc05985ab06360872888c16704e1443e03f8024a21b08fc0b381baa217095c13a510988760f2a883c4e3211144160cb828ca2073d8c32551018ebe199287fc19d0156085a87ec1f109ca05fa87dc2dd08c2153c32550f982ce09ca87bc36f098143d602a8024a1b312a486c50f38ae23e5a878c573011a07da877c05b1f4943b61838309136143ae184866321d33d6409850e7857607ca872c2b503e5438e2ab897ca1c317fc33150df80f2048286ec5f90cc5436e0f881cd0af9436625b857ca1af064410b50d589ae380a869c4df21a300cc0be4ff387223fca837c4dd20dd39060168e411f1640f27afc0531ebd42ce02a90b2a16301548584fe389ee3f8a867c03902f91bae26b86eaa19313ac02090c8a19b00f4274826f02fd432e01d8356a17b139c1ae50918996380a818c4cb09e2148c701500f89d601048444725807e1c927d9c1ad21950f5e1e983d69dd313ec7744e4184ce39027c3c4d7068d390626a816482f305e47204f51874a153279cc25705213c7638383629e0f14540d14ef58702147a76bcf87068d3a06022900e9c0700a40ec8fe89c0313a40bf43ed82ca3ecc24e43cf805a0df40b28fb32049063e12b8313052105e67018e0107da3bd4019818f00a23a0479c83cf1e0e393c0bc851503463bb40be84e90c6105e61e78f0701aa3c7479c8f51031e3b5c740805107da3bd4019817902fe075c25281a31ffb07f47cdc2271ffa12721e7c18f1f360e3c79c8f511dae42f41e74f9b831e014474083ed1dea3d2e01980689e8b0b9c7bb4f399d02063c02883ed1dea00cc1c880689de302341e44ed79d02063c02883ed1dea00cc8484e8187da3bd40db8f511d020e2c7a54e8181aa3c741f68ef5036e3d440d58f07093a1cb437a8edb1d01063e1f68ef51e8a063c7a883831dae06ac7838e8101aa3bc478e4ed79f360fb477a8033052a3b5a72fc04f00d1063e7a2818f06fe3d2a0c7ce811e960fb477a803309be3e6c7a280cf008e397c0c790891e713fee26f817c9f373d147cd806700c20ddc1f68ef50066035478e8e031c020e548658f071de23a060648e809f370ddc1c98f5109ea032474080471ff5148e361872f0a3d0fb60648f4b01aa3c7476b8e811f36057c1f680cf1cbe07d40ec85231e8a0dfc7788f07219a0e4c81850cd809a00d403481b32063107c7a884cb0249148e1c78429084a2b521f6d031008a011c7838f45071e148c1f68f50a06343341f690cf1ea10fb61c5903107d9433e01a8eeaa19b0ddc1c783931e8a3eac7a84f9b9e7200b426b80d51e3a03240678e811e96397c1c281d9076a01b47cd50bd86ee0e3c1c88f391ea242f47a550cb8a12137c864d06b034605fc776817ca18f13ac0bf50c5856a07da374c6e90cc1))) (q (q (ReplayFast.packedGroup 6 0x85c67c8203143a018c4044c7586be127c224843f146f03241ef47d9822e04643eb87d900491f961338a1e893f326464283af0fca127c64e817108920b0408b82af087e046463a83b519223ed40f88a36990b05c43f2849f193a13642248117087e10dc08c8c75192a32946428fb5078e324401583791aa2150c2d7857d07be32bc3278ca909a60d1c37c8fef0cd632240d690b099bb02cc06b4ca5855e0b040af81f102e21f9424f8c9d022e044c63e8d511f2640047f64a999b7a33c48588d72946f3e4c1ee449f8fca127c64e46df89b20cec2a18fff0b5e14542248437057a1114727906f0c0e0f1c2ed85e90af91b7678390b90439127e36f8a990dba127c06b853d21711b7622484370dbe0f1c0b88c75193232441da86dd182d1cee23e90ea8dbf127c08c8117067605646cf80248dbb16ec657449f821a045c08c8c75191228dc66e8ca5040a13ec54c8fb5190a00a40ec82270dbe1b74361873b093e3fa254ccc99070a324251bccdd191231d46c9810d0582045c15782b7023208646528205146e3ed41c681f1190a076454c4a37993231d42248437078e32441da8a37164614ec59a4d938fca32726c7c32f029901ee7f2807a9adf00f48b647e58fca0e2c64c4cc5896e16123f2ccc5194a13c43f28c9118ea3e1464c4d51889210fc1ee44f980da13e2662c171195e16c43f28c9118ea1464224843719320f1c1da8c1719ba0e6256ec06d008e42123f2cc75021a05c41608117055e04647da81f1190a07648188ca50a861f942d88cae8fcb138c19c81170232160456c881f069e0092290c117022600f407544d18a863ffa086cc8d09a2366c66282c1055e36a456e815702b207c46a88d6f037a00a426584f71b9e1f9429087d70e5e1cb403c8f95021a0d1c6c9838f1b1d2b762688add022e0464012833906760e5419c8d8f09a2366c6d48cc5089210dc6cb83c7076a22026e7c1130ed936e619c833b073536a61c58d969b4713cc2904d8382e607c26b2c117022603aa69cc3871f0934667ce86fd0e1e0ed41c383ea89a333140b88449022e10dc08c8d1909a2009419c8d8f1b2e0f1c1da83391b1e12e426c8da90b7615f43278da307fa2262268c157055e0b040f884bb1a3205c426c8d3909a214ec2c08fed07263232268c157055e0b040f884bb09b213442c090891fd934e668c8d6502e21364224843f191a34e46c983910a7e16bc06483e29a7334e41bf8d969a7332346628157055e0b040f88449022610dc3eb876d0fca01e41c983c70fd104360ac8d6f0092140408b81150dea3fbc1b28d390802043413e8e249acb045c08c90769a5312bc2c24a4185062902268c5bb1b5105c626881711a33323456ec0311a312b4e21f83de89a313440b88ca1006234a2268c171055e0b040fb84d100ca10dc01a8449079a359401a81dd1bbe2b4c2138adc89a305c42688d831ac9361e036807a9b07077415782c103ee112421b83cb19320edc57080d71b0e36e41a08d83073d36e66488d9f807e31f26c3cad307b20dfc64a4d838b6a32ba6b2cc751a5b00c465b4cdd87b2035a39cc3b920d11c2639c86cb068d13463848d2d190a13446b28d2d02e21c2466e85411b0e058c36287370ab60edc64c4d6598ea34b60b8870919ba361c6968cbd09a200d42a080271aca3fa2696c437089205c401a83cd055e0b040fb870919ba15046c38d2d09a2058c6b2c6c50e6e377c2ad4d2d806a35541dc80631449337665280311a59205628481a28e1305c401e803318f905c615782c103ee112408b8437023205c46b2815702be3ed440b8709004a0f3440a8cdd03ba45f48bd919299bb10dc22483cd0582044c15b8cd91bf6463410c8d83040a20d403c8774902b0abc16081f71aca046408b843708923ed41e688151b720abc16081f7086e112408c81171aca3ed41e6881502ae0094384815f02e20adc8be82191b9e33726b2c171055e0b040fb8117056e04646cf91891b0e20546b2821902b2009419c8ddf067236e666c91871b7135966c38815022e04644048cdd1b9e37ec6b282051b0605640129183230a37ba6e7c809102a112408b843f02320edc6f183dd040a0cec7fc8d7a99bb202408b811919b233741028cc102b2009419c8dde9b0f361c8bc8cd89b0f07640ee8d6499db33b410382031b0d33b6224843f086e111467682051a09367e15782c103ee112421b8d9f1b9e33120b8c2af058207dc224843702e2367c66287091b9f0f2c6a881df102a0edc6cb4709998a367c15782c103ee112408b84370232055c7da8817004a0f346c7833b0772364c384888100ce3232384c37d1b3606dc6464171855e0b040fb8449022e0adc21b811922fe373c0b882171e3a055c7da8817004a0f3419d918f198232cc6648ccd008a1c241be919399aa06dc63a518f83ba464c4044f1d856e0abc16081f722fe05c410b8dcf0892045c21b8119231e077478e8809004a0ce41e69193902a0ee48c8cd73040633c28c7ccc1196632f410181db10113c766e781dd055e0b040fb8dcf02e245fc3eb84ad089210fc21b83cb07be205478e8ddea02f0cec1ef4817822e046440b41719b9e0abc16081f722fe112421b83cb07b2045c08c817103ba20546ef83b706723ed46bd8dc7004a026c2808049095a058c1ac86c106ee405a0b8c1170232463c65e81db102a) (ReplayFast.packedGroup 6 0x198a6b9c2dd08c23596358811e9ac3116416e811e9ab3064480f4d5588f243826a8c6070c22157a6a7c483062e19ca696c319018204e2692cff7078d334612c8cd098f3091c29c8c789a43167c686c6810d55340607f902e8857118c24d42858ebe1994330842b050a1b8a67ec3e30866126a67cc47b025d33c61d184690af60f2a676c31321ad33a6247831d0ce533662f8865499ab16743554cd18432087403790f4999b0b9c873827299930b9c0b390e721f1330623081208c13169c304866e997b048435b875d0c9532de01f9106995315ec32c4ca58b461302353c6a70261325618d859f0ce132362f584c0991318248384c7d863a123c35586730b2e41c263cc08905da059c7b881c50576017c031827101ca403263ac31d1fbd0eee1dd83bf08952b4e27084d08dd71b0c3754a1d807e0d723ecc4dd082519a60268fb687df045c08c8a1c844f41940c541718fb22b4c64a822702e232941f786691aca31f2334c449087e19a41f143ef8fb20fbc5698c95067631d436e4ad3994a2b4a113c7d91932329463c83ef02e232741c58227192a0e7402384f51ed60d8c8248c90844f1f6464c8c9d071632346528c7907de05c40898119067632a436e8c8904063f3476d8c910da20f0c370809703ae089a394c4c907121ca2652cca50fb31f640288700996702342be4ca987de31d601b8c7c8fb31f6463a83ee8fb31f6438046d780921b5a652c0c507dd328606781ba990b00b426b8fe8990300648034c75889210fc56ec0c507bd19a6283800901e20b0415b866907b2085a54cc0c501e128b605982168daf140436b4669801e004426c82af086e150c2d784c10b5a19a42be80930afd28760ab803900491c16271803b0e0919a6222866901e5111621f82b7057a11142ed864f0ce520d626483468cd3150c33485b10b5920ce2f585da900f00e4403482f80821bc240bc61f052d201e27281ef02f91f6602590a68e03033c07846f183d644c20b8cca102e2033c66c46dd822e04640ac805d004905c665081711a0201dc36e4171889201dc650843f01320f7c02880d502e11b7e23e81308dbb012c06581708d8b00f440b46a188c20b74325452380ba3c1a290c6d90de1127e1c08faa87df03c41f780ad18f10fbe1f78c9501e2016c64043ef81322b4a1acc4d90a7d0436305840a813f011404f40f1893e05c41ac86dd01e204346ed81b30dbd0436078810d0a423482086c0f1021a0d641f7849f02b233c46d88449086e0f1c16082af03e2201c3ec8a2500ca288c1a18a2687df127c1ac815919e203c46d884c919a2043408b81190356026c70186c30e5e018c012833b1b8e0df427a8fc681e3127c1ac815919e2043408b811901e20fbc0d981ab105e148c6da8d611b960ed401581d909ae3fa41bc8f8b068d148e224843f086e111436285231f3a3e1438084f50d4242446ad45239b5a355427a90910996148a1f7c49f06b205646788833106a0fbc362c381070e36b21f7c83510660d6436e850f034607f40788589093e0564678818307de36b454c84f515b90fbe08c811706b20564362802510661b740788449086e127c67883c702e20abc08982b7022a0ed47ce88a30dfa16c438783ef0922363a362c10d10660d6424f815919e203c416082af006607c43624835821a20cc1ac849f02b233c436e850f034603c41608117055e046419d8025006607c441a86c59fae00cc3628065144520d61c385a10d8a28b2419c17106b2127c0ac86dd0dbe42c408b8119214e0cec01280311a491b7e8588449087e1b7c1ef40f186b21b7407890b1093e05642248117087e04646969017004903c624f835902b233c466481b30356335465e8063005a132408b81130232009419d8ccd09ea3bd439786c302ca09940788cb68dbb127c1ac86dd089210fc1ee8159022e0464417c33b00c6009236ec35905820adc36e8d5090130cec1ee480799a2076404d46c5995233221accc85055e0b0465281f11012127c0868171105e201c6768833106a00a40ec8a1d21221b1436486a90d960d647ce919086b3138c01a87d900ce0d641d78d8719e2207c2d88d0c943b33f41018d7e906b353c1018ce89067112421f84d91f263fb420983de900f043441782b70582085c63a82af194a07c424f8113106a12b4403877303b201e46ac883308263fb241ac809021a20bc15b82c1042e31d41578ca503e2127c0b88449022e10dc08c8cf1078e32cc41a8025198228740ec8d55070e358250ec06314393306224843f198133c608b8119067200d40124cb390120adc160821718ea127c2248117086e04641e3883519660092660cf9307c532ce0328063146920be1608c75055e32940f88809093e04340b88449022e10fc21b8119199a3304659833b07c620bc0128035078e33246788f931f9a3352417c171087e112424f8809056e0b0410b8c75199a32940868cc11966080c1f182af03e212b43ed8067105e104c6784cf58cf2195a678c449086e0f1c6648f93070e3352657c5a1043132a60ec8d5495a711241af8ad2994b127c2248117087e04640ab8033004a0cec1ef8c858192127a41ac33b093e04346668dad076a032419d8d7705820adc10b8cf5040620d2404c49f022e046463a8dc7067620240ab8033004920266bd8cd1093e043416082af056e07c404d81d90192)) (q (ReplayFast.packedGroup 6 0x49e624780c124ef0e8c2d583e2a4eb0d9c8edc48523b549ce2c48099043544e689c821aa23b03ec88e527189c215fa937c0e702ee09da899c1cf226549b60ad8159043149ae0ce911d00a6086a92ecef324b943a689a830908fa43a2934c4e50afd499e2ff8666a4cb095c2f985eb1ff14176321905ca4c711e433245a98b4a16a4260526181f603d4012525f84e600f47f0525d843645ac0ce8024a1271904849525b806e00e413b506b843a085c287906a99eb0bac2f88cf4a4b331d420483e08d5711a432c85630d55459623582e922c9495e1fa844aa3770ba407391ba8d6b1ad4929525589720092929c2cd064949460ab815d04e543de1f183e1075243da8f2c31523c9433e92790cf04e144be18b912ea49f09c42748274a49b0c54147524b80b60422338c3a307c6164c3385105862a4412818c25720610a9e35e82a6a49309cc272881ca48f1d943335245837a07140278fa8a4870374075524188d215bc32d523f8eca1af467c46b38ebe35da0f1c6b303c548f617e8324a477122409c52398c1a0a4291bc5370c6948d629c8ffa9ec73d8c19251e384ae478a919c5f30bd63f5a918c48d20f548be1b783dca45b1a8c3b2468986221a24197522b8a72172a914c311245119c61f185990982157c27383c48b2f165c33852298d12464a913c1c9045607ca912c45b023d1cde39b8730a447116c167811e8d5718f467486ab091e142c8de50e5a1ca0cba910c35d0e3e00ec0f851f185ce05cc8f8521f8a1e16b290ec47d0612095c8d7c28f0bf246ba90dc589226948661b483e0a42f149c31952158a120712909c3f30c0a17ac8705211a232483e86b84c0a41b16ac110520b861211f48d6d1ad226947be18491eea413095c146520785ba3d92902cf5b23c132f616e84611979480e2da83e08a5314a4260520186ce47fe24283dca183121486051fd81d609c2652c48b0c12329433a4d5588f60c248d68d5484d309a416351fb8eb61a8c6b051f99ae61d8a8fbc2e702e6039c13851f584ae183414751f38c5207028f8c02f03e147be0e482171f0202642c48f599eb21b7a8f6c175199947ae027906aa3d33f846965013838a06f402790129eb33d6489a510581f644128f3c60d19d1473611881c9063247328f2c61323c703fc14840bd8b3a02f28e8c485062e187c8e851e188fa3f6a8efc45d076e192a04ac09523bb11ac85051db9dde10328ecc31d0d02464a8e4c257233e3bb432091c8a3af0a7452b51d585a219228e9c61f0ced47462ce8676a39f17c43468daca39b16847d151cb8ae21a3466c51b58b1246d28e4c2571dda0c4c3218ff8a32f142c3104c8da32e323413b51c782ce09040fa51c58a6e0e728e1c5f302de09da8e0c57303e931f6355859118f907460e890d6a183430420651bf86ce0e5a8decf6f01e546ee0b68270a32716748c951b9891641ea8dbc56f0cb146d604c907aa367064414751b186ce0f82668c2b3057633428d7cd77235b3d6409751a7891a16848d351ab8a72170a8d4c6ef0649469e060907aa34b057486951a3833e3e027d6d1351f5a1b7a884c42f2211468632181cd058d467e1738175233b17cc13950f98c1a43e2861c0952185466e8bc8f64a33317ac13a519782ea46562f98276a327122c33a40bd8d023f02052c0bd014946462a785dd1999463e7ae812ea31b14e4120816703794626230864aa30f1d543254ef3817e3bca8c2c11704b23d9a8a5c46105ba452c08f50eb817643aa8b2c0e722c9452e7bf87028db3452c359c6d90d65460e1a683c8a2ff07e42de81f0a2fb35cc35d4f9180b2068a2adcf910ab545ee07280e7004945e67b98324a2db0b9c15d826903e1456e29e8ffaa25701dc66051158af2401a87cc48b0ce543d615d82ad0582028a878c2bb055a09ca875c0b50049439e22c864aa1c3096c2ed481d84e609d401e817c9037206c40e84c0a1bf232c46784c09f93182c7e450d787521532869c2590049430e2358126a0b3187482c50c188820f7285cc03b073d028e7bc80a3058d42be1ae839ea127096c1634fed86720cec1ca42799fda09e2842c2c71ef207342604809867a202283bc17503e941c601d835ca0df006c08445d58baa1302039c07303a941a60b981f4a0cb123c18e8676a0b3185c26050498d022da2823c60d0df540c618a82c6a05f00e4860502382de071280fcdb502fa00cc1cf5007869a13b27fcc4c11fbe067c1474ff784ae3c1a7f6c2bb03f13f962a382c69fbf181c30884c09faf164c2cc84c09f9b095c8574fcb82ce07127dbc48507c510461b384108b2b16542cd84c09f6b18ec7e54fab890233f2395c4f720950f3e26b83ce87030e043954ef589ea3bd27c9c3871f993e2e1be90469a4b0e8c6924f8789e2412a7c2c2d5023d3c7612390f09e0f0b9c87c4e9180a6424a6fdc04520b1363e16c8d8e9aef11f46bb4d55860635526f7c48120f5378e240842a99b30bac66c4cc185ba3302304c48b0c11377e23190a09bb700b47c34dcf88da44aa6e5c4592229371e283906e9b7b013480e4d2d891a34b250ec4e714391b7619d86dc9b6b01048614dad88da456a6d4c1b721a50e4e1c990229b3f01747484d5f8082357a6cdc3091b2f3d6c6c9c47d025d363e22f90de9aff07ec7b581f09af711f43a9875d1eb61d7c3528131226a081c7dd4d778612) (ReplayFast.packedGroup 6 0x2849ae833b0a0e14bc313862924214e5621e844707c54e4e242840ca6e70b9c9ae923326e54e366cf938ca7171c7c9c5539180b60dd235cc6b909294e3e28a84c0a32b1c7c8ca835ca41f0574907538d83824e129a8c5390c4e18a48709350a7170d7450e84a90c6209cc12b8620a713424c7eb53879f6e0dd2907c2bb04b6483a9b9c2e726ba333413a817526e54e169c28a67082e29a29c2c423083a29e29c1d21306de41c2276c5f309d94846870907084f309e41ab44ed82ea13b2838c4c1039a4842646c56d05ce41c438f835d22fe00fc6465381a0e20d7401f8126a6ff12941ba537d85b2047a9bdc2eb0cb54c3e9878764a6d70e746dc85c520ea48cc2c98fff26d60d829bcc475222d4dde1d583dea6eb0acc1548272a6e7096c7eb537186c234046cf536f88ea0bf47ea47e38fc64da4402535d82ae4d729b6c46d0cb54dae3038630a6d30bf47da5367887a111c1ee4acf85ba2b3a9b2c2fd256d45fe0ab815b22fd4d8e1b48516a06304548184093812609e41e453619ae61c72917c485245d4d7e23a8494a6bb056c0f9535b88a2113c5f5535988a2113c597523d85a248f29abc4e50b094d5680783c8a6030ba48bd91a526014d4e0e185c51a523ea29a8c5270a5e18a42dd881d02ba0aec907534f83b6076472d534da63617129a5c4db09be09ca9a4c42518254d1e212896ca68b109420f8bf4a6870bf47b14c53884a107c6294279808209e244cc451089e22629a0c2eb0bea196a985c42f26152a062128a80a67f28845178a291aaa260a47ec42511f91fb621287eca67b20043f887ab1aaa1f7a662c4a919894cee17491a504ea09cc0ab917aa67311ac1e25337884a29ca99ac15702b20702990c15726414cce2a785c4a663021c012490588a61154482532f895a12ec2c250d189ca4342694c4a51a514cb617d832492c7114c22a845112c542161739084a6570aa433b5329820e038a993c0b102994c9626093238042040a990c15903754c7e3588d8ea63b14ec1cf871f038941fe83f83dca637138c1aa507189c641c2837d06f13114c6616782cd05a2245a35cc6b9025d416e31f825720b509e6173803b007e09e298bc37509620fe298ac39509c61612989c2cd05a22082988c45323a92fce229845117e5434e7bc90d3058d4c3e38b8494a61b15cc04a530b88660f727b1c2d11ec64752984c30506022c22983c47705f61a9a039c2e9022612dc0399092825b11dc096530588a611442278c3ca603049c012843101c541be4c282251305004e009906ea56f363c7b9925284c70c741314fcf8c12122c95b85631f9d4b6617e82fb14294ade32c92b7055219ca964c30519f1409e270858082f736d40bd902707914a2e545928b16d209240a0814525922e42967c53525b14b264bb8a11168e0a6c18292c917a1462616e86b10eaa33048c48077259d4b26366870b18c20b9467c905f25914a2e9808141028a25dc5088b9117a24a2c35d86b12532315a980c2490e160b94171814126014c0e0c88a2c9ef73dec325530198da25dc5088b9125924bfe6cd86aea5fb095496f51bd822646f297dc199038546f623691bc9f0713647c14287832204cc676418189ca060206fc28701bd4be624386748bab3dbc2ea844aa5ef0f641ca52f58aee1aae2f786548baf099c74f4263822a18fc7bc86aa81bf037c2eb8262a1870bb486152f3824e43340f852678606499a94bd29715ed4b7601892dca5e3184c08252ef85ca0c2c9604ef984123be27dcc0dd1f714bb601e81f0a5d709746ac45e582a217940c452e985a2192a971c60525c54b9e30283f308154b96302860f22314b8e307855e9fe314447f852e186020c245ea52df838e0b4c37252dd802a03ba96dc2d70c994b6625284e524894b5e0d98632a35f0c4c0c8830908fa46ba95ecf830a864af2654c2ef19514b5617785e90cad4b4e17782c682d705ac0fa45298a6214a2968c4e50af94b3e2a781f4a59b122c26090590b4e19da7bec22d061a0b847be50a3885e428a1fbc3f70bb54b2e18c80c122e54b2616a8f6518d5499e23c9266a58f0d9c1ce52c5a5323dfc6e552c38bc241b2950c15702b206f2152c6130c65094e152825325414b06348832ea57f1a6419752bd894a16b295dc56f0ca54ae617b82fd17a94ac67ad875f0dbe44d404c92b0a56f32248e9c46923a54ad61d1820f07c5455e0de915703854ace23d8c64a563162411051d38aea17bc329470d862e474a32cc4690cb2195c2b185750e194abe28384c0a55b11a42b790a099ab19ec66a52ab8cf2479a954c53d03854516189819104664a0435e87651aee44d42fc858922894a9e9538ceca1f30c5c87c52a785763562952c5a122bd4a8e34091e6a2af00cc8ab52a1851e060c105465f8b1217e432f4fad8bba18b27bec1c91efa1d8c35d8faca53f137c0fa529d8bba18ba94dc4611f094a6616a92249efb0b7423086b10eaa3df27d6c3091f594a5e6e58ae4a52b0c0467c4f7d99823df432550c78082431a949c23b061a0cba948c75b0d463e12700c1f703e600e4700528f807200dc138528da3c2417c6c7528ba3c231b20f0c2cd03c14a2629d81c4a50f0bac924865aa50b09d401e8272a19f048c8675283a4921952940c47d061204ba36fc3090dbd49fe01a83c8a3af475c52f527d8b4241ea93dc7530e05)))) (q (q (q (ReplayFast.packedGroup 6 0x7a46da50058a024012384c3b900561c2484b506f870a0dfc79650239e6e0dec7a146c78d8e059280bc309247e35da7f2c2d123353f3e8bc8f549ee73dcc309860d18513dce5d7860b176d298e17e8479228248f220cc5350a5e14cc536852f0a6a298c5308419150a184c6dcc29d14b1106620c8a7c9af711d4987911699a30aa4155834b1b3e0a32646cae70aae30ea21cc4390935320616f9375065d2b3e02781a294c714d4297853314c52a5617090e4950305140754a63829629b42148a8a920b481c82f812e91fb3e1482f8cf88c9311d416884950e361c743af8755222e19242fc85dd0c6120c612d85a919a12056348913a902717c49bd47e38cf23f3a2dec2e50d2a46da2c9c52b0729127e02a881488474e1c1f043fb808e127a1fbc2cf159d0f6e17792f486e70b543a5436b817244ca130c26107ed07462d281d085830b040b8854f055e07da142c3030509079e02d9136826b10a404ac42517bd007600e8247026a16c42da8fcb03ce022404a80d703ea0f6438f83992169079e346801d048e04d42d884910d320dac04281e700320054075937283cf0074123869909220dac04689630d0204d42da8fcb0b12079c6dc87e283cf091c7e5807f010a02348d2919f215e42d209ac1e7003a091c09a808901ae02b405985bb238e205417381f7057607d40b980a90276189c314853702664cec13a8fa5067e0cec9db41e7803a091c09a808901ae02a405682e722fe17147e590b70ac2079c85a8fed1919079e2e2856d1f960b9c25993b9024e4c2c9c18369270904d600e8247274a007424882470d320dac09a80c5242104d600e8491048e1a641b5807f010a4ea417385c50a9e15842b681ef03ce05c409a8019002e02b41f0939506e6320488c85eb26e904d60b8849106d6031424883e101424e5419d8c81029a04d48d29375091a09c43118a1d081e0e7c9c2436ba64e035a00fc4db23d90076346801d0b7216d41b593350386408c0e2816d003e02b405483d907b642cc1fd833f06720e649c6861308150fee12b859324663f7c7eb83f70049007e00e85b50b720dac811933501ae007c174812310260cec00e85b506d64cd42dc9023003e0ba406b81230d0205144099017090a022c09d81c502da16842de842307f5204e9198fd704b609d21fdc891110220c443488950f7e204c37b828985f235ea00fc01d0b4216e406b836b0b6a07140b6902303864cd42d88491003e0534144936b26e1007e2d090810b620b7c194801f012e0fec19d86dd27110fee3ab875922d210fc9c4401f803e04649c4436b803a16d485a836b07b20e721b5d0b5003a16e42da80d724b60fec174812300fa022c86785bd06760dac8d245bda32a0e621fdc01d09221a0434c85b901ae496c2d08077216a16241448367120a0fec23a85bd0cca1d8c358934511fa4c6409045bd85fa0c1c51943fb94c628bc54a8a3f120e33041128f731f750a260a6848d0eb24ebc1ef40e7890a41fa00ec01d047a09342df85bd049e088c34080cd01a61a341f090a321420a24174812701ce42d41b3921927150e8620f8429084a306a144c49107c2148c19d90a32142053424683e307520eac85a839f1f4e0a2418a909d1f7a49841a88fde85130f8424683e306ce0e844b1934518a64cdc47e8a8126320a2419286392686043c23a92b70dda1c4c1fd8a269f4f1db43f487d70fc24d94400428985fa0be417b8b12803b1a347d3833b0d321a04248801d051220740a682e90116459423580d71f42049c05680a9220e039499d917b06ce0414311815926420a4c99e481d891a02c483d428989221a647d3833b0d0200742dd932f103a0ba409d8fe505120d9c1cf90d7016602a48bd9305263a1c7c13b82710bba095c99f8a81268a314c9a1822520dd435e27182e921464e027f2c0ad22ba017406b81c321ad0a2624886991f4e0cec00e881d265e34a41ba848524260a24062807d010643dc2f9933a85133e9c174932f0b760cec06b80b3015245ec0938435216a070c0e293531fca05b41449300a16b10a42128a66903b053424680b107c6035c1d493b126a2161200ec5c50a7214bc3148527241e2074174814d091a02c483d801c9f4f1a3434c849107c202c40a6930b05d2031409380e701ca02a405691c51f4e494488385f3216a161499792549f4f1a6424883e10162053498582e9018a049c07380a9015a3e9c2e253b9896612d48bd4fa785d2471429c852f0c524cec40e833f04ae3e9c9dbd39327193f96694854f02e2068c7d4902304ae3f942c253b584e64ece3928270a4a34c2c05480ad016203140a682e9024e49448bd8339095612e485a8584a7630534246907b07c64ebe1d58096a75b0b64090525b8022003c919925aa75748b47aa47e38fce1fac1f487e2a02f0cf480b538ba7160e7a567c2d9159d4ea604690b70ae60f240fa8537201d4e9e7dd89bea74b14e47e5538d8846221c20b8884a30f0b448c34c818676434c849837319014d462f9925aa1af201c382839f2719108e20e8423115500762e286290c4e14bc29383e10142035c19d935121c2496c156809721ae007426053979b1e2ad2837d39720dd4e8e23a847708e6283a9d0c43d07bd4e7e7bf86f6a73b0bec67c539b80b240729cccd9f07c14e5e51c8a3f1aaa28c2646cc8d073d484617385bb2406) (ReplayFast.packedGroup 6 0x12743978f95192619a464d44fb800e1b5c6498c9b02a206b40038c9f099213ec27a8ef51a721cbc3968c771f2a3fbc7ea86ad09ca328a356c4f50c8618f48228fd50002328c41a81ef0d591b5e0a8835f0c86111c320843d067213ac7ff83dc89f705440d684fa8d5b0ebc2c246378c8218fc289828b0c4109fe7e88730830b0e2c64d415182a2001c0ab8c9f09be14b486b8c930452061465686271961061664b8c8b050606147cf42298c86190419d92ae82a308a40038519038605446458c9304fe011463d84f7000e326c0038d39018e31da13fc00704fe325c27b86410c7e3f8c39686f52012414c656827d0c6d09fe26484f7000e01241be8721195a09fc81c8cab0c4632c213fc37d00921d0a0a8c151000e322c1c1904282a3435c27784eb0672001c28c81c30c86111c162843d057210d431f82bf02ae322c64b81511fe214341478cad194e0a0c36b86e10d5a2f6442e8ca3098a150413f872f20da17ec1b78bca8dc3001c1208d6f18fd1b5e28c86308da30ee41a346ad8c8618f40f592688bcb0e1c64d451d9fde411227dc377000e327c1be8323a01e324a13fc4c50a3909be0038c968453001c64141ff8bfe352a0c2c37b192d001e003818503fe08061c4838b1b6507fe13f8185000e06d41bb900e836b0e0c1c48dae830b06140c3c447087a28da0c2c1b71a8606dc0d58d81030e1b443568185019233fc02280cf20aa335a0c2c1b5036e36740d58d81040a06120c3c1b7035636040038377069637dc14184ff036a36746fd818919fe08141ec8df2800f06dc00381ff030e37320ffc007036e07fc0d5903b1b01061e00381b703fe1bd40d58d81036a36746a186410c7e080467f8203008a37ec0c3900909de09f42f28df6840306dc0d581b5000e367485b833b03fe1bd46c086430586111c162843d057210d40ab83d9043237cc27d8205031208041418ff11bed08066db84e509d237d41fe85c5167906168728df2800f07fc37a81b503560ae415f8201093a1cbc7ca8007051a061427b8edb0c8210f431f844319ce08a46a5826f1a7e103402486211dd2142c6a3426f8c86111c162843d086a055c19d85111fe2435c27284e91a7a35146a486691a8108a6141907d031234fc10283d91a8d06160d58d37000f06ac00384ef09ee08a48574007835606d40ff82010dea190431f8007030a3b6c829827d04de0c8c31bc5110bcb102431043239fde1bd4774905304fa3b6c2238641087a10d431f84430646188428580c91a090c8e2008365019233da137c1ff0dea40240648d0a830b001c0d581ff1fde06141b18d78830b06ac24e872f1f2a0ae415f8185051e08a42868447087a09bc1f1422983560cec01986430c82055c260816f202a345a0c2c33b0c86111c162843d086a055c2888ff121ae13942748d751afa36143348d8a800f001c0c28067069506160d581b503fe080437a822901920612114c1ab1af2011c0648cee800f06ac0da81ff04021bd400380c9030a35e40238cee830b3b6c0248cf6800f032400381ab036a07fc100849d0e621b840c2829d045106160c28636800f0cec15f82b903560a3c0da81ff04021bd432182c30c82055c19182170bca18dc76d82051a0e143486b84c119e613940038d03076633ea31bc33b0c8619040ab8cef040e362428690d7098235d427280071b0a0ecc6be45e580ce2c2a191c2bf057206ac147833b036e190c32081570c6213a4260826f86de40ca100c6f51ae234ec24e872f1f2a08046d38283201238946ca826f1b2209fe275841284df0004019903d1a3636941379014840312743978f951fde190c22382c5087a10d40ab866b1b2a0cec2888ff121ae13942748d911b3236843348da483ff06d40db872d03fe12746ce41ff8e5a1be40d581b7093a36042f28dcd20fa06dc0d5872d093a360437c85e51b9a1b5c0db8df70bca37340d58d8118e606d4321864105620ae431f815703fa081410081ff1be6142c2d68f9f1bba09fc95f90d71b6e0e5419184c109ca13a46f886691be90c8e31b863f10d2225419186e8a1af190c3208157067213ac2604669899a0ff41d983448bcb06dc0d581b50c86111c162843d086a055c19d90b71b6e17946fb8ff1098613942748df11bea0ff41a283b31bb917960db81ab036a42dc6db833106763604321864105720afc0ab85f909fe0a0c14790d70982130c27284e91be237d42e68d270bca37cc33490e584060f6467f46699b020a0c27f81890da61c5430084010cd2350a2f2c2050a82179286bcd8105060b0c15c850d043237cc1028b0b06da350c3348d26a16f0cec6c086430586111c32082c5087a0ae421a82bf02ae13ac1c78ff1098237dc147850d050608646f98205161542ce82590391bfd42be27a84f71af1131e26484c71b81089e0228203044d425e34c9292a0470ff426985e689fb100c27e86009fab0de41d984cf06c600041a34e3b8a0616d429f422789ee089a70dc2fb08ee3f523ecc4190a0a14fa3a5c2eb08ca449239fc6b10e950d6e0269094813b189c04e837706b60d2c2c7435b8c4e027476983770b1e0d2c1c28eca813b0ddc20c862706b6027439f435b86ee106431387d906b6386a39fce3f06fe38ea2c7d023212d062e10384fb03161cfc2c7502386be0dfc81150979e5a0e1481150818fbe1f8414c87dca0ff)) (q (ReplayFast.packedGroup 6 0x814591836d1662106c59740c78096031c0be81e91b6e032467f80d5019e367439c8cd683d307a46df804b06d235d411380d51b21089e262822707b233ca1b4c0070a4614940fe8d9100963e6c0ee8323819e332a0f4c051000e07a429183231dc60d1610693948647055c0f486ad09d2012c00383231b4a381c8588d090e72033c670432383d2000c1d9854f0cd20c8c2e2855886470ff413fc0070a46168461d41e980060ecc2a7833b0cd2012c00386430c82055c06a81e90a1a1304274827f0b26362a13fc4f7076609fa0bec0030cd2012c0038c93076605f213fc27f209505f61cf8a64818f000c025817d193e324c1a28c8f018e31dc7ce86fd0e1e0c8a063c589018e4e521a2c00302fa324c1d985890a9e19a4003822303d3171453b417d800616242a786690096001c1a2817d044617142828223098a162416182b903d2030c10e8cf30a46089c6ba41e98446153c16182b103ee332c1db81dd15c105f6001866902fa13a406a85890a9e36442e28da5076615620bec3450066000c2c4854f067619a402580070c8619040ab84c102fa156c0f48d910b8a0ecc1b48c168ab700cc003817d03ae1314001804b0ab6332c1db8f870e6e41e22adc033000e05f40eb84f1098a000c02583b320f21cd4397904a868b00cc00185410a9e012c0038db7099e0ecc1a28d9d0bc205f481781d70ab6335a2f0c4e91bea000c6db83b30cd2001c2c9c3fd14e50d166db85890cd2088c2e2834509d237d42acc3fd18750d160258669182e088c2c480070572055c356901f1b023e041028b34800709f402580070c860b0c2238641058a10f415c84350c7a18fc0ab86691b9236cc19d826f1bba164c0018de109ca15f40f591190d5a3fc46cc84ef0a1a35f410c8de91bca08143a68a3f146a1cb41b686f5147217fc0c440038b26075c6d9827d1b9209bc6ee84c906620cec02580070c86111c162843d086a055c2a787211bce000c6f2854109e23e1c397872d0e6a3e542ac86d119a607a42e287f90d3e17342f08de9149a05d47f840038b26055c320864304fa372419d850d098205d41378ddd0e42075c6d984c90096001c24e872f1f2a1b4466981e91b32000c27b8d7d1ffa148a001cde71b663e546ee84c9066218f481e83fd00060d1453f8a490aa24b0a390c007219a348a2c9cdb304fa37241378ddd099219a4025800702ae1c8466987311bc21b447ca872f0b26379c27486ad0e5635f2398c6430c7a4d5a390c007007205f427488071bc219a46f385939b6618f41fe8a73144e155c53f455b8ab61b4228fc447087a1c82263c6430c7a4b421f5c44727410c8e1db83ea83d7190c31e84e503d6161213ec04b000e09f468e90cd064636dc27a84c70b26332c28f872d1fde1bc40628cf28de3011c822459384fa001c68e803d1b6619a41af85931b221bc46dd83b714ee37142dc93668b2701dc191800704fa347401e804b0b26075c0ee91311b75164e11182c3056237143988a6d0b26288c2d881f68e630d7c1ca4721a1620f7a191c04b000e055c26f832306be190c32087e709821ba628193668647137c00386430c82055c29b87fd064514161d98a7689f33ffc9b344d3800e37fc4038ce084fb1ba464d86e904fa134c6cc84f901a2334a27cc6e90cd209f427c8de107721412269c669044613e400390cd007a012c16182b109a637747fd80cf03ed134e6f08de709a613d4859872f1f2a1b440678cd28da300ac36844f9800e00f4321863d100e1394378857d19a6366427c8de50b6237b227cc04b09f2032467d46e9800e09f4866866906be190c31e850507660ed437484df0e4215f42d793668e43137c02580070c8619040ab8dff19b640bc6d08721098214242818d85217637f2390c3fd0fdd1ba61da83b30dd21c8463b8007100e328a390c00706b61cc2374c3b3076a00f41af83990e421ba47f08731819e32ea374c3b5000e433401e86e9095605f404480c919ae32d40238f8a8e4300f4003817f09ca1be60678cda8dd30b0c2238061267601f406480748b270d7c9b34505800e19a43f5804b14ca0d7c321864102ae0e5426f832286c734ac4038cb884fb0d7c0258007056218f415f815704fa13a426f924f1a5e0e541bc427d86be190c320843d088609f42058d3108061fcc5348593098109f61b1827d1a26140437f8d1686c70d7c3218641087a110c1b1840d0dfe345c28290051a4e1c1c3998fe28a0b190c320850509821fbc31283fd1a5d0d8e3f98a69098214141ca427d8c8218fc2008d130dfe345c02483631f3e1c1c13e87330c423f8c2828d268dc314dc7f6437994de299c2f18a44841f190c31f820f243d0c8e29584c080970ddc02586e103f60c8c64d837919250c8e0258323192d1b861bb900f0cd3001c2238435078e201c1e2404b8cd2012c21e8323088e0f7a36bcdcd1b6e0de46ee466986ee001c7a545e587160dfc6e6432386ee0c8c27dc007206d0e1e0038447086a20bc83f83ca86470e1c1bb832282a3329c64582c3057208640a88c8e870f13ec1c38377000e40dc64d44fb800e09bc64f8377206d09be0ab84df045105461028a30800f001c0a881ad0cd209bc28a90d71926179464f426f89f609ba356c6430c820cec9c7466989f605440d680070c8619040ab8c9f192e0cec28a90d7098213942748ca31956) (ReplayFast.packedGroup 6 0x1a7e15491928cd31fdc467853906760ce4008918b1115197e07781268bc30cf419c846b01160f1a2e6c2570ab1164e235808b024d163e17881268ab711a467a45598be20bac13a454184ae0c5c91c45058b3a171a1dccf370772397226ac30b051911ce0b3827684df14e4316422788e211d423b847304dd06e618b91f48097089c02585370371131e19e8339229105fe0db817e8957008c3d3404b8902004425c84b306760cf419c83df031602cc2d68683093603241cb804a892f1194241867d093509f61168f88844f0cec19c8395037300440dc814b10d106e6008833b067a12040c583df0b1202640dc811308ce04fc13e87bf112a0bec7ac41b980220cec19e848107be1e1c16780990022050c3df82fb03721abc7ad812a83730044113404b88ca119c44880230f0d01262fb863480330c347fa4011892e0ddc25984ab06721564008804b06fe150400c853f0c5206cc3138f331dfa3cd42e6804909a9012e0088559092e0ddc25984ab06760ce42a080190a7e18a40db81b30c4e3ca428281b91df5006600884970ab2131c2a04011892e0ddc00c801106f60e1402580688ab30cec19c858e8a830cec19c85411e460e2c790454187060dfc797451f88ca146e23f849a8a0b0cec19c8ed9013513f6243844a89f70dec1c18e3289f308d40598286821b122c08644f1871238e2277c30b065e4bbc16f87a11b961de2274c47706021ae225ec5370729062e24088088047008c19d8339097a163c24b84e900960e141c58f23036e06cc76c8efb031618a404e8f2903733cac1338283109a217c9ba8fbc83170ce419d84bd09d2008c0258385092e0e2c79181b91e1606cc77d858f0b6a16ec7938f250a82062c0648e6e8097125c19d83391e420e2479d81b701360cec19c8f2107123cec2c78629013a3cfc7a082670b9a012a274c023092e0cec19c858f06fe0dec1c18f2f03663bf40248629013a3ccc79a85cd09ab402414186d30e2a13f20c5c0450315134e8fd86a0898f0cec0649202897b008c1bb8019002201a4011849786760ce424b8e2f06fe38c224bc38506f638da1b1c363240d0da612b82e7222107a69cf8d8e825b0b7c84b4023825a0cec19c839700ce008c0f487ee867f08fc0b381f4821b0cec19f810c84df0cec19f83688047008c137812d06760ce419f8f371e42125c1ca86271e6a100c81488be892f008c230849726c2125224bc33b067e11c423b847308ea07ac1b4c7c7021a1f52162c33b06724602137c3391e6e36cc6d884968047008c09641eb86760cf4246826e80470ce419d83950a6e0b1419c833b072e12f4011846303d5008e08d8023002203ac32284b909560ce42be88a306d23aa406783b71c9112f625c84b3095612f486f4497892e12647b742c5858a11c419f833b098e102c23a8339072e019c3058804898f11cc23b847106760cf413787c6858b0b141c3c41f084a22aa162c2c506720cec1ca833f070e40a2262c2dd0d621d548ef8cc0870f14dc30588da858b0b1416e873e858b1d8c19e833f2052197c900412d858a222c230833b067e04b49b0849508e211cc23a8887021a2252096c12d05ba0ce4358875519821a8403b91df0a9e0f24440412d858a222c19d833d0d76221420b8887090a0f7c04c80b1025a1efa1b4c3b5076632f21b1cf7f0d410d7e2ce83dc858b221419d833f0296050c43487bf1ac21abc7ad939d110e0a7423f8d9b1ee6102a13fc5dd229509f631f84831edd09be05883de844f489444241eb867a0ce48b483c70a9e01dc65e41e987fa452a0c4c02f2171061e2a185470439054625284af0b01031e14182050311012e26a802d0d8e408a003c60f0815000e003818700060e3c27d40078096000c86b84eb0672001c3218447058a10f415c8435057e055c0638c970d5a3fc42868c8b051e32b4141815082fb046c0a640c7818e000c003882f1945012e001817d06be190c00183390c8213ac27c800321ae012c1af86e9193d012e02581e9191e322c85d8ca683d3000c86b850b0096322c65680490e7905f61c3871e818f001c0018db50e3e111c21a854f011a0f2a001c0030cd209f40ab80c709be09bc6d7817d1ba20ecc9b386430c82140c26088a30b6a37620bec27d04de19a426385bb1bb1031e13e80c7192e0354001827d1b5e37340f48dd10096001c6ca817d199e07ac6bc8f93018633da0f5d367000e147a0bec4c90e121ce40be8dd3216233da0f4c27d1b5e000c334804b000e201c3988ccf03ae00ac1da8f9d0dfa3e54354872f1b0e33dc0be90b10e9a374a0bed0af1a71031e0018007018e05f40f48ca31926201c1138c7709e234e20f4c1e903d6089c37c81e903d6089c0ab86410c860cec6fe850d098213a46ff83fd0992000c33483b51f3a3e54397804b0a3613dc13f8d84844f0cec00180070c8619040ab880709ca1304277850d1a72337a0f5c33b0c8619040ab8dbb1b7e139428684c083d319a4025815703d236ec27281eb0e621ab46c881d71aea08147cd41e989e2000c02580070992146c3978f951f3a07a426990cd06c507a602584f10006132428d872f1f2a3e74334800702ae40f400086f9100e13940f586ad198e1ca4661417d818e0cec00186690096001c32182c30c820ae40ab8df11b6e201c27281eb19ae1ab42608d9d076a36042868df30432))) (q (q (ReplayFast.packedGroup 6 0x38ec9b345d780224c8436b44db80060ac415f862904e50fae0018d1504ce34ba1dac0030d9e354c66381df1b41062e0088341018e190c16184470c820ac421e82b9086a0afc22180cf0dfe1c1c0ac8509036613047c891eb06b6136c26e84d9269603247d8821d0b1216d41f58d9f01fe1e1c0c582c30562000c0f8863f076a07ac36783851b210ed62138aea831710d422383cd05860ac400181f12416062c35b875d13fa18f450b86f7134d062e21a8447079a110c21e8fb105860ac400181f1031607ac36786691aa6331c6c885d7076a24aa0c5c18b13351e1e31e8787241618f431f8c3512b62de49628c228e0f031c37f82b9057e1c1c313828e8f0f27d447589c1258a27b2383c011009a190c32087070f0e01a4296853502864c923c3c14320591c1e313804d0c86190421e863d0c7e110c383800d001e40b4084840b045214bc0a0869c8e0f004402680690a5a14e429a869d0982050499146ff818e189c064843d0886103c7f983ea8daf14b48434341818e1c1c6938c9f00060d040de804f2542004401882c3088e03240678075004a03646a14341993e0d04693803125ba01a21a0c6d71b6e0d0464f800305620afc1398271006201a402787868daf000c15882bf0dae4ed437f46d78006358c1338df50e4a349a1a0c79106821b5a3c8cc9f00a24254693478b851e290237fcd9d0006358c2678a1f03b6076437f47879b021e1c3118df68e0f035464f4525835e14941a246ff99ae3dac6f846d7836a1b5a1a2c3450a4517962f281ea8dab0e2c6be46d38006321c0ed8ca283d707ac6f046cf80061b4c3678d668da7076c0ec8cda899f000c16182b103e23dac086414f899e00b40ed814e8d9f077465f466b806a0a52280c52f1709031e65880c7009a3532250c0312029031e0638d8d0a021b4c36784a102b219ac35646d3818e3634280809d018e363428086cf9bf20e2c6f645019a9a056425086ad09860d2c280866b89b618ba280ce0d000635b406a8dab1bf2368c39786c32122338c82b8d32894300440ac80031ada03546d582b105720cbc32182c30c8210f42218dd909423534280840b0a261bfc14584c1036618d427084e71bf238140f98dc503b60f3c55b8299158914066ec84a11a9a18dc706840325ae29a2250c01102b2190c320838306f637e46e2850909ba1302063cd4d01aa36ac06386cf0da61b0c38a85010696383427f82830c66000c6b68761080218042508e03019e338a280c0d51b56031c36a87071bb219ac1bf8dec818f031c6ec85011bf6032468740c78696383427f80c71bf638241ec8d0e8f0f0ae415f85f9051e3faa3c1c1c919da0c4c1638d5902e2014c2a7874f03e51dfe15d82ad04e11de600880812661020e00880831dcd01f603e80e88eeb1dd453d841f14f11dd6212877188362a0a3a6d3450e991dae00884e509a11d3e00883ef01e109ee006827a8e9b2fdc20d8bfe8e73109457546699b1e270c6c7929913f1062e47292991341012e0e4873e80470724117821c8023008c02580110cd1008e011818b0e711cfe18c8fa28e7319a421288b48e6b0c2c79c42278622089a387ce6d1df23c7a370c30d045a3e0232fc08903e1178629c85c88a3b19fc3a744ef85b24892263c30919f112f634c85370c6512ae17292c0878b02cc10d435f8a6e172219ec1df03b23c52162c0031aae0ff46b441eb8006026c0ed8d98821b0b0c39c40238046012c334401180221b84212888480470d7c19e835f021a008c38781eb058a16247da8309060e05043b8433d80461c3c0f582c508ea0cf424a435f821a051425e81eb058a008c2c4889926d107ae0f5802306be0f140088880878b04341af85a1058a11d42c483e90f7e43b48d6437d88da197a1afc6e102190b16086835f058a004444a42c5821a0d7c1628804867b04342c4871b0ebe1cfa19dc2df0e150ce60ed8e5085430c0c7da402380460ebc086833b067a0ce41508735267216c479b8f431e920df427a84c91f8e3b5c39680010a390a8608684c7004604341af8589095611d41e284551f6a12541508d650e390f16086835f095611d401185890f42114c7da849505fa0c1c181871d0f061dd43bf875504761e4434c84ee8047043419e8339098e008c1e2933907923bc42f0810d06be1e9c2c4833b03d61d5c3b58721813243a22f0c077089a04341af858903d61c82011c1eb004604342b9854f098e0d7c2c485e10e991dc62d087b08e9b1e9c3d087710ed6114c16d87439ef644d239fc66505fa0c1c2d0882c804704342d785b1098e0cec19c802320de3fb4448472182361c84255913500461d8c41186b127591cf60668a988e73000c0f9437d86760ce479b8f4306fa3d2225cc2eb224512ce16c81dd024112ae25588e0844f0b9433f832e821b012c33480110b1212e4259833b067204342d68739044e22541ca853d1009089e3e791350eca1af4184804b0cd2089c097473986760cf424680c107bd0e1e234857e821b04341c3473785be0cba39ac33d067216bc99c47338d624892398c31d043d1c86390876a897b0cec19c8011097a21a2395cf8f06e51ca618288fc8e43008c3e9435f86760cf4245835e8e1f1154228878a8e13122c37ec5ad07c11be6044824703e91bd62b88dce8dd315bc6e746c785de15c432a46a985de43ca263c469098d) (ReplayFast.packedGroup 6 0x139c00182bf056209cc2718d9f01c610f431e863f0bf20d2c0168a4516ee2de430983611a5a489c4e08aa91b361cec3a980990dee2db493e8b74805b0d2c0ac86ad09ce0f341338d488003004401580e3009a05640c585190006190c2238641087a10d422180011ab613d4016806f0186144c260871909860fac812803f0e5a3fbc1b28d350086011c0d3828b01b233ac8758fa48187000c31887251a2901be02680010886111c001843d086a356c016818b0056038c28c82b1057e01bc2fc840b16e24ecc318406f802201340008443088e000c21e84351ab600b40c580e302b2190c3208d6b0a2613042618124805b000c20084031ad618dc69a40018022062c265804d01c6190432181590056000427384c10e4a144c6988d1f08060492000c0110316013401581590a32190c320800109c6130428986308003062c265804d01c614640168dd11bfe13d481282670e5e1cb43618fef0c6205940008d4506ca100431b402d80060afc15882730316132c026802b01c600b40d883eb204a00fc39786c302c601ba03ec0d9207d01be008815904ce33846a4805901b201f4012402d80060afc15882730316132c02680e30a32291431885f9005a058455486c3021a0904397820f204a3e1c6e9402d8c7e038c5bc80c703b62dd434b869916e62d8423a82fd0d6a445a015c0e3009a062c063802b005a132c0378daf204a1cbc3618d1d1a7a324c1ad81af1b224244191406f9c8201bc2658641087a18f42218c9719560f3c81282650e5e3e543618ddb190a17dc27086231946102c65685570806309a037ce41099601bc6ea80c30e5e368c3118dd68187347c0618d3e80df390426586410c7a0f3c81282650e5e3e5403781b51a5e188c0c285f701a213840a741b5818635020c2c6410c7a34bc65c85f70da21384695406f89964094397872d1fde0e04378806f197632e4061c0d900621baa037c0c319ce415c672402d802205640018447087a10d42218d571ab6132404d8ef507021cb465f8d151fde00dc3788d3519d601bc7af402b81c601340c5802d0006355c0ac86ad093a1cbc7ca81850056321c0678cbe830b000c6ab84c306920b142708d671fce026a016c04d01c6062c063818502b21ab429284c30c7a12743978f950d8606d46188c93005a0d1c64283af0aae075c2c18ca2836b16e41268344830b00440268d9f01c605640c585190006190c15c863d0c7e110c0c281c51c9e148c5378a7122ee184c4c586311b3649943a98a451b96299a0c2c18b009a056435684c301c614640c281b5005a0fb40c580e3009a05643568519030a06d46cf80c704ca0704318834b1a910706270843d0886188c20784a1029f34ac68d8d3109e6053a0dac00305860ac415c8dc11b2213840da81db03e62b642f992bf15520a7c56241858bba3904318834b1a79038e0c58201031601341c1838b1b920e2c07185dd00060afc158827302b214643568d9f09c607040c2852503d6026c6f283fd099e18c455786130b420d820e0c38b030a16240ac86ad09c6038c2ee8003057e0ac413985190a4a133c0f5809b0b8a0ff455741b589ce13846dd40e38706038c0da8dd50e4a347a071c38b02b21ab46f384e7040101360c5804d030a062c28c8003009a0704158863d057e038c13983791955038e0c58519000601340e080c705720afc311828f14a607fc34c80e283ff062c28c8003009a070453640e3853a296a026c0d50006062c28c81bd05620afc1a080e3009a0d6c1388069006a080452d829f1489038e1a08003031614640de80c705620ae415f828d01c6294c0ff8a5b0c4609cc14c8a4481c7038c06383410d2e0ae415f828d0006062c28c81bd018e0ac431e863f0daa0dd43118273079a0ff45288a4f1486292c229838b0c910f360018d3486eb10f4221840f06ea0a0c52b841d14a90dd61c58de88683038c34c80c681c7062c28c800301aa06f41e68a6d006a0ae415f8341051a000c28c81bd087a110c0718375206a10321bac2bf006a0ae414686410c7e1884252908881c714643188443087a103c01a84cf0a32190c21a863d057e1c9493880e306ae0dd42f2863f144228bc51485ff1a610dd60288375096a1de485043cd818e062c06a8341000614640de83cd0c4608040ffc63f14e20ae415f828d14a610f4221840f03fe29a21e6c2bf031603541a080030a3206f4158863d04e60f341bc8d48879b08040c54341800614640de82b1057e0d6c138866b079a0fac5228a49036a0d2c1a043cd86b610d43358003057e0ac413882c3088e190431e85f709c207cc14a802f076a0f345138a2514460d0c68e43fd8716175a0d8c2671ba9062e0c580d503610d0615f82b9051e000c158827306820ff46c58a411c150d0615f82b9051e35d45208dc283630d04063818b0b7e000c15882bf190e06c43ec862904e632ac13384db0a1214fc26e8c9307fa140226dccad05720afc3c58c8a836306c426d86291955136e6458003190e190c32082b105720afc2ee826704e6136c3138cac89b700442fc8283051e20fc36b418b8682062c26d45d784ce379a294c011264214a226dc641018e136c31480030c860b0c15885d70cd213640f98c8f0006321c36987e5195519a632086430bae189c26d82b9057e19a40ac84b5051e14fc34c90808cd3190432185d70452)) (q (ReplayFast.packedGroup 6 0x1f6021807d061a10da03ec4490d62010c185870104421ac40a2807d108e1e5494c88ac80fb1ac431d811100860bd403e81dd25fa210a0eec44f03ba4df43bb4701907e215494c81450ef5112623e804305ea05643b186bb0262026417a866506520af221bc82706160c3414d8828857b16243878207040a39aa0eec255022218ec96f86bb23c101f6021830b06220c3c412880b0f5a203440c876f2532011e90286ae80870af40ee82b1065e1a6402192a10ff5010e25d84ad0c7a15fc0008159001e057431486270a7a0a3c3eb83b50fba1f7c1f5804300fa011a15ec1dd0562099e007802102ba055c540827083bb056c0ae81dd05ca0b1c21b81710a9e20520eec2bd04ce077441082e30ede0b7c40592c51031077615e81dd04cd0ce646b85571141099e0ad801702ba1c0416341dd86560af413380cf02ae077419c8e5503bb055c0ef81dd1dbd0af6224932105791126197815b02ba0cac22482c684cf05c47bc82bd05c60b7c16492a104ce177429c884b0f324a8429c88d708c24a4432647c788c24a443504267a54212ec25685390afe212c007802102ae03a475a82671d250af63ff82e30eda118416f87dd0282052c3d587f51f0a11dc3578f5b1fb60af43ef47bf861e0b947bc47b182b2005c010815d020a49340844787903e1bdc45044d589021e1a15ec159002e00840ae830b057a1352280c6ef0d621d5428047a785ee0be441447a18a9e19aa3c8c59d1f5513560ac815d09a91e2e34187308f0f1a5c24d478382b2057418a80ff0c260a5a2fbc53d0c6108860a3814b028608843c1884284431ccc2fb86830f0e088442087b3109e2144370c2fb08fa2412110d2c5044117de25684bf0e6617dc010800f01d21b843bb879d0bc63ada370c78b10821ecc91186af1eb61b84193883e8dc30bec370478b8e661e2c2f182208f1712b425f87330bee3ada3c3c777053e1e023c1c29f10d91cce34785f48e5f1a3c6f1472d8a724a8237fc83f02060b9419346e18abe364c42842838e661aea081c0210c36005c141810302820c9e14d829d10810a0e010800f0c3603a4224815902b6057468982c705ea0a6c14e8841061a0c3c18888270f66214423e91e11d0a1af414183270eca3a1c10286668893008400b81150892040c00781130c3603a46884449856e04540ac801700420574224461b801e00840ae815723f908ae11587828a9b044c31e82f11ef1112614682bda5e20a3a110c84f053e21da10ec313044107be2ae81ef0cea10bc21d8f97055a15320f7c2a9056a3e5c219854c83d7186c31b41198b3e19da086c1911f7902e608b8119004a1cf48b94011861a0b7c0e486ff00220af421f8449058209c40f5872d15b90046086830d03920b7c7bc8f670172004418682df0dfe02e40f782770392424c27080c503b708740ed821680233d5c0ba8039002102e60868eed061a3d9c0e482df1ee207c40b986e1098202e483546e185be07240f8830d021a3d1427290931ef20e047e980550dc11bfe0e4810d05be0c3437f916d05820b1a396c05700ba085a392c4fb1c5d1bfe186810d006e4614820410d861a0b7c197814b028a1bfc15f800304e6190c161863d212e18a43118725021a32cc0f84725857e000c13882730c860b0c31e92710e4a0ed49479057019e03140758f39038a005483547258bba18f4382914b0e332bdc383c42515d11c16487842512251bfe15f800323391bee24283670eb11bc631c84590dcd1bae17c8225256d1b5e35892228dab018c06b46d3828e17962f28bd08da316247da46cf8aae19aa361c3e10d5b162490540e381c619ca268c01b002a134230ac61b0c2a03422d5c5ab24b21bea338c481081e10c424d466b85a2440c19246698c1617a42eb86368cb3072410b8f770ed607c2324cf5b1ea518de243866e8b2b11b48ac8dad0b2a409a2fac465211917962128bc48baf169c2d180d08b7f3b041418eba8b733bbc81444af85d617c494141af895e095c25884a5035d16a66da90d10791165617792d507b63e5c2b280d081c7142c7cb854301c5157e3068d4e8a4b150c28680d08a331a5c2f044f588fa13d2289c6af0ea61402048c34f01220f1a280ccc10d4201dc2a78dde89eb0c247ad875f0dbe199404c85891bdd13ce24583a90b460f8a26dc03b0e0a0d74273865a8023004441844d180224cea267c0112109132e0089070899300449a044c180224692250c01121a51276008917a883b00443f1440d80224982201c01125990ff600892e287df004497243ed802219621e7c01124b90f360089264870300442d44379802219c21bac01121ed0d960088fd686930044652434580223bca052c0110149028e00880a28683004487a4323802231f2162c01123910ae60089058841f004488d4201802232220ffc0111aa107ae00883ee83b7004426841c180222b4a0dac01118f106c60089118835f00447fc41a9802216520d3c0111fbd062e0089170830b00448ba417f8022459a0b1c0110abd058600885f4829f0044887412580224032079c0111ffd038e00880f281a30044260402580220092063c4870c1619ba061c23d043501be0d490c8809b00cc0bf4047850634da021c0031ad6099c705402d806a0d5a015d0a905220682000c02b009a056400086ad09ce062c28c8631005601340ac80010d5a) (ReplayFast.packedGroup 6 0x1034696433d867a394a1e7c313079d0f4621d83d0812311ac048406f800601ba390c45b02390d0618983408e1f000c7d9407b848e01ea0fcc2ef03f1163e306858e83df19ec0f746ff8b5e3e0a08cc31b0231134600684d08cff0c2c7de42c3856a0b0a30dc6d31279157e341855e809b137c02642a38c7a46f2129c2a304a5147617692f289970ba486743cfa4da0f3a1e6c31307990dd62428374850b18ec1424279a63609e2201c36509950d0611a9302841b083495a4329862e100a00fc4d9003d0c8e12592be85870b0c1a042678d020c8a115c4870c2a19ca110c25f0bb5038e33f80e30a39087e242927c82e30c44342821e82070bbc3df407b811a470200cc70f097612d40ac815b02ba055c111801904560b849ae81f10a9e05c4133807b0ae21ee42d6830b0652040c0628223057a3a0c1018f0882070b84111815b02ae20a432f810280f70b84111815b02ae07c4044822100f5099e0ad815d0c7e0c44163422185c2186a03dc22104460b84390807a8443088c0ad815705c207c403b935d0a9e32f43bb82d700f602343c4845d0c961d4c7ad82e10d32088438581410f2a1dec224876884571c3c0ad8157044608ac9ae8f5705de0bb435a837d10ee099c3c0422b8e1e056c0ab822304561bfc15481f10e5a033c99087fa8e5b088c0ad815703e201dc2a7857102b6055c111865f0dfa32f439046ff8446153c0b8815b02ba1ee437f872c8f7318f4969472d8446055c0ad865f00f60b9c14f86b48dff15c4111815702b6197c37f87218e5a1ffa37fc5710dfa153c1b1422b8a9e1c3c11580770dfe21dc65e80890f011bfe2b888748457153c387815b02ae088c0f882ef05da0b9c43b87810f8e210200cc22b0e1e05640ad815704461bfc170872100311bfe0ab815b0cbe4b2c3c087b90faa1bfc43b47d58f62053237fc15902ae46243b186bb086e21ec136887484cf4b14436422b8e1e088c0ab815b0cbe1f4c0ab815b0cbe0c840ae932100ce000437f826704560bbc1be47d3853e1bfc3ee47d186360b1a390c0c503e1197e176865e8e1f1c3c3eb421982b2056c10c82170b121c823e7c6df040e44d203dc4bb095a056c0ab81f119664d72014c02900f63fa23b7c2cd059e1dba3dfc57126b907e60ad815703f111061678fce87a311041e8840a8b730d9c2dc47b385fa0be441e47b18e96088210ec15902b608722bdc1150c7a1efa0fcc57b03f11eb611f87fa8f3b0b3c22f811e8ee701f434e46b586fa210234fc2dd1f9d0df61be829f084a210a1bec07d0dfa234442392c5115901f634f86fd0442186c173807d06fa0b3c35a877306491ad6111809d0ffd01f637e82210c360b9c15482650d3e01f410f879d104a1eb4111809d0d691e7637e869f0442186c15482e70f6201f619086970d0601f43ce47b183d211fc10f87b10f5a088c04e842b0fd11ec621587b086fb0bec17e82f70fa223741be88608f63229c0f488248f3b1eb446c478384460c9235ac7dd0fae0b9c3ce469f8d3e230420d88b08d3f1ad4341869f0c3608823b9c6ef0d62488c45b46b58442186c17387830f6223144108479053a1ffc43087730bf20bf404e866304461ad23d8c7830442186c17386fd0f5a088c04e81430dc21eaa03ec15902b6088c516807c8f5b48f43d1cd730ddd1e0e110861b0552056400b802102ba0a743c188628f3b05740ab878d84fe09ca359c11f0d661aba3c1c28d028604123b9c1590f620a4a387c22301391c0624191428dfb1e743cc87010dfa1e52380c70108c61352380c22102b6055c3c4845d02861da438087a30e1e1dcc14486f725d21dbc2a782471ead1c3e0ac829d0ef60c4c90e470182b206e414e877a8dff0b9c30d46fd884a1e322dfc6292541163e0ac815d062e0a3a224c4771fb510de36f927322690ed60588d0086fb0c540ac815d01fe205a19cc209040e3bda193c4750cc909b618d815902b632ba0eec46d0b1d027699092a100860564007815b0042055c29c809d0c52077403e80cf0192085c154831926ea0c6c13641dda54214e402181dd10b60a7443a41dda542027431385390c524c840ee87b1019e010c0ac800f004205740ab828f0f060aa49ba831704db088434e837d029907760ac82930b7e216a04ed2a10a7a14e4990804302b2056c0ab80c903ba027403e821719da4dd4133409da5424c8429c853d03ba032402184bb095a05640ae809d0afe16046d684690cae12e4154822104ce0a340a6828f0c26334409b875884cf0c9c21b409da5424c8429c853d03ba032406780430c5e099c04e881084cf4a8429e84ad001e422431792a10a7a14e425d84b502b605740ab83c904da0ce466c87330caa36b4133814d23ce33b48f28cd10df909b678d8edd1e223c541c28e4083bb03240678043097612b40ac800f02b6057431281dd076a186c2f8826d055215fc8448217051e0f2403e844906723a72224c80f053a20321dac01701e2010c0ac815d044205341da863d08920aa414782678dfe0c9c133444982b6057416383150206216a1dac4bb008612b42bf82f3103e005c078815b02ba0ed419382c7062a10da0eec14703b910de41f8267853e214a0eec8cb084a22c203ec83b103e089443a404380fa010c154826680fb010c187807d0f660c3c185829b0f6901f603e804306222144185829b10c5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x53c8d58e00877309040b3901287670cd419b86e6871b0bb40448788870f015c3b0433da69e0cf200fc52d02ce3d5c00f8ccd039a17ac0124233862608cc8a3438188ea11dc5034121a2f20482071c31105ca11a4071437d8902418a0d5c1ab0eed02d627085450049003e00780b48583003c16040e3801e038a115c00f04550de6007843a86eb003c2924365801e175a1a4c00f0c290d1600785948653003c33441af801e06ba041c00f01050b1600787788453003c11442bd801e100a15cc00f09910a8e00785d484db003c24e4267801e0a8a10ec00f08390866007840c841f003c1944209801e0ff2100c00f07dd07fe00783ec83f3003c1e641df801e0e020d8c00f06f106a60078374834f003c1b2418b801e0d220c2c00f0689029600780a482ff003c1334163801e0b120b0c00f05710576007820e82b7003c1004159801e07fa0abc00f0361053e00781a8827f003c0d3413d801e062a081c00f030903a6007817e81a3003c0b1409d801e0582021c00f029d009600780d08043003c01240198a6e422200bc4692575003e09e8019002e010c04e800f02b600840818f7101d204fc00b8ea0827f010c0ad8017013a040c7b8813d027e055c0f882ef0d6a003c01080e9003216fc1be8e9f10ee178c4364103802e040c021413f8086005c0ac81571942077a09ec017008602740ad81570cbd040e0ac81571941006600b8043013a075c00c407d8c164192021c10300fa010c3f0813f03f1040e02187e100fa056c31e829f0fba0bac81887ae8087055c00b804305c2056c0f9854f00fa15ec3ff81df00ee32f409e876c80fb005c03e815d0fc2010c08187fa82bb01f43d5801702ba0c8410e88010412006411281d70fb61fec10c831321021a3425742098f560874400847d00fa082417d801702b20c943768f5b0ebe1b7c21b866501321f6c15e868d0ff5087603e82090f560bec10e83250dda3d6c3d88f530fe9087600b8019044a1f6c13687fa8413005c0ad8157059a0b3c3eb865f0ed901f603e814703f31fb43fa407d83f21f8403e814c83f31ffc00b815b02ae010c0ef82e100ee07cc2a78145197a1db20efc01702b6055c845804281471144274402980f21b646c74017897612b4104801701aa034c06680a3047e07e401481df0b0100a60ab83c90052228472183b7076639620fcc4ad001e0d7405184ad0412033411a80d5001e42241c684bb096a1c243ac41df870e3e82014ce5d013639fc79b8f4d00da135c0ef83b90051028e10487fa802f0cb4069858f0afe11a41d182092142028c3f0823503f2028c3f0857f0b1e11a48508fa101aa082406684b50976084415b83a3002e10f2051c58f0afe11a47d090a10746035410484bb096a005c051821d056e0844066843d887a108c1c6c38d2669087605182350afe163c23490a1074608240fcc0cd0c7a19447bc843f022a153425d84b507c616b433e814c814715fc2c78469214219440fc863d0412088c25a84ad02b2056c25f815d04a21f5c05987eb059a200417e83250dda087405192b1022a1eaa10ec0b30fd6200417e858f0afe07e43eb82cd04460c94376875f097612d410883190626087485f87df1aaa1fc20fcc08d03f115fe10487ad0afd17fe230866a8aff17fc2c78209097612b42bf86fd0d3e08d405987eb0ee61f8234fc5ff041209442c784ad097608242bf80d501a61a7a37ec08b23b91a7e256800f0792422429e93348bff082412487fa8b1f0cb410487ad04121dbc2c7869f0f0617fc43a469f828e1a722ffc76f262608242c7813b04461e0419286ef0eaa1e1c46b458f8ede082411187410d3e01f498c86fd0d3a1e0c2c785ff0f4e3f3a3a0c23f0fa61f8234fc2230fc21d0411a869e8edf19e43b7478381661faa3b7c2090f2a1e0c06a876f0ef615343cc87e104a20c4c3d7c29d0fbd1e660ac815723e51dbe10487950f5e088c3cc88750ede1ecc1924799903e228437786b11b1e1e623d7c223046a3e9a3cac78302b6055c177908e8f0712ec25687ad0b0110f625d84b507c21d64108843d091612048528f788f030be417d87ae8e83203c3c0807910d51a7e415880f10ee21ac0e382db0aae1d0437b45ff897612d425684bf10e2206c44e88390dd61e52104c5ff0412093412787e1048e1f5c11e87db02761db406986eb255a1fa22ffc209049a093c3f0823d0fb60be411187ff027601f437e869f0fe9082612682470fae033410487830dda1bbc2ff8755100219ec3f287ff0dee1fa23c1c24d049e1f8412387d7059a08f43ed82f90f0517fe126823d0fb6093c3f082f91b2e1eaa104c24d0f56093c3f0823d0fb60be412387d70446056406a92530dda3d6c3af85ff0f6a200436f82091c591ed63d59193062e1f7c94a91510fe117fe72285890b3a44d4400421d874637bc10e8fb70f921ed43e185ff26f11fae0ac815b063648323f3c589220104fe09f807c8fcb16748dc47e385ce416a0c9c4530cd502fe0c980bf0435196e234865a8a3717242a185ca81771a5c28d40b5817602d4012840d25d51f5629c82370f8f070c01981bc89bf097489f404d809a36a426f81571fe6141c1c8853f2426100a387c05d0e1d1efe303825f05211e261188f768ef70bc49b64109801a002408447778066397a160c117029e0b023b4d0c707911cb614f8a468877) (ReplayFast.packedGroup 6 0x2d2300c6411f7d128e300871501690fe61fc8fc2816b02d4251466f83960862336c2fb05f226da334c29d179516062e5854f02b21602333cddf220e3eba19bc2e1066d178e22c85e325b519562f585f3034d19462128ae28c9b0a745874011845a004230ac589054117de6b08c508beb1a6412287368a271a0428945d7884a31522eac42518a116fe6cd871a8b2b1cd49cd867e8073055c01c43b98a720ee4319458f8aae00a22c0cfad0c9915fe245818a8af719e41ed818b8ce6180c0c5454d85ce059c12b878c8a4b14dc3b045139aba1674301860902ae0af429785c089af1a2c5b444c99ae6107225fc699097a14dc2e58f750b92142c0ab44bb84ae46ba259c4610d5e1d4c25986a087f300541fc44af855a1c2a20ec6bb25010cde12283358d321c2a05ac335016a107445d40b5816a0cdc3988681083a22ca216c6af0e361d4c66091df09290ffe0ba900682fb0ffc012414985de32a41aa931b09ce195205ac0b5023605240a68335097e05f219bc51302f90cd60be80b508aa109421686b71f0a12bc19a830906061f04289884510ae03fc3098734866b05f42148425110605f428980b502fa0cdc19a916f08ea0cc2257c17d0a4a05f405a842d0d6e3d5224ec68d0c5e18cc2e385e90a4e03a2216c0b502fa11540878337066a18ec23a842c88af183c3028024883b10940bec149115e1074439841b117a05f414f829d109210fc42c443b839e08620bec149083a05f405a441d829222bc05a814908b6107446a863b028212bc3e5441d8292135c45e841b115d0ffe1f990e087fb16440f741198c3e04621d9c367074647fa194c75f066502d60a48329115e02d420d88bc812311ac04843318ec60cca05ac329029202d446983b30f9622bc19888d507fa0cd419b811108fa1bc435d832108390cc60a48329099102d60a483290f2e18f423680b5115e109c444841b117a024608983a3090a1bec048844b015202b41fa8020816b115c194814907661f2c05a867911aa18ec25740b588ae0ca40a483b30f9622bc3cb833107fe02d446a43ff82220cdc19a863b09750cc66d685dd06620cdc38883fe87670524194849c86db122409e8138841314dc31982091fb10ca619484250f1d0cce1b386650cc616242fc843a86530ecc2a68429084a107c44188a911660cc419986e90d1a040c256836d1e5907fe1788679018e07fc0818543068902d6245846d0c7a044c33c821d1b5a456430484ad0bd217bc05a83650652112c33783f90c4a005406e81dd018a033c1cf84228a9b109445c44bf884a107c45d817111510ece1d98425097d0ece2298639022211dc1d986bb1ea60514292c42510dd144e20f8425115114469738395069a069a26dc31d0c3e478a26bc149099345444664457829213244578457113d13262278451112d12fe09d87c081c7122c07144ad85e211b426d81dd007e28741ae84e30ef5127609d879687fb1e5c0a2887282930ff40a4814b10ce109c437440d89ea144a1fec40d07da0ff2206c49d08190ff625f8143093a052420683fd09ad10360a48463099221fa1fec147029210341fe84ad0f0910360a481470a2211fc24d868f0819144624e81490a2214941fe872f118e108444745258f2610843c243fd88fa11841fe451190fe108444d44e9a30e1d8a26ac46509a9135e26b87c08993109c44b449d893a052444684271165127624e9151093a052434384830b3a357467e849b261614448a643fd866a0cdc31d81110dce0ff224ec143097e18ec17e84c90f8211f40a3878f08be1272264c4c908ce052421384d5111913260a484d708fa1324213878489af109c3de44c9859e043c22b863b066e0cd438986af244912fe45d8149084e224a25dc47d0e2512d61ab835500124dfa256c4270f1d1036447842711710526206814902861f3426a87c10862106c3e2829d2052184c3db4471a47a1b5c377443f84ae479221bc367272643048ed83f307ea16d497b81a706a20292206c14b0292050c3dd422b87560e541ce8035027905260a4868f0bea0526115840d086e10fc0a48471119222a43c984831ac2126c35784331eb62da441b8305025602641f1859d118511c631c8111066e0cd423d841b11761e3c2308713093a1abc180855f0959052631c84670292126c2388483117621f422c82fb0939103623e8309086e10fc31c840d093908ae21b843f0c7211fc24d844d045612be184847d093908ae21b822b08fe126c1b38757013210c48148467087e22ec3d28d610c261abc4328f5b060204aa115c47f09360d9c3ab8431205210cc90085a30cda032411591bf09ba0e72256c77d1ac2215a24ec111066e0cd421686bf025d10fe21b849d118e11fc24d84310866118c23388a50f3e052c43c82fb0f3a1abc3af92012052100c2c485f911be11f43334437886e10fc463849d883622e221fc4370d06237c23e8309087b0fbc04c81310e761af42fc876524360d9c21dd083240110de34d8683086e11f423d88c9028e1e9443e829d2296219440185dd0c2617da21bc437028e1a5c3cd44378c72044419b833508c21c4c3579206883b4a0409782fb10f91036226908c8807182c81443fd85f61aec09743ef86ce1b0a1f6c4830d06126a077c12325da03ba01cc1c9055609740f98789007200821e6cf5b0ebe1f3a118c1c90462)) (q (ReplayFast.packedGroup 6 0x35c044814c81471e0424381a10922028c2ce867b07fa464c6ae81eb83d60aa4133814c814706844f28bf101462e9a165c679018d068616980b11a02068421287ee83430b4c1658357034204ec0588d0105a2114c390880b084a2bac3758c3e83430d5c16582d3016234040d0813b12c64c643908aff189a1bac4c04357859602c416981a102761df41ab873108521eec4ab8ad903d2305a1abc13b0efa02c4680873106ae1fb414e8ac086af1bbc35884290f76256460c8d8f15b50b2e16980b11a0206843ff881105960b441ab87210162340413c86e886af1ffc0588d01100611d424a871d0fea1fda1a8c42518b90b2e40881a105a60d443ff80b11a0209e41ab872105960b3c09d893286af0a7c5cd435183420b4c0588d01101d09e6058921306a20f848d8836f04f10d4690982470b320d440d384ed02ae14bc1ab87dd0b95205e73e8f1707c2080c1b08f0290230b4c0588d011021205614e8b5c90234544402c4251009203e14e8bd685a70b4c2128b1687ef2fcc3f9880908ea125438e86b107ee242c34d894487ef10941fb8bea85a70b4c05881a117e620241838fb50b1246c409a4809884a2ff23f9c42517f51f86909827984f213b2169c0b10e6245443dd8134834306842e182d3016204ec68087e110121fca406c259010a03aa404c47508aa125438e86b124461fbe14e8b0c8fc302c4680829d162506862e182d3016204ec40481a10fde1a343f0880e8fdf4d1c3f7845112c11fbe3f7891483430b4c2e18809034202c468087f690170a744a048098162340422a82cf1012202c34687210fc21ba2405c2cf08aa202c9b78225053a2afa405c29d15861bac5df480988aa02c468081a1100611d424a871d0d62488c402c29d1789200e14e8bd88e434da49b78589040a081c1f083611cd10b4e2e182d3162a2c842288475092a1c743588803162a11445908475092a1c74358813b123a3e1458185f1162e1c8403b880514650b4e40485c3016204ec680880d1016251449a894f1216249c22882ff0c7611d40e382d304aa253424a868d0e3637ac371480b8276202c346880f81da3aca406c0b10276203c406894c901f02c440485c31016203634687e0901711545668bf11b1e1ac4607871d26bd20263cd81a18d1a0682402c23f0f61200e54b8d8f02762472400d39712691ffe09d89628ffb08942ab81928ff70a7458047f9973610fc5ed47f7853a186a3fac29d1ae62f5a3f9c29d12351fb617c87ec8fe3363c9118a9a8fdf0b34112936e8fdb089492943f787ee363c9128ac68fd715a422b47e9815209b23ddc3670f751f8666c9213097215a43efc1a721451f761b380b68fb709f431847d7a42617cc01246a78d4e4c1c98447d384da07723e8c3611f5216641f047cf82de069a1bad01b06e902de29b80b723891f362f485ef035100e60e48038897f091425f47cb806600c43bf91f08f5700d41ae41fb86ce429c3d541f383f635fc0f947ab86ce12148d887571dde1eaa298c53100491f262a185030b5e16b201cc19d00721d3c16347c59fb62eda01cc25f033e00e227ec63f09f91c2684e80f706da0eac38447c389b24a7a3e0c4870e1918661f986188f7b109461f475786ce1d5a26fc0f909bd1eee24283e107be420c1d487ba8c33186411047bb8a16402a3dcc42512d11ece27087b2800f10c4217800684fb0e541ce8035217908b611681c905c243f413e47b7884a307a3dad01b1c751ece86d81f48a8b15147db47b182ce43c47b847af890a14dc1b385c90b964b9c2cc815680933dd402447ada20e3e823d5c5490b5913960fb84e503e11d1682685ad0af21d123d3c19d02020692223c447240200023d2c45308a22cda3cfc3891c610d462cc81a709da0d4413c479b884a2fe22acc5f124be15623ccc395006a0e723cbc5c90b8e1e5629381568f270b9c7b6478f834e0dbc831478d8be614bc31a4789848248aa3c3d02d1fc11d1e20c8cd8816f1d1c05b4785a45a4de213cc35509ce09e23c1c2fd05ee276a299c1750be614cc88a42b988d20ae23c0c4870cf244ba08cc48702311df634087308d532f7c4a1929916c1170e33c87308a2f090429885c48343473424285710d520f6c36384310bd20af40d3860f0a4e0dbc28b85c3082a016412080ff034114462148be8876712141b385370a220eca21bc42513bd04f62128a06816f0d9c2428437027a02dc9bb477b9eb61d7c3bcc6df236a44d23bbc42513d91dce08b92568edf1094501476d89ba0d723a2c1cd03ed1d0631f81c90fa11cbe2ce930a8d4f11dc3534715820203e40104297a162095c14b45798af2159c012418d8be20632389c3c7196e0f2a388c62304e909a600182688e1303f409e812500e914ae295853300491bc6214842518451ba614e829f16bd176e1f985da881712148b1840a89db055c15e852f09d91b662cf8fc88c9f059c7b881f50c9e43c236bc5990b9103be08981c901de036c3dc46ab875609b2118c68d05de15c436383db0bd208c20d8c3a30ba606c20f7c59d2326357430481ef0552180c0ad80e90d55048616781208ce7066415e457781c2492a20cc5770aca00921ffc5f11fed062e245818b0ce610642bc85f307fd1ad62548e668d3f18bc3ec86348d37114c24a8f8d0ded1a2e34b922a8cfb116497445e7853a2aea05ac5e70e8a) (ReplayFast.packedGroup 6 0x316a09ec2d300a605c41fa813d040a050422884ed092a10941c044ed8e361d7c50c8475060e0cca1fac4ed05a7113c09ec205000e014c2bd813d05a605c428b42d38af6093c2288475092a1c743aa8141137a1bdc29b869907ea172430a89ac827b014c00382050af6093c22881710d320b4c0a0813c8af7093c2288477092a1c6c38e875f0eaa13b40b886991fb20d7c2a781450b1244d45a886a1124513b622884ec840b081413c43f582820cdc4cc420580a6114410280a2840f11dc21487c4840b05c434c824f0af608140a0842913ed081634c824f060e3ed42c48f190b920814103853907e915ee37884770af612522c6c56d20ed162e12782e10d1115ee38d83cd1e31145e0a089be87a3143c7c843b182ce010c19f87b30f61001e02980070762093c1e890b489c71a5417285f119b2472c39b82b324910f4634a85390b96146c3f586328763001c051427988520ec2051c4290f6d001e06580a300a61a441b38279000e0f441a887b909c611d41998763084a1ac41b98b8485a70c1c36882d289c70c1c18489ba895b0514479444f884a2cf2169cf4f05a63c621facf05093e39fa169c205040e17247828e7f0a76127a13cc17100a5028e0a080538146113c13c82d30146014c1fa87bd08ea0ccc3b286bd084a3d4c4fc40538146014c227c429269109e609d8491029a0b4c0518279076a02dc14e8429175509e683380a304f20b4a205c29d053e2d5a201c5b50f69028e1d780a286eb41341ba426b8ada145a134c26b04d10fc6245857a872b1a5c91b427d85f61e0a118d1cb046107be33d81ee836f1b74387410d862604320d7c313035d01360db804c81730adc05c4279816234040b4c29d1779028e05182d304fa09e41ca8403089e0fa40b483b1884a2c920b4c47522a20fa48968451090a10943bb8c21022210741658289098a4ba414e8ad512a2153c1d88bad048e0bb404481f503ee1b9c30983f10816103c1b880f9216a05a4092444fa2a21bc2201c2d3014609f4201839488231664307836f01cd0e561f487b684f309f405182d3072a100c1f480b11a0209e4208829d161510462128c2105962b5213cc0b11a0209e414f829d16a9100e1f4868d089e109414f8b6e872b09f405183e905a602c4680829d176509f605182d306ce12b402984110b1614dc1ca879906ba13ac27180cb04fa11dc21e842518be2cfc16584030e721be49a3427d86ce47142128067131d032e1b38537072a1e641ae84e304fa471434686530b96032c3ab458b83f60264208876f08ee04c421286bd0eca0ccc62e44ad816e128c30580b10b71128e05881fba36207ec28585b888230be417e82fb137d100e26286bb1ea50fd617c82fd16710b4e16983f508522f721fac0a305a60fa404a42d38f360b4c0298367238a10dc2128bfd01921b0a029c48506ce4b9c30584030822420c2dc83f52402014c2d1852b0f320d16054802085a7028c05b834505a61cc205bc3670a6e471411580b7072a032c3d584e30b95113e9098cd9097215a40748433034e48ba115c48906ce14dc1ef822b24e90f461b38dad095a09f48df8625019216e2003ccd90972001c810930a868b0d145f84357884a2faa1a2c48907d22f94058836703f646c41ef850b07a10b4e05887ba834317bc2f481a70f99028e0d080a305a60d5c22784a30b161e941a2458b8f4a26cc4df89bd08ea125434d871d13321d5404492e9053e153c4d5833f1309128e3d283450f4a26fc4738475092a1c3438e444f86ae0b4c22793590689113e1ab82d3014606844d989bf08a211d424a871d0d620a7c4d5844f11ce473c4dd444f853e26ac3f8829d135a0ffc4c2435785a6028c0d08b2122c22c544d7830908a21ae2169c2d306ae4c142278451089a128c34684b9053e2dea251c44f08a230ea1abc2d305f2068431b835708ea4da424a858b0b1a1c6c3918f5b0d4a1fb40978475092a0a7c38e875526d2162437484a31396261c4cd92e90a72091c99944a388ea125438e87551af6100439084a3036a155621289a0894726344cb898f0f524ba48ea829d0bbe1554251472188ea125438e875526d2162439093191352260c9b792e90a72088c99947218eaa091c38688e311ea14e499992e88e1b1ac49118d7314091ba650b89c9134e265497491d502ce08fc8c8435785a60be405181a106ae04f2353c54f067d18de16982f9014606841ab813d08ea125438e87230d621a943f6829f0c6e1a9c4e2899b24461bd447446a7a396473c4d0922311c918de4d38995139208fc0b385f1140643c4911865f11e50b4e9ad81a10146458424a871b1eb60b4c94082d3060e06840519161092a1c6c3af833308522772169c1a10146458424a871b1eb627a40f5c305025d028e0f582d301464c141a2c2fb06ad0ce65708a7719922dfa169c1a122a21dba165c2f90ff907ae0d082cb092216741fe867b090e18dc0f592f88597124433c82cb0c12168c1a2814c8147121c0d080a317e60b4c4d78477092a1c6c7ad8fdb16121c342ce8b1c85a7028c5f981a105a60ce4276c30506af11dc35c4339a3a22792169c0a317e60b4c353809909da0d5c2ce824722ba205c3e8833889db11dc5f984950e363d6c276871d0eaa3f6c5d486f7156913b67ed8b9e86af2fcc23b84950e363d6c7ed8ba685a745440d089e484cf))) (q (q (ReplayFast.packedGroup 6 0x2540a08c0f000e00e404a8023027605042288475092a1c7435880b71b1e253205bc1411599008e18c80af247603f407b813b028234040e4822f0046010c83585891ee202dc1f480d700ce2f9205bcd0108a20fbc2168510812b06841f48095053a00e400380af1a0202dc2128bac834302540038039015e340409d83192476473411e81a105420a742128bc687ef0a7456142a188a211d49b484950b121c7439f86b105760ab414f829d0542363c2ac892485432ae49118908834302540038039015e340409d91cd034202dc37841a188a211d424a871d0d620a740d0869b1b1e24fa0d0c9091ae62b0204ac1a107d20252061c23d0185025601c8141016e02520d0c0070072050409d91cd07ee2024346823d027605040578d0108a211d424a871d0d62200415085890e7e0ab40d090a30cad10b603380d687df11d41508495126a1cac5a94331853a2422102c9a70aae285a077c3132005030e2d085e10231014e11e84850b42449c2e485c7075214bc2c24039800e00e4029914f0ede11441f783e90b4208143bb405380a603bc19880c302070a7436940c38e3a1d5402980ef00720cc42288007047a1b6414f80b30b42046410280c30a72065483a81030a9e4ba450d89cb13ea11d40da83e9053a267434d89d8823308f4059913881df00e400380ef0ede184c228811907de0fa405985b90eed0fbe24a842908ea10b2077c0530e3a1d5401c8331000e184c1f7846d01de10dc14f89c90be2095c255c10d250d10de11e84ec87df184c1f786f7053e272c086899687df184c3b7838d053e266c0868982871b08f4189811305da07240448f7709ca18040ab814f2345014e01c8053086d00e6198805300720e34369829d0f350e3601c80070c2602cc2dc80a2870308d40c88067255103be178863d0626044c044822f1dda03bc0ee40398662014c003823d095613b436c8039084a0e0414e8bc6870310a421280b307de0a745d640398db2109421480390702308a01cc0391b361d4c05983ef18421bdc56a4039862608f417681c9071a47bc32f80a7000600e2276c1030d1a166c29385c889570e0409a438d862608f408982ed039202241c6860109ca076a198c05320cd0b4e7aa86490d5d08c605992a480a705140294205816646c20f5cf851b1e2ac2029c2d3000e014c11c876f02e207ac1868c710d224bbc39b820483d70c340f584ab12f907ae18684ab1b3611443578f851b1e2e5c0088afa80a70b4c003805304720c3425584251409014e0b882d3000e08e40f5934708ee04b40b8845100a608c497783310d5e10947ad8fdb178d014e23b817117360dcc3578f5b1fb62f6c2148053186907ae00382d304720c3425581ea897b168489c41eb8d3208e425e82ad03920cd4214851703d512f61869152885b27dc1c0c0b30b4246c2169c2d3000e1ee43b781e902e211dc1c08afd1b360fd616e845108590e0621281711efa3172198cf851b1e2aca169c00704720e0419882d3084a23b2169c17108a211dc25e849508524d1c18483f505a512f638d871d0eaa1bdc6cd8918895b1ab41af438183d20cc42aa81e9025a05c422884770702125426286bb1fb6105420e8ac2882b08e41868335055a454a1c0c71b0e3a1ac47c28d9b15650cc618681c922a50ca68d8809902610b8e2ab8c70840f12e42178431242617c417282430e8e1cdc30782b30c5a15642838414840b2e6414d8bd883c7069c2e340799b1e01e40f141eb92b22b6c9468bb4827b0ca435740538c2612f2003c053000e032e2128c3a80a7014c91480070f7a04f40038429084a30f40658c12827b014c003824f0d3219140a0813d085227ac1c08516827b107435887550852109409e814512b904f634c824f0d4204f42a792130b8e1e340d3413d8d420dcc2a78fd916d9001e198800700a604f40f58b4d0dee05043a989bb1b3612b20f5c007066204f4029820503d605c463841eb82821bdc3a98f5b02e207ac50c4205840a04f619881d7027a0fa40038053049e081c1719229165a1a6428b42e3840e014c127833103ae04f41f4800702821a6428b8b2b21da0fd2103c053049e0cc40eb813d07d2001c276922902821a6428b89f7186a07a437b895b0ea60b8c7ad8335040d07ae23b81ea89db014c127833103ae04f41f48007060e050434c83f50a2e27d4276931f0839145e1b385371fb2146c98a44ed828a25621fac4750dee1d4c3aa875f083a0ccc3bb433187ea0cc422744ad82e22d3a198c3f5027a0fa4029824f066248a45528b2d0d321eba198c053049e0fd409e83e9000e050434c84ad06622a8c3d78b2a895b26643d789b08663014c0a0830906610fd609e83e9000e014c1fa8171095a30cc638814103f6286404c8477060a04c435d84c5028a25fa256c3f5040b04f40038053040a0504183847507d213b44f983330ec6131425644ed883a13140a287b887eb04f41f4800700a6093c0b8869902820fd42768c350f5e2bfa276c24f028a05c439c869902e20fa419b87af12b627dc26286bb040d0fd60298007027a0fa40a0824f07ea1c1c0a286990f5e25644fa841d24161ac42c483730f2e484c5bb43f5860e014c198c14508ea014c127813d07d20b4c1c088e5133e131419843818d321ebc3bb42d387d2107426282d3084a243a169c6990f5e10944a84205884a) (ReplayFast.packedGroup 6 0x46848cf8269027e12f2005c007003a05d4005817307de47643408451232607bc82490f905ea0d5c37686ef1eb61d5420f849506be0b341658225141a386c249840886bf3d4c4d14357883e0d5c168829d064a2aec1128b0e86af2bc43f68b4482e7002c0ba801d000e107c289829f053a046c30d8b8b02722a12005c175003a001c00581730cf243e420f829d127105ce005817302ea0074003867916d243e420f85e70dd61932005c17302ea0074003800b083e13b448f829d208e24e2005c17302ea0074003841f001647641ab400b85a6002c0f489a282e705d400e8173064212441f8831d029905ce00e80070a2605cc20f8c6682e7107c003801d02ea144c8898173168602c463a84af06be1bbc35885f712e10d7e1738fbb0cd22a1411180fb01ea0ec20b9c513095e0b9c2458173062e095c2a081b90c1a01648cf8677203a0d942f5910a82c30a7c5c6408f822a1f8c0b090f08017283416989728013002c004808f0fa505d61af813b083e05d41af8145003a001c4f08ac9086e300c0f78c00887702cc11a819122a910de23b86f70ea630047ad8fdb017a2e8a1f4cc8d18b50d7e0ba801d000e0d7c0a0841f07d23354600435f89220d7c0a643e9883e252456481e918050d7e00e800724520fba124c249044d0a5e124870a832f033463a417382e6282a0bac007268a065c003801d083e05140ba831107e105d691481730282282a0b9c47706bd05860b3863f05ce40c40e5831704ae04548d0817502e6058410c9065052e31d2135c1991f79065e20f801d000e065c2898c00832f0b8412186850e1504e6044823f02ce3dc43bf81cb04da017c0cb910c803b001c0d0841f0039014e15d82ad04e90076135843b00a6001c09c8669086e11d400e86ed0dde3d6c3aa91cf07d21bdc629440987d20b2c20443e995763f6c09d89a2803b11d42f387ed053a29548e78b0f179a1a6c1f48baf00ce00740614437886e109437786b115c6363c4b2443785fa11d42f3925304460a7449c8d8f03d21abc5e6875f26f219942fc8589093a2f2a09cc43b00a6001c09c80070ba904e609c84370dde1d542128ae30dee473c62944378272124425f842516762b8c27c85f926f240ac3b187550dee10dc2594495895a2a7209cc139092a1bbc35889711b1e2bba24ac495168613147aa8970898b1abc3af93790bf2043454244958fda2bba09cc139084a2cec4b2849109f21e742fc87848273125409c86ef0d6210947aa896482730bac12b87ed12220b4c4d18315091a02c42ac8138892b1254262849109f217e49bc87630d621e742d080b322be23fa27cc10d0ee9131654e8b4503d2247a24ac47508a212fc37786f30d621c5c24a84ed1b1e131457844ed92220b2c4b944bf8fda1942135c43b00a6001c13584bf083e472c33444bf84d610ec003841f23960ffc5424409853a2f32135c26b081112f63378fcc84d710ec0298007083e09ac14e8425178109ae248826b097a06d43ba426b84ae0b9c17e847509221d8c33285890eea059c1358273231a17ac33944bd8eaa1ac412b82e7097a059c13985dd26223d544b944bd950e35cc47f443b80a6001c20f843a896704ec50644af853e2e2a21dc29f046f10945c0400f846e06443ea800f19da10ec95344ad8dee2d12205c63d05ce045418a8257206246840e585f1233e4a1409f82191e71014e0298409800e0fba1fac41f18010fbe20f85d486bf2f2c7ed8f5b18ce0fd44b8435798ce25c40f48aee80a7014c003814526890c2e056830380c2035a029c00700a604f49a24053800e014c155c41f050310944b24053883e001c1408052854317ec05ac5fd01690a060a0816d884a2fd2029d3a300a605b40d0c41f0bad05b620f816d092205340d081eb884a27fa0d0c24f0d1a11440d08425092a0fa42568c1a83431c6c38e8f5b0d6247847c28d8f16b2472c55d416d8922063c0a64053a7460684029841f27462f3c634816d141d014e20f8c05066e014a0d0c41f034207ac4f08c03174648141fa41eb88a2093c34c842903d612541408a0d13a626dc4f783f505fe1f9c1af42818d32093c15086b1098a0a046c78af085431d8c35d91351fb616241af8bae8503131425f8c2683d71c742df8d73141906862288491034212540a6830b049e1a6419a83370e6e0aac0f58763047617e46bb8663060e26da11dc63305220a3c29c85271f2107ae35884c503d5068638d871d0d62363c0d08d731805068619b8d9b1345063e127869505ca1c2a0b6cfdb1eb60fd2029cc6903d22bca011c6ed0966494a003c02302da014c003818f020603e430984f90e59063e0c780070046014c0b6840b242602cc24285a103520f8c08c915d0d56470a0c7c0070046014c0b680f9053e068207cc6130626044c17481af04ae484c0c787a720ba009407c81f9249e49bc0108273039e09a20d0c42516f5014e029802306ad05b6003802300a605b41ab8425053a02bc6808bb882db014c83340cb8d2212e2029c0530046032a09ec69904760c348a984af0185014e003869901861a64003823b25de0cdc02940c1818212f205bc4090c5500e614086e48047008c01c8007015e16aa04ac16d0389008e01c8007015e340404a8805012a00e4003813b028202bc6808023016e0fa44a68ba7181e2b345f2830308ea04f46c740b78072)) (q (ReplayFast.packedGroup 6 0xcfc1e48435044607346e38f6320621e4c2ee9089209a07ec8cb862a868702341a143db853a1fe420f8c6885df0ae4177813b00160234058848d0eb21ee41a1c573048e0f242c6841301ad0cb6212896a85df002c17c80b105dd0ae609d82b9001602c4246907b065a162448a82f90fda1bb43af832712fd0cb60589231065a10a420f890d07662442196c5990b120be43f686ed0ebe0c9c20f8975087e484c0d3852f120e0bce126816f24890bbe14c858924610ae6005828d05f202c4918858905320ae4579841715d50ae621f83f685334eac193428d85f20894220426988d212e20f1c08d0ae61da403d402983c600a4603829f00522e4210dc46b0439081e235809080530934014405580aa0f820eac1d505e60b1a0f1c24f0659066e0cd879f1c79066e1c2838b1c65054671e83831c6d05260328061004100a625e8a5e801300a40a88008824b036480040098012050409280290292002420591d6810b0214834402b80560a32092c029001204ec0a48167047e17c48788124801300a400481450292078c0cd82070ee229ea0cdc24305de059c1978c81152a0ad42f68f71033610620f1c6910011066e0679215221904967b88473101a3c1a004c1e30012475a04ec50b0049002601481490436053411f81670112077400491591b5a039432f8565013a049402f819a8437086c0a6419b8336443210dc029029208fc044864e83c700a40a483ff23962a2a0a4c0290292090c34883db053215c40f141ff8166077c10d4149805207fc2b882470d1a1bd47ec80ed029209a45f78bf717c60d0c756426983fe00a43468571048e3f6414f8b83084e2dca0ffc1ff180d057e012852925f505460468cf0805305440af802902eb11a42b7881281d316f40a6402982be0544014869502e900a6014815f02a22b2c13484be8053057c0a8868d02ea05440af826900520ae45f74029805203a414e8bf681d300a420d81510d1a057c66c85690aba17c41f9921308ae03a4293862c87e70a745ff402982a21a340af84b9086610bc66c854f239e09a45d2893b0052449c58843c5847a16841e240198ade1a3423486530bd2474c9569061034e021c00c85c084df0934915415b88d21a342b786530bd246dc15491d307fa056c2cb8024844f029c8b541ef890a063e3b982c482bf063c0af8aad05362af20afc15102be16f40a0824f03de09bc11384e3125e271c5ca804707e5138e14d81ef82a2057c2de818f177605044ea826f1276363c35781ef1b362f52137c14502bf063c137829f031e057a137cf6116c9063e0a8818f09c609bc52f44ed844a28ea271c26f097b0a7c525426f82a21a341374249816242720a8c24918da05446038af5028a05044bb8a1109da1072124ca8b02a2092460344b388d2145a24ec319015e04542468d2d0746138c255423b8c761d7c36d86e304761982196c32d25150fce2778d8f18710a66348928a843b02442c9415f85362e920a8c15f05320544621846909f2284410e8c6d053205446218469097a07fa14cc151188611a4259829907e6284428b849c853312cc5e88151188611a414c44ed8d6213bc62b4299853233d45c844b382a2310c23483f3142213b41f992ab14210fce57a8b4709660544621821d18da2d1c17c84690c7a0e8c92986ed1eb61b7c263809907e6318210ec151043a310a28bc81309fb02c424684fc8a2302c424690a109fb41ec1ba875889f302bc680848d1a5a0e8c1f180fb01ea1d641628fc306d63e841a7837889db0c54058848d213a0e8c1f180fb01ea1d64162837521410f2e1d183ca89c7112c20287588957123408a83a30162427422585771ddd11b62f88257027e12aa222c47d25650fce24283cb8ee6121485f875906ea0dc42364349890e11a431e83a320f61d643b984f306e20b141e58d2506ca0d241f9844509f9131624580b324ed11b616290a08123022c1d180910e250ae614e8bba83c315d415c415182be2bd40a8897703c211b463682fd1b1e1abc3af8315053e2e4417585f104ae173421f928518c23f8423c90dd1e7111b6955815e83c32bd44bb8d8f0d5e3d6c50882fb19f231840f0928118d907863c0815e82a3054409d8a1082a305440afc29d17a105460a88c6d05e211b457a81ff0be2204c12b84bd0a9e09cc5a3815f0966071c3f6852103c107fe14f8b9082a30ebc33c915918ae05440ff841b18c112fe14e8abc897b095c2f884bb250d12ce1128af483c71b1c2f481e2895b0acc0edc2bb04b6076a134c68d04d1048622f8120893b2e4414c8bd082ab072c88f415382a60554371449585ba1d0a249c681225d11d6297856d0b95057618b8d4f0cea057430b861d0b2214c42e54451834e1e5a079c5eb01e509fe13f87b0879b0bf435786b1079a46a221bc45d044a0be436744098d06182c338425382260bb43a0423b8bf2094a107c6810475023e12b8115011e1f8c0e6919f0bd6083a1f8d05f09dd0f4687d8fd88017107c003800b084a30da1e7c30912090ec67e081b907a215021afc2390e6d01e62ab82db00f10d5e13681268477095c18b860d192a08ea165c23d0b420f3a137c539049a17242e5851b0ad204fc31685e90382455a134c2eb0be2336412b85690aba492409f826e82eb093c2f884e30a7218d20b9c24f067500761738115062a095c885928504e6) (ReplayFast.packedGroup 6 0x23c081803901ca04bc8b282e90226046c1328007014e05dc30d831304ae41740fc80ef04e6073c010819d03723ef42fc813f205605bc549417789220a743a640a784ca001c04791650072039404080a7004104be002876e82070514047c00509220534132800702060d44002808f0ede0c2409787b9000a1dbc23b83ce825f11dc4be8afb025e1aec35884ef18b5040e186868506bd03f60a48c20811f002c23480fd04ca001c17585f10cb6158c236808f0ab618f40ca803901ca05dc0d68103268906b68b29213004a040c2128bfd035a482a0bbc0050436040c0bb41ad8b120e8c1b78485030a0f9a0cac08f030f00148334177883e2782053c0ab049502060e780a7074e020403a41658156076a0a4c0b30df503f625284a703c103be12b80ef000609ca043c1af0be617ac0fc82c301a2053c7a840278e4a13ec27840058016099400391a704ca001c10e8b6904ca001c043843f04ae08741d78319025207f405780fd01a603540f58d2d091a20742d28759041a0de40f38fbd004e0d3c1bb813f098605dc00281651c4d001636086c921321b2c00283471ced03f613280070632021c0578257223a10fc696848d0eb203d40f382c503d6052207bd05d03f1021e1328007050204ec1328007043a0b4c11a80f70a5a03f40c3862f0c42021c0ca81ad23d209da0cac25b015e0c6410b82ad1a5a3f8413a408784ca001c0578086830f14d41328333000d021e04381fa81fb14d413280072426077a07bc2d304ca001c10e8235015e0c6404a80f70c6a08d413485eb030e03f40ca86210c6503f60e181bd019e019c9aa40f7815e0c6491d80fd01ee0db416281ea812b018c04a42d3827609940038281043a099400383b51a5a18d41e581091fc20b4a1e5c0af0df61a7a1dac265000e17cc199c5eb03bf077c40e42d39ff609da10ec265000e49e413280070282124434e863d04390a060578319022a08bc0e482e7009602348498658830f061c9384279845e07241738d82843b11a4104c4f9093907ee11a86d483d7073c7ee40918c7e122c84f403985d2164a003c41f012207ec00382450d321cdc13c800a800f060403d8091000e07ec0f5830508ee087401c890518a500e60c08091000e07ec03d821d041207ac91483050222093c16f891112e625d40e3863905b60cd449c84490d7600e48154209828a02420fdc0070ba9064e3aa841c814714bc2b585ca800f064c00380910146093c90986990f1a04c60d38174814706040fd80a3060a001c0b8814508ee1bec04c81310d761af43b283331ae64d1a0fdc007084a023c62d4193812201ec3b78699000e093c10482ee82eb171c2e4852701a1032e16f80ca82db16742e44091801602440c081fb05a605b40ba830503260a021adc68106b5064e98686fd0a9e064c112865082eb05d4629435b87461f942ce848b1aba182405683dd0c06149406885c0869311ac37e808b0f590b4e048807b05a509e615a82a91e3907ee048818100f60d244f08175141a114c17c81fb0cd6153c37e82788693024403d834387660bbe214877683f708944c881fb13450b4e833829984361bf432084470ad6069a048c0910ba90a06169828084f311044774091800e01ec83380910c7a086a048d21305d2164c37e821b012215e422180010c1e40a210dc2e90435098e242863d08d20d241e5424b890a44f2048c46b01221bf431f92bd088d08762de800a839711ac31e82f10439062e04890c28303113c0058343076609e20a4c14901ad04962a786fc8197092c344408f88d2032a03dc141011e01ec2128b62812706f43e38180811f0a6403d813b0016123c058907b0b4e0c7412483a307be016c279863f024a0b9c04681cb011e024c9c884ab0212062c29984311fc21304388883306c9024e90987d7012504968ec814107ea04ec005848f016241ec2d3831d04920e8c1ef805b09e647640a08263242603dc3eb8365058a04948e182ee861f253415cc13500150a66005807b0532050409ac4910e9a0ecc09a4299828212443a684a3026901f618785f480f701f403d80b10532107c58242999a021fea146c589103901ee005807b00fa02c43f2828d1716105c5c2428d876a205203dc00b00f601f4146813b083e24b2146c13b01621bec214892880f7002c17c807b00fa02c4246907b0b120a6420f8b8e80f7122417c807d01621d6437d907b051a0ae4046807b09fa406c1e4841301ae088c220407b811a15cc9aa807a85731094555407d801601f415c8343883e109459d433f8c6205648c1813e85df094406b85a904ed024e24480b10eb20dbc2bc8092824b04941e484d90c610ae603e80b10df609e2131c48f063a02c43ac82490df60d2a0fdc16700f501f60fd807d05d619e4131800a80fb002c03e91d905de0ae404787f68573023c04682b91b71024e04680b101261c22177c08f101d01f68ec800b07de01f430592130b4e168c1b287d705de14d431842ef863a092407e80f7058a02c403e85a70b461f5c37d832104a2035c2d4835b04ed07ee0fd82ef0966002a177c2eb001611a49208115016212340d842b9847e09fa0fdc2ef03f604ec15c841f12e90ae609d843f101507ee00582ef05720be40fd83da8397072c7ee41fb811a11541738321092202c4246907b0eb214341a1869d09fa144480d87450b5a)))) (q (q (q (ReplayFast.packedGroup 6 0x2b7a18ec00515950c6e0028af4861f00145724303800a2a0a178c00514950bbe0028a3a85d7001451542e5800a295a169c00514bd0b0e0028a8c857300144a542ab800a25ea153c00512a90a06002895e84fb00144974279800a259a134c005151d098e0028a7a84a70014480424b800a29d211bc005151508860028a6a843f0014599421d800a248210dc005168108360028b468413001458d41fb800a310a0f7c00512ed07ae0028c5683c7001450941e1800a30b20efc005181507760028a1483ab001463641cf800a311a0e5c00518dd06f60028b4a835f001457c41a1800a30aa0cbc005185d06560028c14832700145b9418b800a2c9a0c0c00515ad05ae0028b910d1e1a0c5cb8b99170a24c497f8d6082c300140a38b9082b711f421e41498ada05aa095cbfb0256109c5f3403f8ea200fc333412b981a00146048481029210cc8938b1f0862050c4f3830502b6300c3ab8367240240a404c872f0b1217e40958c110d7a11f4923415b88362fea0a4c005181242340028697181104be232868f0935042e3208643004903f694e91d481d30aa486240e39b361bb206fc08d1bbd028e002929715590246002899280ab0d8402a8fa880f7181c11040198902112a005c479222d001e30991b2800b0014048800b0032001c212842900f5024620f82370033001c048823d0032028c00581db09220dcc1d0829f0d6e1d343ae869907a1024600c83730d6210a405192c50016001c06f8091053e052420e8bdf02820bba048c00b000e02440a486f081bf107c9628c508147028c21284290016001c07e8c52803310a4212800b0032001c06f82aa8147001c051800b08d218f400c80070922065a06fc14912a1028e18682e504724b0200cc019000a002c003841f084a10a45c0807b82922dba00cc29f028a0ae43cd40078302001c0a0800b01460c1c003807b003220742c483270ec61ac41b9842503a9028e00381410122001c06f807a803304ec003c0070016109420f89ff0686280a003c1810032001c23b83051209001e0518019000e03a400580e3083e10944b283b308522542071c00b08a619140a286fd261a153c071810b0c9610941448b6281c7114c16b80e281d300640518007025e24c40a280e905a22d9a097c42505ae25a4074c00b08a61bf42a780e38326192a051c0e90016024405180e281d310940488c5c81bf10940e7401981be0064097815b000e03a40b08425170d058697f837282b71154003841f02b610743588f85172d056e00584690c7a115400383a30baa10740ca848504c61ac43b980a91f0a0b140108fa1084a10a41a78b6e825f04bc04880e302b6077c005412f8122038c097815b884a317a097c00b08d218f404883a3032a1214131877301520b140108fa1069e1bc2071c0910341006606f801901c503a6005849101d1006619680190015038e06f841f12e225f4242800b032a0e8c31e846904c61dcc05482c500423e842128429069e254206fc0df01c6001c097815b0016077c98684850ef61bb43f6829f1561056e20f800b0116001c9568160825f107c005808b028a04bc00581df0fe504be9568c0281c7001c005841f01c612bc14f81cb172d038e0a2841f001630040e58c0c81bf001c20f800b01160244071829f171e037c5cd40e38016022c0a280911822301406fc63d040e0772051c3b30de102460488135001502460f08007012210945c24091835e002c097800b035e056c340809104ca038c31f818b022a0c74686877d254633a40518591037a037a0d7c29f03c607ac13280e3035d07ae20f80e3031630042e18c0c83c70a7c04880e3061d062e0f18091853e002c09a81ef0c16121c005826503d6062c235808b02261bf40488fa10b264064995418b83de002c235863f031507be071934483d7002c234811305e2022c2c9800b04ca02467d08fb90121078e83380e381c60786262800a81c70784071800a83c3001c0f08171083e08da0f0c145083e07840b8868521f20a6c49c41e1828205c434281e106e61abc7ad92c5083e43e44ff84491781078620f814503c205c44b941e186e61abc7ad868502e2050487c8a0d08922f3208cc1110231077e234863d255a0e8c0ca81ee83b702cc10f4197841205320bfc5a1078a02cc9cc40a382fe065c05141d5853e251a0e7c29f17f906f62b9878903c50496092866a81bf004c06f81d4837314bc2e541af97f24b145b341ad805e49fa0b2c2fb02c90656056824a831b11dc222415583022c1a003c265000d01fe03f8154830f0cf404d41778aae30320bac53720e905961848305164104d68a8835a825f1a0411e859f192a180c0ba411984aa0a9c94a41039eba1fb2072c3a3224d02ae2cf86810b8d021e13e8324800b021c055863f04ca001c18d91850016001412982e7039208bc046808104f207dc2728165004102ae005808705ce099400381c91e3a021c0058265000e08bc0e4808d1ee21244008818d0d3a0014235851d01561a7a002c265000e021c24880110009021e043800a8157020401c808b04da02ac181408f8b420462043c08f04ca001c20f842508520394081829d025e0ba40898bc118360c4c12b8087011614dc82e833e825f03e41d98bac81cb039409a808e800b00140a64103830e03960478265025a001a047c08f0015029e1d2852a811f) (ReplayFast.packedGroup 6 0xf601e80110b42020205cc5db04c20412040c14b08ed00f611c810d01020cac01e401988c60e8c00c4081862643fa01ec14b001204340a28011007a003404080f70172053c0c880ee829f0c4c11c8a2d021b084c09940f7847200f400682c501e20c4c30080f7047233b40a5810d035a16c411b410d8472035a07bc03d001a0b14040814b001208e40a280110192085407b81bb021a0f241a9814f046d04360dd854f05860d8c12940f782f6357c0e186ff07910206189823903920b0402186011eee07c4272876b03fd00f611c8145002200f415d825d004206140408ced01ee010c11640f78296002405c80ef81ee002407740f78e320cc4962830e81df0b0c12981e9049502e619f835f04fa07a41ad403d847202e40a5800902821624189814500220a3c14881910426161c163863f007a089c1f5403d874a482c19e401180220b7c0a2814b001203dc10b867f021a00f410980ef044f1774244403d842e19fc0ce814101ee165439a823904ae0b7c18982270e2a4a3c01e80f1094d085e11c833b042e0a2c22840ef8322067412b82730d8a03ba10bc0f70296050411c833b04ae0b7c189920901b212cc3098623203a36f4748827300b6085c2a58627027e13ac1cd44b38472095c0a080f724d6184c80e40f785be08e419d82570e220b7c12b8275215608e4189867f033a1d3c07b44898586452c129439b87361222228c4510d32052c0a083790296051434281d5099207ba228c735029600240a081e308a21a140e544518bf20c246bb87650c261af467c83ce884b13bc1fb425181be09421bac72726990db60a1816a86d70d1c14d842484130d0c104830703bd0d0e17e82f903790c662598192850b15ac3c780d084570a7c19f416b828208ac0588d0102d6091e14f829d085d08fe14d843282d7050411f816b09b607f4123423f8efa05ae0588141045634040b581fd853a17920b5c0b102d6037c68091cd03fa14e48c68fcb009e1f420fec0b11a02050422a416b82d602c4680814104560a7422a84350bca14e412683190b4245ac04a836c82d704ec0a0822b016234041b5837502d608fc0fe8009263205041a186ed0dde1ac4903843309220a14146828082d7050411580b11a02071c0b54375801208421b5c29d083908fe0a0822b027602c468081fd001211a411f836b09220a021b5c7a3068508fe0a0822b016234041a186ef0d621bb436d881d0b12082c112823f06610d9614e843286871fb41a142b78c7618e40e5412382460dac13642a3868e0ae41fe92c506ed096e23a8450845702c41b7822b06e6109c1fe42478efa0dba121c45908ba105a11fcd61061d08be6b083fc84230a7420f41ed8e96058206fc247097a050c11f8995047e091c25e81471206090c11f824714c2091c111822f047e037c51e830503f60b3c19286ef0d621e720f2c2e704b617ac139415182a20e2c1bf8e3881bf12f423180cd01a6091c11f822f1d7237bc7d780df1a4a07940f6856706ea0d946e383a30902084415b86830afd0846286810b08c60eec15185d30bb20b1c108862c897b091c11f8236869345941a4429584f60a5225cc9cd126a2c24182848b17450ce617d8fe483f707ec0b4814b17e105a60b48c4b03f612040a389611876488c35886b70dde1d740978c49053e452c91e829d0d4205842ee8223177a153c0a1833914ee27f43f684bb166905a60fd855f02d11116004844484d7010c3e1401d84ae0c5408a82e7003a46848cf85eb027e09ac26744b3853e0dca257caef0966269c2578331028e0c6a257c31b023612bc0b0874b15f6122c17d8309060a2b3457e84d7154112ce0a1831a895f0cc457392990d5e3d6c9408afd0abe0a6c55f44ab861223f2198c33111ca050c3824331922a243c25784ab12161c1434b80bb089a119448b84b31232474419844b39b360a743a9890923aa184c94e44af88362442255c14b0e09129e18682df04ae03dc13943e38746120475c837507c51296231906085c72bf41718c4a840b08144fe44a3922a438c4b042bf81221cec1344271857e000c138449d8a7609340e1417d82de05f2248c4410e0a087421b82b88913009c0e1822086870c740b5c29d066505860b089c902860d0a0b0c16102d61222245c47b120912262448b6702c224c45c292230d5e3d6c24592811731122e2448b6702c224c45c292230d5e3d6c9ce8b8b0d9a2052244c14b0685001600284ec805300140144009800a002223bc005251511ce00292d888db00149704469800a4ae222ac00523ad0fee00283fa88a700145e4444f800a2a7a224c0051371111e0028b48888b00146354443800a3112220c00512f110f60028c4e886b00145884433800a24ea217c00516b510a60028bb0884b00145d2441f800a2f4a20ec00517a910660028c1c882f001461c440b800a28021ffc00517850ff60028bf687ef001462c43f5800a2bb21f9c00518490fbe0028a0887cf00144b743dd800a31021edc00517fd0f460028c60879f001463143cb800a31921dac00513e10ece00288f0875f00144fd43a7800a27521d2c005138d0e8600289e286f300145084377800a30221b9c00517c50dbe0028c0686bf0014556435b800a2df21a8c00517110d1e0028b64868700145c8433f800a2e4a19ec00517290cce0028abc865b00144d24327800a)) (q (ReplayFast.packedGroup 6 0x118413c4189a2a2002a0bdcdcb07f9038614f8154800b001417540dd884e003a02ec433053609f2020c04109d601741ae406f8286002a02ec00300821b74037817b09d6104c06b805d036e0b141e1818901ba0f5483940dd81ba0384708417b800613ac02081b70dba01bc38f817b0326104c02e83d70152008406e8e108327118c1df83d9032905ee38f800300821b7403781b7032603841ec817b00320efc0cac5c50015064e020805d0689062e2028407077506262e28def0015060682b8e1682f703841eb4173818e0f642e4416980c6017c0104015801a005403441678a2a1424063416383360e7c00741518e960022084c733001103f62c4926281cb281447681e91341030624080e4815f1a4c8db4013828605ac0098d2c80cb07e413b404b873a054400740138286002c0bf80650026042409d8143001608f405791a70b42012c0608097085901960a1800b0a6e08f407e80650312337207ec143001603d416540c78732009e013800e803b0ba41ab400f801e00741b980fd17d2058c5f08683018e16745f24163801e007420d8bde81fb0074007816313ba0dcc07e816717ce1d2c97f86a882cf0074007816313ba0c2423e80fd120a05a20b1c00f003a050c1b9401d82960044005817b0d76059c0b9814102c60ed48f0801c82cf004400580fd02d2064c0c5929b0d6e1d740b381e9032a06040b1802901fa05a40c5846103260b5411085390b01060614d819282cf060419b8166831700240f0417b801603f40b486b10316064c94d8f8503c2117c0bd418b8022002c07e816902e635cc02c417b8b7a065207ec147001e05141b9401da452065a007c0fd003a003c0e48c3308021a5c14e8a711ee614e4319415d8d0e120c0ae41678536058a07ec167001d007600e818301fa003c00e81470d2e3da40bd920b14de162412685e082f705a4230847d001e007417e829d02c6047c1b18fe50d5e153c111875f037503f6007801d0286051c0b489f5001e1a5c1b1854f04de262a00ec01d18620754007401d801e00744f9829d02c629b414f8161097603f4594401d8286003e007819702f60a7c0c9820f0015003e0f5816b03d606841908001053a0c640b1825704420074007818103160c5400481e1086e065424680b10492079c3ac41eb8012078417e83b5053a058c0f583f304420a7c67c81931eb612ec376818b0fda002c0c081b50a9a05a20f5c00903c20b441da829d02c60c8418c8257242608848d7818b05120f34005824d0a72106422c922523aa4ba40b485dd0a9e0ba413987cf0b89075614f818303d90726614841b184503f616883cd0392051c07e41c985a23d920ddc55f0d2e1a2c2e3912114e106e62188438835b050c004418389aa00220bec2d3053e0bc20bdc29d02c505a6153816901fa2564153874b053e24a20b8d00f276903f615380fd02d3052c4a140fd82d2256c07e895308f20bf415389570d2e254422c88fb049a146413785890a9e13a433240fd92ae0a9c14e81630c26050c475816912b61a5c05d844d1b361d4c07e4169854e059e14e855f02c72ecc214816902ce2e740b881630d2e3dcc6ae8bb682d310a40a3893702ce2e740b889cf05f605a42458bb482e3050c21441698852059c5ce874b053e2d520b3c14b0851058e4e78429053e2d543a58bb505a2294c17e8163226a16249408f5b0dda0c9411185191765058e3b286bd2501053e19b80588253059c0f2410da5323dfc2f14105837204c2081c6930a3d021616882db06390166004808500b200240a081e280b3002c02c80f70012107c081829b067d040e00482c305be002420f824f01960cbc0a281cb056a11048f086bb0d62002429c81030e323f2c0678f708207002421240f780120216108812a80b3002420f8011053a04aa008c6990017004400585e502820de4180814503de016435d91e119f207540b883d080b335cc222401186de07f4005c00b02c203dc02c8379010a075423e8011041a0c140a281ef120a1112042c445001605140f784610022083402c837902c205c439483d080b3002c0824023853e0582005c00b03de016409d83788017002c02c8378801711140a7836f04ae04548f283d1001608340b1831b03d205a401182fd098a0752011c14f06de111408a825723ca0f44005820d02c60c6c0f48169010a131412b91e507a2075423c828d0cc9002e0a7836f010a008c2fc860d00160752011c237062a3ef40c18fcd01f603d40a7836f05f21114081831b03d2008c11281c702d21b6c146820a8207037c021827e810b47e42224059829e04a40a681eb00b2106c1e84059888a07ac22c814f06de0b4402c81d50c2603e410682890206192c18d854f0112037c042807f01d21c5479c410381f208340a7836f0206016494081d480b30ba40898257062e416c30f87c102660a44287810d0a9601640d187d702fa09ca0a7c14f0d0a053c16f80ef052e0ec20a7c1d5088a05140a081ef09920de2082c161028203de14f836e81df052c008403d86be1bdc1ad40118022050407b809101de00f42fc860d0c2604141a89017067904160a2825304d20c0c23084aa81ef050418680f7020a0ab41a0410586460de207bc43b007a45143098381079610840cb40ef801200f4161814103c6451430681ca81031194004403d882a052c01e8233046d) (ReplayFast.packedGroup 6 0x184c07d865501cd03ee174825702e209cc94284d1016a06ac91a80c6816b184c0d2813302021c54041911e81630a641b386130a6e1f6a037c06f07ea04e4181406f85a200a40eb806f04360a2421b83dd0dfa153c873843c80df095c18980b304620f142d0916b033a428c265801c80bb01bc0a6404780ba01bc02180110e32078c0e58047090a02c422387ed0dd61bb43bd8442808f011c058c4bb0585011e22387ed0dda3d6c023406f8086017415b8011059e043c18a801300de1c640e58447042a08943f681c708861bb440e8589037101be0098343062a092407a80fb016201bc0b5848d04ae118408280fd016a073a07ec461005232f43358077000a035c0f0816903ce4dda05ac06f062a092407d80f508c20414009816b04ca153c05a800501fa07a4112821e81fb01bc18a824901f602c4014816b091a0fd423c8539012a171410c8589075619941ef87631f861ac489581e0816b1184167810f064a3d8c07e86ed0dde13340a986b1244a02d419383f50aa20a8453140b5859e0c9437786b1244a043c376815308c23d8c26681e90aa6071c1ee86e314c6173c05a4105802602c4014816b091a20743ac82c51f86035c0f0838f000a1e841e44043829a0c54082802900fe092405880fb01ea086402187cb01ad041618a802900fe092405880fb01ea010c06b816902f903f610f92b7089d017600592a30299011e22392c9079d004600882b906ca00440a68047066201fc01483150162092407d80f50086035c0b48252808f004415c804705560bf400481d700ba004c10e84910fda0a04376875f02d6207407e83e6808f00440a680470866123c249800a80bb00440a6404780220a7415c40118022087400983b3024210cc02e827d061a00242208047066200a439b8685055648146aa920b0ea60f9c2c486f7016642fc140405d824208fa008c01104fa0024220804704220cc431c8121086601740a083b280bb09540e382ff0222046496f83e70d76066c8f082aa802300a402e80110e6d017618882ab02820ecc02383310012110401481210866355490283e70ea6484c37b800b05021a640f58104808f0174023800a80bb0174090c00b04a604d409083e6826b14e434c82a48243106c13c407d8902034c066807c8237033406983e31bbd03a6123836a80e312dc038909281cb480c82740c1828e00a2057c14b005101f683d85b31bbd011e34c812d066e01f40a583b9012204b434c83370772091439b81450566467c0238561015e14dc04e40af825a091434c8737028a0b8415a83370772011c2b0814b029e0acc8cf82f50b1601f405780c90f9601a402880c1013b18d4319809d0b9103062d783e0815f3c740f983b9015e03040f890cd0c5e08040c6890504a5030640381e50f2a058a023c14b029e162c19b824501d201dc172825304d2011c66040af84ea38442f581070402485c0ab408d9406005e20580af140e005c4d0814711da046c0604017815e281c205814b13be023400b89f88183052c4ef40af8816052c4ef898f015e2684205815d053a2742057c40b0e0226d40a388ed030628142c7813513f102362058183028e28140f488ec802f102c2408463018226d404689a1044a03940578693002e4ab415780c50361039620580e5028e23b208dc109042603941118a0502361d7438186a10bba153c664898e82371adc660807704fe263a072ca050236268407289f905fa102c28092528237280c205811b011b118c04685732141046e4fc898f140a118417e829f024219ac4e280770d4d039608d80e484270a7c4e241d1942e25f417d92b683131bb499641259e7a07bc798402983a2085c014800903a2110c092832101be062409d82148313049400481d1088e06240f187ed0dda3d6c9ce83cf0336072c071c0e30fd90746005823d049a00a40c4812505de10dc125418981be002c12682ea824b0494005406583a20192092c24f049a0b4a014c0df0012049438c80290446084c09582cd031204ec0f180cd05f64cb43768f5b19f20f3c37d8348842f002411a82c28313002409580df0e32085c22092230d620b0c37782350fda111a092c2170016093c09281890d6e08846b082b88443062435f800b049e0494126823d05de04ec1d080cd25920e8c37e83db0b663eda0c4c0df0016093c042821708b21d74325854f0dfa085c22c80df0016093c042875d0c96153c0928767049a0c7411e82ef01a644240c4816b0e99062615c845907424df4182848b0d5e0f6c7ad81890ef2077a092c1250446037c10b800b049e093411e82ef05f2021419286ef0d62488c005824d04a5049611182170016093411e82ef05f21164092421784c609340054215801204ac22387190dd61102109c24f0015084616e82db0661073e0d781e9039d07761e581dd259206f2107c537258d08362d99018841740441f6409d8ba20272007c389001d07fe210800e83fb0e0c00741f986fe003a0f7c37b001d07b61c5800e82330c0408c415d84820572003c313000d07ae242828483c3093421641d581be09aa0e4c06709390526120814883770ac413841b9860e08ea0cdc189090e1a0c0cd8467093506de27f809e833706243c5855f0d06182c2048de3033640b43c390bd03723acc756902903430e14007419b83121a0c305862e832f0a7c1d2419388b2))) (q (q (ReplayFast.packedGroup 6 0x2c061831f004e008c37e808b0ad60dac098834900e610b2013c29d008e02140138013074e1074199847d01a610d4112808681a7030c005409b8016026c0048023018614e413785c90dae33140d382f301d10336011825a8137004c074814d036a002a023c0090136002409580f7008e000c1e7841b07ed01d6009814c804f01d4009c00b004e004c06680d301aa0d84025805f01921f4206ac0d30282002c01381c902d61d3414e81ff08a5034e0a0802708a903360a0802708aa14e400540c18a46127c1f040a581820bec17c82f7014a348489483a6818311cc0138468817b03a414f8027074902de1fe80bd016e378a05ec3fd028e251c0a1808d17fa10343998bfa81771194349849a816f1a0c1fe40af83f2068471740a7993207b464e409d8a360272052c449004e10d2051c1cd027e04ca03ac46d08e60e82029c0530342003c78940539e1a07b47874043853e0cf2013c00b0282009c09d80a70c8a0a8c009813b004e029c0088645053e481c0aa86b10d6e1bbc3ae80430fda028a013c0a70c8a0504013813b00ba0b4a013c3150492008c12b91050276029c3228315022a03fc07a8539012a029409b80230a72025407591c30042009c06782c506ba058a013d1c306d2008c29c809504ae07840f39089004e014c7ee83c90efe05640d58fbc80a711bc02983ad027e16143188fbd01e60652029c1bb0e92014c03a40a7835a0fdc053843f08360f3a053c1ad0282026e1158376810303740ff843c80db144c03680230d0235748c9807d0a0a0acc15485390c4a4922036c0bd00da0514074406da45201b203ec02302d901b68ec814c80cb0554112835e808b01f41ec804d019e008c0fa807d008a06847888e571dca39d403681d90102008c78881b31dfe027c76484ff00c9011601181f51e623c5472d8187013639ec03680810366435478086c1008a080c84d408181ba289a03ec125034207e479240798782063a032c34b02f1016e71881ef1c6d00a601180672511008e014814700ca08d403e805b00462a12032c07901f6016c011866d00fa037c111806518a101f6011805b049a23fc0c1802900f2016c011824d01be02041118a79244a029c3588a870abe1bbc91e8a8880f3008c02d80af1292300401180df00b602bc5648223047a060c58c812b038e01f403c8bec814f0a7452a406581020c9437786b1244a25c202dc02900b6040c03280d5014e083c02d40a781aa00a402d80bb019a029c2db8faa814f016c05d80d3014e09340b1804b06aa139c05b81630ea23a2c06e8e47076e29ca05dc05b0d2e00a2053c02900b602ec014805b019a126405385b31f55029e014849901aa016c0a380fb1c4238643c380ed000a14dc15240658052037c23183a3019a034c07c83c680b7066c057805b181e037c56680fb13ca01940958029018225340f4840d03f5016e014814700b50196014847f025d016e02d80df010203ec0cd8029044601940fd8733014e023450c8471142d029e99686ef0d62488c62e840d18b5019614f816102a203f40f48339134d016e06f808101f600a4111833111e64cb437686ef0eaa016c0fd86f70e6603f202dc19b09ea25fa011c02301f6037c11180c1021e106c0464023804602bc02d80c1030604ac032841b128d016e060805b004608f401480af01be029c34380cd0f21029e568816517fa253c1f88cf880cb016c184848a80b7008c07d80af049a2622011c0d5083607fc053802302a203ec05780df07d205442c184011c4205442c1810704f6040402d901d00ca46540b140658a7a456c0328250820309ec1cb876d0095029e014802302a2037c06680d501a607fc05380f99bbe08346f740a787923e640b186b5014d008e08280af0446046401181010242030407c81110052037c08d858281f300a40698ddf01f1044623d840101f602bc014865d0abe044414d84b881f303040908223020a00a406f80af0232008c080840101f603e408f855f020e03b4746411f8802059467c86bb0d62047a090c029028e0482080d39d05a20402090c235015e041408c8023024223e4057847b00522414184830108362ff42af8ba082434e7435d829f0d6223dc6b08a48823f12bc4a68d8f03f504663998028822302bc06f8029124e2a9c5b582d90abe2d4c5b182831fb5043e9ce80810201008e011812a820b041407d80c111e504160888151021e0a7407d8105046a2652082c0fb0052088c08286b10dde0462082c0fb0209046650b923d13ae157c9d341118046043e07d80af13c90416911808c82033d6c0c4407d80fa00a207ec1d115f5021e8c7808681f7050c01440f9815e037c566817703f5020616782cd066100ce71a81a11c7d001601984990d9a052c0a180050102037404686130c5e1774073812b17fa251c6cd927a81cf113405a896b18be0b3c6cd86af023d02d622682d123aa1d4c3ad8d9b0d46047c4b640b197f225a462d86e118b900ce00280b100161a6401940b18052001419d8033887e0532002c46700070014014814501f2184c909800903360ba412b827322164a142688003016a081c38f8033016206ac0b387e101ce0dc4291826d010605bc0af81d3223d00ce34e862e800b002c01481450be603e490982e904ae19548ae81a9015209b426f90ab004247dc8dd80331c26001416940e78162) (ReplayFast.packedGroup 6 0x2ff200bc027002e14bc01c80130c5e181401980c90fbd005e31486251aba00e4009800b0bba01c429c800901ba005c00380e714b902162be8fc50a8901d6064807480b702bc02d4083810a07b40414085810a07e40d08f22810b3cbc0f78f3a810707f40078f208103138404e4041838601040e240038176000a03fc4a5000501ee105800280eb03940014073a09e000a038c1030005006600c800280df04bc001403f807e000a036c40d000501961ca800280c7199c001406187da000a02fc37d0005017675c800280b3157c0014055892e000a024cdef0005011e21580028087378c001403d9bbe000a01cc47f000500ae24080028053120c00140278d2e000a00ec6830005004e24d80028023118c001400b8296000a004c1430005001e0a38003801600a415a82bb0046000c0038011007a03140048013029a0bb4289802700860124056807f007200ac02385231dc24c2c063801d215a049a023c0290006004401e80090026144c0138099026617e415f40298046000c0038011007a03140048013029a0bb4289804703ee153c169809105de09a401482628093144c29b852f0b76100c06080a303ed010e0048013029a0044986803d05da00e40118475008648840b985370065010e0038003007a02b400880cd0962068c0048513004e181c099403d8072004400480130046099a01cc009000605f400480590022008c3e58039007a0184021801104ae467c03f80210092069c32a860704c1012629b801104ae467c1738013004606542b0813f05264d8c80e91990049010e01e8061000e000c5678ee10192486201ec0390022008c3e58257233e00440018013052a01a402782930c22181c15e4039a426004412b919f08220af2008c009000e01b4001801305a6024417782eb01c609a2004d229000609a4009809108fa0c240018013012200241618145120a0042003c03d0046001c055813d004e010c29785a10166028401c807b0351010e011800720e900f6003802302ea05fa01cc0230b8e18a40ca40078006023c0779129008e001c021854f000600f4024803925d10126077804708b2064c1c6830e807b03bc8948047000e010c1e2819d033e0c4c2a78003002600e497486470dee11642ee841702b2034412f80b90f7d00e600987531b360242003c0ef05a6000e003823100060c8403680470086001c052803d0a9e14e4011800900aa066402f8d29012601246cd87530d4200e400840498642010c02e804880bf001c02a819900060c840368047008600f42a780130ae64634070819705124ba414f845d06b50156001832100da011c021803d0a9e017c2b9815702520384031828900a9018e009819680bf000c190806d008e010c052803d0a9e0a7c024806500ba4a0435d875525d21a8422e8459002200e420b405d80260cb4112844880930c840238013247a19ac2ff86ed08ba00447ad9281017a00e41d7400780060c8400340038006012402cc06d004d0126024800300b200f429c8023028a032c096869900224b3c2e4851b0b1219543168457240e1ac43b186bb0026077494083a724ce0fba024c003009201b40a2801100b200f42a792070d5e3d6c02e829b021a0ffa02ec013067a10bc8f083a48093000c003c539004e1a0403e4003807a153c0048003002201740248007007a14e401183370d32024c2e481c10c69012602e80030a720024254804900121a64151405d80ba000c00982df029901760018011004600f42a78009066a001e1b1812a8007051400380030e99001e0a2874d028a0d1c01e854f000e004c1d0819b03be11f4104800902560b5c1fe84591b961d0c3a985891eb60ca406e403d8a72004c011826f032a1a643408589008e00f41d081df226a1d8c3aa805d02f60d1a02ec53904de1a643408047004e017c01e8023032a16240ef8013074244d43b186b1000608bc00840078c26008c0038191050e09743ea8184807b004c01e805f04de1a64340802700ba000c0cb405d8d321a040138013001201740cb403d84de1a0434c8043008e14e401181950b1244d43b186b1007a481c008403d8a72008c0ca826f0d321a042c4802700be010c89a87630eaa011c03191d50bba18640d380030dfa0a7c01e80890291018e22e846108b2004437e841680bf09bc34086990a72008c0ca858900be010c01380470026168403183ef08f2029413786810d32010c29c8023032a162433287670d4a004c224802700121fb405e832d036a0172031c013226a1d9435e814d273a0a7c037835080bf004c1d0920b03bd015612192e8808709a40138055037a004c004805f03ba3d6c37680430fda017409c81ae80bf009c00480430006017202ac231001500a6144867c804f115401380090d3a01d401481b501d100a603a81130012009c34e85390026008c01480e905d2018c18f80550b8a166417981a700e201cc0f09213010101560118095001216c469492cf021601542c281c903860ea42a3805f084602a4250406385d214e40098023001202cc2d09075017e02848518cc50246470c09381a9095a4ca4041402980ea0024013869d0a721bf4235808b1f4200e46af802900c6076c0bf40639abe008c0428063220d02160df8361009500e60458023069200e4216830b0fd1009e009809b004e0534986800a804f004c0a680130136)) (q (ReplayFast.packedGroup 5 0x56c000400582c6010402540038046009c7ec853701020192000c001000600d401680cf00c500060018023000a035c000803b21964224775805d009212a4053801907f20ef4015837100f100160628023000a015c07883d9000600ac1e9803f001e004401e8063001a0004225931703163842007c0070012002c0018023096a0dd4084819b003d00160628003009613741aa80030096137402f803d0b5e140c2a18005004a00a400e8055008e4362002c02319ba1f22001c013000600240038015001e006c02b873d070e387c2028e1719360f5c076800521dd003e0098003001e032400b8e62802b000c007805b019239e40f78e708007004c00780030342005402d8e0f070e0024084819b0016001c00fc0dd0162023200ac1f90342004c00780c91cde007c7304013801e058c00981a103da0324739401380e2058a007c0990046003c06b801b0342385482b8e1c801f0054007801300463a6a009c015001e00840178015001e004c75884ff1d02033c725402f8c4e3aca010c00f002a00da007c015002602640118031002e020c0298051005e0d2c06c802100d600cc00781b71e8d00ce018808300a20364010806b00263cbc27b809e805f00547628099002a005c0078ed0802f007c00b8ec503de3b3200bc03100e9005604c81a103f200540188017003e01d4761401f8062000c01180510a0e3fcc02680690072001c29a8109033603ac07692431fc208a408b8259242600642078025035202142fc86250a92007c022836d04e6113410282e309460b243594017802a00c40f681a100f9005600981f90342008c7448e991d46033c1a58e491d5613fc74040138132004c00a80170342001c74a80311fc23af200bc015000e3a5c0188fe11d7d005671581a11c51004e001802300660684009816300b6035c6488c931b3e00ac003801720ae3852009c03303da06840018023009e06ac06e80871d4e14240d980130a7e005401781d51d323a3c72481d9144d021e018801300fb3b1c03ac0071fc100ce00d80dd006601c60038037006201c40078fe11da101c60188fe11d8900de752800f1d5d00ce0d5804f0006008c28481b3002614fc1ac8015005e07540c38ae68037008c06b81811c3d005e708803701d6036c07692430036006420780970fb218947834013809e0f92001c003019e004c01940038006001c02d8507002e1d849c890511c2100ce001807500b5004e01180030026035c00b8ff28027000c064805b002e0e1a001c0270056000c00380090046004c03e85cb0b9211342a7858901ba023401980712416317a038c0dd016a177431a4033800e002c0958947092a) (ReplayFast.packedGroup 4 0x2000c0048007000a240a004c00d0016003c0048c0e801f00ac006801900164a0435d806f1ae604aa004c0090336016400e810700250036006829d000a2a4c02c8a58801b003c0068018801f003c0fd845f00320bec008939d11fa05840a8800522fa2a42008c0051509003e007800b021204ac00880150a9e1a843ad86a31ac202da008c00f0016001c00288f8801f0004001800f000e25a40078007001223cc17d80150a9e0044000806112fe005c0ad8970802f4e7414f86bb02c21d540a8867d12f9003e0848005002a153c0078a7d09a62a4200ac015000e005c0078968802f005c00880012142031437d4017802a003c003841b12e1005600890a1001e01fc00b801b002a116c03b811d0d5e3d6c0628001001600244f28c0f098e1bec6004015802a000200dc017001602da00bc0170033003c00480051329005e00b829f001e05840028151152201b45494017800201fc00ac34d069e01ea009ced3002a3b2c0218013002e012c7678ed501920fec7324017802e0054765838f1c45005e00b8043002a004c765401783da3b5200ace230002033c72680150722346476a40159c46032403940138726388a002c00100ce14f40118004801f000c000400d85f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28811 : (runProg 6 (evenMask 217) (s28811,get4 s28811 0) p28811).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1491 := (m.upC 28 1 [30, 12] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h56 h64 h72 h76 h80 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u11 := (R u44 (R u28 (R u12 Z575 12) 28) 44)
  have u10 := (R u44 (R u28 (R u12 Z581 12) 28) 44)
  have u16 := (R u44 (R u28 (R u12 Z584 12) 28) 44)
  have u4 := (R u44 (R u28 (R u12 Z585 12) 28) 44)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s28811 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4310 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1153,(R Z5293 u106 106),Z1153,Z1153⟩,⟨Z2189,(R Z5739 u56 56),Z2189,Z2189⟩,⟨(R Z3023 u60 60),Z6682,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z277 72),Z4556,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 Z1364 28),(R (R Z5402 u20 20) u106 106),(R u28 Z1364 28),(R u28 Z1364 28)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5966 u4 4) u11 11),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u124 Z3295 124),Z7165,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z558,(R Z5083 u20 20),Z558,Z558⟩,⟨(R u29 Z1565 29),Z5509,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2591 49),Z6150,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3641,(R Z7607 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z934,Z5192,Z934,Z934⟩,⟨Z1824,(R Z5632 u106 106),Z1824,Z1824⟩,⟨Z2783,Z6428,Z2783,Z2783⟩,Z4146⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4362,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1200,(R Z5315 u20 20),Z1200,Z1200⟩,⟨(R u44 (R u12 Z2251 12) 44),(R Z5772 u106 106),(R u44 (R u12 Z2251 12) 44),(R u44 (R u12 Z2251 12) 44)⟩,⟨Z3051,(R (R Z6774 u4 4) u11 11),Z3051,Z3051⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R Z4606 u56 56),(R (R Z324 u8 8) u39 39),(R (R Z324 u8 8) u39 39)⟩,⟨(R u29 Z1468 29),(R Z5427 u56 56),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2492 49),(R Z6010 u4 4),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3328,(R (R Z7237 u10 10) u64 64),Z3328,Z3328⟩⟩,⟨⟨(R Z696 u10 10),Z5110,(R Z696 u10 10),(R Z696 u10 10)⟩,⟨Z1606,Z5541,Z1606,Z1606⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6202 u10 10) u104 104),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3763,(R Z7733 u104 104),Z3763,Z3763⟩⟩,⟨⟨Z983,(R Z5215 u106 106),Z983,Z983⟩,⟨Z1871,(R Z5656 u106 106),Z1871,Z1871⟩,⟨(R u103 Z2823 103),Z6476,(R u103 Z2823 103),(R u103 Z2823 103)⟩,Z4184⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4426,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1240,(R Z5340 u20 20),Z1240,Z1240⟩,⟨(R u109 Z2322 109),Z5802,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6876 u4 4),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u103 Z346 103),(R Z4678 u56 56),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1496 93),Z5452,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2521 113),Z6050,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3488,(R Z7341 u11 11),Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5137,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1712,Z5572,Z1712,Z1712⟩,⟨(R u49 Z2682 49),(R (R Z6264 u11 11) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3830,(R Z7774 u104 104),Z3830,Z3830⟩⟩,⟨⟨(R Z1039 u92 92),Z5237,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1968,(R Z5687 u106 106),Z1968,Z1968⟩,⟨(R Z2887 u104 104),Z6560,(R Z2887 u104 104),(R Z2887 u104 104)⟩,(R Z4227 u106 106)⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4506,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u93 Z1299 93),(R (R Z5369 u20 20) u56 56),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u45 Z2339 45),(R Z5853 u56 56),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3233 u64 64),(R Z7043 u10 10),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z447 65),Z4732,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1528 93),(R Z5477 u56 56),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2553 113),Z6092,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3547,Z7522,Z3547,Z3547⟩⟩,⟨⟨(R Z905 u20 20),(R Z5161 u56 56),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1786 u39 39),Z5598,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨Z2764,Z6378,Z2764,Z2764⟩,Z3881⟩,⟨⟨Z1117,Z5262,Z1117,Z1117⟩,⟨(R (R u103 Z2026 103) u104 104),Z5711,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2953,(R Z6612 u104 104),Z2953,Z2953⟩,(R Z4270 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4316,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1167,Z5298,Z1167,Z1167⟩,⟨Z2235,Z5745,Z2235,Z2235⟩,⟨(R u124 Z3030 124),(R Z6700 u64 64),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u72 Z287 72),Z4571,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1403,(R Z5407 u20 20),Z1403,Z1403⟩,⟨(R u109 Z2421 109),(R Z5978 u4 4),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3299,(R (R Z7178 u10 10) u11 11),Z3299,Z3299⟩⟩,⟨⟨(R Z562 u76 76),Z5090,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u29 Z1569 29),Z5521,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2605 113),Z6160,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3651,(R Z7629 u64 64),Z3651,Z3651⟩⟩,⟨⟨(R Z958 u20 20),(R Z5197 u20 20),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u44 Z1832 44),Z5638,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2787,Z6436,Z2787,Z2787⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4374,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5321 u20 20),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R u44 (R u12 Z2260 12) 44),Z5778,(R u44 (R u12 Z2260 12) 44),(R u44 (R u12 Z2260 12) 44)⟩,⟨(R u124 Z3089 124),(R Z6808 u4 4),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z4651 u106 106),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u93 Z1484 93),Z5433,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2508 113),(R Z6018 u4 4),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3375,(R Z7252 u10 10),Z3375,Z3375⟩⟩,⟨⟨Z724,Z5117,Z724,Z724⟩,⟨(R u80 Z1642 80),(R Z5547 u56 56),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2661,(R Z6214 u10 10),Z2661,Z2661⟩,⟨Z3771,Z7738,Z3771,Z3771⟩⟩,⟨⟨Z1016,Z5220,Z1016,Z1016⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5661,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2832 103),(R Z6490 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4189 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4451,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u72 Z1244 72),(R (R Z5345 u20 20) u106 106),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 Z2326 109),(R Z5812 u56 56),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3181 u64 64),(R Z6907 u10 10),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z4691,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1500,Z5458,Z1500,Z1500⟩,⟨(R u49 Z2525 49),Z6062,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3495,(R Z7357 u11 11),Z3495,Z3495⟩⟩,⟨⟨(R u80 Z819 80),Z5142,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1736,Z5579,Z1736,Z1736⟩,⟨(R u113 Z2719 113),(R Z6284 u11 11),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3854,(R (R Z7807 u64 64) u104 104),Z3854,Z3854⟩⟩,⟨⟨(R u93 Z1070 93),(R Z5243 u56 56),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1973 u104 104),Z5693,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z2891 u104 104),(R Z6572 u104 104),(R Z2891 u104 104),(R Z2891 u104 104)⟩,Z4234⟩⟩,⟨⟨⟨(R Z191 u76 76),Z4516,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1341,(R Z5376 u20 20),Z1341,Z1341⟩,⟨(R u109 Z2363 109),Z5862,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3242,(R Z7099 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R Z506 u76 76),Z5060,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1532 93),(R Z5492 u106 106),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2557 113),Z6114,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3596,(R Z7540 u104 104),Z3596,Z3596⟩⟩,⟨⟨Z921,(R (R Z5174 u56 56) u106 106),Z921,Z921⟩,⟨(R u103 Z1797 103),Z5606,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2771,Z6392,Z2771,Z2771⟩,Z4122⟩,⟨⟨Z1133,Z5267,Z1133,Z1133⟩,⟨Z2041,Z5716,Z2041,Z2041⟩,⟨(R u124 Z2973 124),(R Z6624 u104 104),(R u124 Z2973 124),(R u124 Z2973 124)⟩,(R Z4278 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4330,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1183,(R Z5303 u56 56),Z1183,Z1183⟩,⟨(R Z2239 u108 108),Z5752,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3034 124),(R (R (R Z6748 u4 4) u10 10) u11 11),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z291,Z4584,Z291,Z291⟩,⟨(R Z1409 u92 92),(R (R Z5413 u20 20) u56 56),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2435,(R Z5990 u4 4),Z2435,Z2435⟩,⟨(R u124 Z3303 124),(R (R Z7207 u10 10) u104 104),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5096,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1583 93),Z5527,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2615 113),(R (R Z6170 u10 10) u11 11),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3707,Z7647,Z3707,Z3707⟩⟩,⟨⟨Z967,(R Z5202 u20 20),Z967,Z967⟩,⟨Z1854,(R Z5643 u56 56),Z1854,Z1854⟩,⟨Z2815,Z6456,Z2815,Z2815⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4384,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1231,(R Z5328 u20 20),Z1231,Z1231⟩,⟨(R u109 Z2314 109),(R Z5784 u56 56),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R (R Z6840 u4 4) u104 104),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),(R (R Z4658 u56 56) u106 106),(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u93 Z1488 93),Z5441,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2512 113),(R (R Z6028 u4 4) u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3452,(R (R Z7270 u10 10) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R Z750 u11 11),(R Z5123 u56 56),(R Z750 u11 11),(R Z750 u11 11)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5553,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2667,(R Z6228 u10 10),Z2667,Z2667⟩,⟨Z3795,(R Z7743 u104 104),Z3795,Z3795⟩⟩,⟨⟨Z1022,Z5225,Z1022,Z1022⟩,⟨Z1927,Z5667,Z1927,Z1927⟩,⟨Z2868,(R Z6538 u104 104),Z2868,Z2868⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4466,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1249,(R Z5351 u20 20),Z1249,Z1249⟩,⟨(R u45 Z2331 45),(R (R Z5839 u56 56) u106 106),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3199,(R Z6958 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u72 Z391 72),Z4702,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R u29 Z1504 29),Z5463,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2529 49),(R Z6070 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3501,(R (R Z7371 u11 11) u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5150 u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,Z5586,Z1754,Z1754⟩,⟨Z2742,Z6354,Z2742,Z2742⟩,⟨Z3868,Z7835,Z3868,Z3868⟩⟩,⟨⟨(R u93 Z1083 93),(R Z5251 u106 106),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2015 103),(R Z5698 u56 56),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2921 113),Z6584,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4246⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4534,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1354 u92 92),(R Z5381 u20 20),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2382,(R Z5871 u56 56),Z2382,Z2382⟩,⟨Z3259,(R Z7129 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z510 u106 106),Z5068,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1536 93),Z5497,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2576 49),Z6130,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3617,(R Z7544 u104 104),Z3617,Z3617⟩⟩,⟨⟨Z925,(R Z5179 u56 56),Z925,Z925⟩,⟨(R u103 Z1809 103),Z5611,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2775,Z6404,Z2775,Z2775⟩,Z4132⟩,⟨⟨Z1142,Z5272,Z1142,Z1142⟩,⟨Z2083,(R Z5721 u56 56),Z2083,Z2083⟩,⟨(R u124 Z2985 124),Z6656,(R u124 Z2985 124),(R u124 Z2985 124)⟩,(R Z4290 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4342 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1196,(R Z5309 u56 56),Z1196,Z1196⟩,⟨(R u44 Z2244 44),Z5759,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3041,(R (R Z6759 u4 4) u10 10),Z3041,Z3041⟩⟩,⟨⟨Z300,(R Z4596 u106 106),Z300,Z300⟩,⟨(R u28 Z1414 28),Z5421,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u80 Z2477 80),(R (R Z5998 u4 4) u104 104),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R u124 Z3308 124),(R Z7228 u10 10),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5101,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1593 93),Z5536,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2628,(R Z6186 u10 10),Z2628,Z2628⟩,⟨Z3756,(R (R Z7666 u64 64) u104 104),Z3756,Z3756⟩⟩,⟨⟨Z971,Z5208,Z971,Z971⟩,⟨(R Z1867 u104 104),(R Z5649 u56 56),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u103 Z2819 103),(R Z6464 u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩,(R Z4174 u56 56)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4402,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u72 Z1235 72),(R Z5334 u20 20),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u109 Z2318 109),(R Z5797 u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6850 u4 4),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u103 Z342 103),(R Z4667 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u93 Z1492 93),(R Z5447 u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2516 113),(R Z6036 u10 10),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3460,(R (R Z7312 u11 11) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z776,Z5132,Z776,Z776⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5558,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u124 Z2672 124),(R Z6246 u11 11),(R u124 Z2672 124),(R u124 Z2672 124)⟩,⟨Z3816,Z7761,Z3816,Z3816⟩⟩,⟨⟨Z1034,Z5230,Z1034,Z1034⟩,⟨Z1943,(R Z5673 u106 106),Z1943,Z1943⟩,⟨Z2875,Z6550,Z2875,Z2875⟩,Z4210⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4495,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1286 93),(R (R Z5359 u20 20) u56 56),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2335 45),(R Z5845 u106 106),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3208,(R Z7000 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z434 65),(R Z4718 u56 56),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1508 29),(R Z5469 u56 56),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2549 113),Z6082,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3531,(R Z7493 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5155,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,Z5592,Z1761,Z1761⟩,⟨(R Z2756 u56 56),Z6366,(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z3877⟩,⟨⟨Z1107,Z5256,Z1107,Z1107⟩,⟨(R u103 Z2022 103),(R Z5704 u56 56),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2939 113),(R Z6600 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩,(R Z4256 u20 20)⟩⟩,⟨⟨⟨Z267,Z4547,Z267,Z267⟩,⟨Z1358,(R (R Z5397 u20 20) u106 106),Z1358,Z1358⟩,⟨(R u45 Z2394 45),(R Z5958 u4 4),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u124 Z3291 124),(R Z7137 u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z554,(R Z5077 u20 20),Z554,Z554⟩,⟨(R u29 Z1555 29),Z5502,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2587 49),(R Z6138 u104 104),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3632,(R Z7577 u64 64),Z3632,Z3632⟩⟩,⟨⟨Z930,Z5185,Z930,Z930⟩,⟨Z1819,Z5616,Z1819,Z1819⟩,⟨Z2779,Z6416,Z2779,Z2779⟩,Z4140⟩,⟨⟨Z1146,(R Z5278 u106 106),Z1146,Z1146⟩,⟨(R Z2133 u106 106),(R (R Z5734 u56 56) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2999,(R Z6672 u64 64),Z2999,Z2999⟩,(R (R Z4297 u20 20) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4311 u20 20),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1154,(R (R Z5294 u56 56) u106 106),Z1154,Z1154⟩,⟨(R u44 Z2197 44),Z5741,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u124 Z3026 124),Z6684,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4563 u106 106),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u28 Z1369 28),(R Z5403 u20 20),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u109 Z2411 109),(R (R Z5968 u4 4) u11 11),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u124 Z3296 124),(R Z7169 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z5084 u20 20) u56 56),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1566 29),Z5510,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2602 113),Z6152,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3642,(R Z7608 u104 104),Z3642,Z3642⟩⟩,⟨⟨Z936,(R Z5193 u20 20),Z936,Z936⟩,⟨(R u44 Z1826 44),(R Z5633 u106 106),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2784,Z6430,Z2784,Z2784⟩,Z4148⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4364,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1201,(R Z5317 u20 20),Z1201,Z1201⟩,⟨(R u44 Z2253 44),(R Z5773 u106 106),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3079 124),(R (R (R Z6778 u4 4) u11 11) u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),(R Z4608 u56 56),(R (R Z325 u8 8) u39 39),(R (R Z325 u8 8) u39 39)⟩,⟨(R u29 Z1473 29),Z5429,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2505 49),(R Z6012 u4 4),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3337,(R Z7248 u10 10),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z708 80),Z5114,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u28 Z1617 28),Z5542,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R Z6204 u10 10) u104 104),(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨Z3764,Z7735,Z3764,Z3764⟩⟩,⟨⟨Z985,Z5216,Z985,Z985⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5657,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u103 Z2827 103),Z6482,(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z4186⟩⟩,⟨⟨⟨Z88,(R Z4442 u106 106),Z88,Z88⟩,⟨(R u72 Z1241 72),(R Z5341 u20 20),(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u109 Z2323 109),(R Z5807 u56 56),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z6877 u4 4) u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u72 Z380 72),(R Z4679 u56 56),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1497 93),Z5453,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2522,Z6052,Z2522,Z2522⟩,⟨Z3489,(R Z7353 u11 11),Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5138,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1723,(R Z5573 u56 56),Z1723,Z1723⟩,⟨(R u113 Z2708 113),(R Z6272 u11 11),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3843,(R (R Z7775 u64 64) u104 104),Z3843,Z3843⟩⟩,⟨⟨(R Z1040 u92 92),Z5238,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1969,(R Z5688 u106 106),Z1969,Z1969⟩,⟨Z2888,Z6564,Z2888,Z2888⟩,Z4230⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4510,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1304,(R Z5372 u20 20),Z1304,Z1304⟩,⟨(R u109 Z2357 109),Z5855,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3234 u64 64),(R (R Z7045 u10 10) u104 104),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z455,(R Z5057 u20 20),Z455,Z455⟩,⟨(R u93 Z1529 93),(R Z5488 u106 106),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2554 113),(R Z6100 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3589,(R Z7523 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R Z906 u20 20),Z5163,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1788 u39 39),(R Z5601 u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2768,Z6380,Z2768,Z2768⟩,Z3882⟩,⟨⟨Z1119,Z5263,Z1119,Z1119⟩,⟨(R (R u103 Z2027 103) u104 104),Z5712,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2965,(R Z6614 u104 104),Z2965,Z2965⟩,(R Z4272 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4318,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1170,(R Z5299 u56 56),Z1170,Z1170⟩,⟨(R Z2236 u108 108),Z5746,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 Z3031 124),Z6704,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u72 Z288 72),Z4572,(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1406,(R (R Z5408 u20 20) u56 56),Z1406,Z1406⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z5980 u4 4),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3300,(R (R (R Z7180 u10 10) u11 11) u104 104),Z3300,Z3300⟩⟩,⟨⟨(R Z563 u76 76),Z5091,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1580 93),Z5522,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2612 113),Z6164,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3689,Z7643,Z3689,Z3689⟩⟩,⟨⟨(R Z959 u20 20),(R Z5198 u20 20),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u44 Z1835 44),(R Z5639 u56 56),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2802,Z6440,Z2802,Z2802⟩,Z4156⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4378,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1228,(R Z5322 u20 20),Z1228,Z1228⟩,⟨(R u45 Z2305 45),(R Z5779 u56 56),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R (R Z6810 u4 4) u104 104),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4652 u106 106),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u93 Z1485 93),(R Z5436 u106 106),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2509 113),(R Z6020 u4 4),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3382,(R Z7255 u10 10),Z3382,Z3382⟩⟩,⟨⟨(R (R Z745 u11 11) u16 16),Z5118,(R (R Z745 u11 11) u16 16),(R (R Z745 u11 11) u16 16)⟩,⟨(R u80 Z1648 80),Z5549,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u124 Z2662 124),(R Z6216 u10 10),(R u124 Z2662 124),(R u124 Z2662 124)⟩,⟨Z3774,Z7739,Z3774,Z3774⟩⟩,⟨⟨Z1018,Z5222,Z1018,Z1018⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5663,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2833 103),(R Z6492 u64 64),(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4190 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4454 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1245,(R Z5347 u20 20),Z1245,Z1245⟩,⟨(R u109 Z2328 109),(R Z5813 u56 56),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3182 u64 64),(R (R Z6909 u10 10) u104 104),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u72 Z385 72),(R Z4694 u56 56),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u29 Z1501 29),Z5459,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),Z6064,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3496,(R (R Z7361 u11 11) u64 64),Z3496,Z3496⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5143,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1737,Z5580,Z1737,Z1737⟩,⟨(R u113 Z2720 113),(R Z6288 u11 11),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3855,(R Z7810 u104 104),Z3855,Z3855⟩⟩,⟨⟨(R u93 Z1076 93),Z5245,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1974 u104 104),(R Z5694 u56 56),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R Z2892 u104 104),Z6578,(R Z2892 u104 104),(R Z2892 u104 104)⟩,Z4235⟩⟩,⟨⟨⟨Z194,Z4518,Z194,Z194⟩,⟨Z1350,(R Z5377 u20 20),Z1350,Z1350⟩,⟨(R u109 Z2364 109),(R Z5864 u56 56),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3246,(R Z7106 u64 64),Z3246,Z3246⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5063,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1533 93),(R Z5493 u106 106),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2558 113),Z6116,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3613,(R Z7541 u104 104),Z3613,Z3613⟩⟩,⟨⟨Z922,(R Z5176 u106 106),Z922,Z922⟩,⟨(R u103 Z1798 103),Z5607,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2772,Z6396,Z2772,Z2772⟩,Z4124⟩,⟨⟨Z1134,Z5268,Z1134,Z1134⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),(R Z5718 u106 106),(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨(R u124 Z2976 124),(R (R Z6625 u64 64) u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩,(R Z4280 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4332,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1187,Z5305,Z1187,Z1187⟩,⟨(R Z2240 u108 108),(R Z5754 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3035 124),(R (R Z6752 u4 4) u10 10),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z292,Z4587,Z292,Z292⟩,⟨(R Z1410 u92 92),(R (R Z5414 u20 20) u56 56),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u44 Z2440 44),(R Z5992 u4 4),(R u44 Z2440 44),(R u44 Z2440 44)⟩,⟨Z3304,(R Z7210 u10 10),Z3304,Z3304⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5097,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1590 93),Z5531,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2616 113),(R (R Z6172 u10 10) u11 11),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3733,(R Z7661 u104 104),Z3733,Z3733⟩⟩,⟨⟨Z968,(R Z5203 u20 20),Z968,Z968⟩,⟨Z1860,Z5645,Z1860,Z1860⟩,⟨(R u103 Z2816 103),Z6458,(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z4167⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4386,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1232,(R Z5329 u20 20),Z1232,Z1232⟩,⟨(R u109 Z2315 109),(R Z5785 u56 56),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),(R Z6842 u4 4),(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z4659 u56 56) u106 106),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u93 Z1489 93),Z5442,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2513 113),Z6030,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3455,(R (R (R Z7271 u10 10) u64 64) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u80 Z755 80),Z5125,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5554,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u124 Z2668 124),(R (R Z6232 u10 10) u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,⟨Z3799,(R Z7745 u104 104),Z3799,Z3799⟩⟩,⟨⟨Z1025,Z5226,Z1025,Z1025⟩,⟨Z1936,(R Z5668 u56 56),Z1936,Z1936⟩,⟨Z2870,(R Z6540 u104 104),Z2870,Z2870⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4470,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R Z5353 u20 20),Z1254,Z1254⟩,⟨(R u45 Z2332 45),(R Z5841 u106 106),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3205,(R Z6974 u104 104),Z3205,Z3205⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z4703,(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u29 Z1505 29),Z5464,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),(R Z6072 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3503,(R (R (R Z7376 u11 11) u64 64) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5151,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1757,Z5587,Z1757,Z1757⟩,⟨Z2743,Z6356,Z2743,Z2743⟩,Z3873⟩,⟨⟨(R u93 Z1088 93),Z5252,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2016 103),Z5700,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2927 113),Z6588,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4535,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1355 u92 92),(R (R Z5383 u20 20) u106 106),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2383 45),Z5930,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3260,Z7131,Z3260,Z3260⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5069 u56 56),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1552,Z5498,Z1552,Z1552⟩,⟨(R u49 Z2577 49),Z6132,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3618,(R (R Z7545 u64 64) u104 104),Z3618,Z3618⟩⟩,⟨⟨Z926,Z5181,Z926,Z926⟩,⟨(R u103 Z1810 103),Z5612,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2776,Z6410,Z2776,Z2776⟩,Z4134⟩,⟨⟨Z1143,(R Z5273 u56 56),Z1143,Z1143⟩,⟨(R u109 Z2121 109),Z5723,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2987 124),Z6660,(R u124 Z2987 124),(R u124 Z2987 124)⟩,(R Z4292 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4350,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1197,Z5312,Z1197,Z1197⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z5768 u106 106),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨Z3042,(R (R (R Z6763 u4 4) u10 10) u64 64),Z3042,Z3042⟩⟩,⟨⟨(R Z321 u8 8),Z4599,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z5424 u106 106),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z6000 u4 4) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,⟨(R u124 Z3309 124),(R (R Z7230 u10 10) u104 104),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z671,Z5103,Z671,Z671⟩,⟨(R u93 Z1594 93),Z5537,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6188 u10 10),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,⟨Z3758,Z7679,Z3758,Z3758⟩⟩,⟨⟨Z972,Z5209,Z972,Z972⟩,⟨(R Z1868 u108 108),Z5652,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2820,Z6470,Z2820,Z2820⟩,(R Z4175 u56 56)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4406 u56 56),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1236,(R Z5335 u20 20),Z1236,Z1236⟩,⟨(R u109 Z2319 109),(R (R Z5798 u56 56) u106 106),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6855 u4 4) u64 64),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z343,(R Z4671 u106 106),Z343,Z343⟩,⟨(R u93 Z1493 93),Z5448,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2517 113),(R Z6040 u11 11),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3462,(R Z7320 u11 11),Z3462,Z3462⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5133,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5566 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2673,(R Z6248 u11 11),Z2673,Z2673⟩,⟨Z3818,(R Z7770 u104 104),Z3818,Z3818⟩⟩,⟨⟨(R Z1036 u92 92),(R Z5231 u56 56),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1956,Z5675,Z1956,Z1956⟩,⟨Z2877,Z6552,Z2877,Z2877⟩,Z4211⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4498 u56 56),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1287 93),(R Z5363 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2336 45),(R (R Z5848 u56 56) u106 106),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3209,(R Z7011 u104 104),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z440 65),(R Z4720 u56 56),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1509 29),Z5471,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2550 113),Z6084,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3536,(R Z7504 u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5156,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1762 u106 106),Z5593,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2757 u56 56),Z6368,(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3878⟩,⟨⟨Z1108,Z5257,Z1108,Z1108⟩,⟨(R u103 Z2023 103),Z5707,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2942,(R Z6606 u104 104),Z2942,Z2942⟩,(R Z4258 u20 20)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4550,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1359 u92 92),(R (R Z5398 u20 20) u106 106),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2395 45),(R Z5960 u4 4),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3292,(R Z7147 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z555,(R Z5078 u20 20),Z555,Z555⟩,⟨(R u29 Z1556 29),(R Z5504 u56 56),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2588 49),(R Z6140 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3633,Z7588,Z3633,Z3633⟩⟩,⟨⟨Z931,Z5186,Z931,Z931⟩,⟨(R u44 Z1820 44),(R Z5618 u106 106),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2780,(R Z6418 u104 104),Z2780,Z2780⟩,Z4142⟩,⟨⟨Z1147,Z5280,Z1147,Z1147⟩,⟨(R u44 Z2139 44),(R Z5736 u106 106),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3011,Z6674,Z3011,Z3011⟩,(R (R Z4298 u20 20) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4312 u20 20),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1155,(R Z5296 u106 106),Z1155,Z1155⟩,⟨Z2230,Z5742,Z2230,Z2230⟩,⟨(R u124 Z3028 124),(R Z6688 u64 64),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4564 u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1375,(R (R Z5404 u20 20) u56 56),Z1375,Z1375⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5974 u4 4),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u124 Z3297 124),(R (R Z7175 u10 10) u11 11),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R Z560 u76 76),(R Z5086 u20 20),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1567 29),Z5515,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2603 113),Z6154,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3645,(R (R Z7611 u64 64) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z953,(R Z5194 u20 20),Z953,Z953⟩,⟨(R u44 Z1829 44),(R (R Z5634 u56 56) u106 106),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2785,Z6432,Z2785,Z2785⟩,Z4151⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4366,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1203,(R Z5318 u20 20),Z1203,Z1203⟩,⟨(R u44 (R u12 Z2255 12) 44),Z5774,(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u124 Z3080 124),(R (R Z6798 u4 4) u104 104),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u72 Z328 72),Z4615,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u29 Z1477 29),Z5430,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2506 113),(R Z6014 u4 4),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3339,(R (R Z7249 u10 10) u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u80 Z710 80),Z5115,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R (R Z1630 u16 16) u64 64),(R Z5544 u106 106),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6210 u10 10),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨Z3765,Z7736,Z3765,Z3765⟩⟩,⟨⟨Z986,Z5217,Z986,Z986⟩,⟨(R u109 Z1905 109),Z5658,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2829 103),Z6484,(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4187⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4443 u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1242,(R Z5342 u20 20),Z1242,Z1242⟩,⟨(R u109 Z2324 109),Z5809,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,(R (R Z6880 u4 4) u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z4686,(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1498 93),Z5454,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2523 49),Z6054,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3491,(R (R Z7354 u11 11) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5139,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1733,Z5575,Z1733,Z1733⟩,⟨(R u113 Z2713 113),(R Z6276 u11 11),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3847,Z7789,Z3847,Z3847⟩⟩,⟨⟨(R Z1041 u92 92),(R Z5240 u106 106),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1971 u104 104),(R (R Z5689 u56 56) u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2889 u104 104),(R Z6568 u64 64),(R Z2889 u104 104),(R Z2889 u104 104)⟩,Z4231⟩⟩,⟨⟨⟨(R u72 Z180 72),Z4511,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1307,(R Z5373 u20 20),Z1307,Z1307⟩,⟨(R u109 Z2358 109),Z5856,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3235 u64 64),(R (R Z7067 u11 11) u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z491,Z5058,Z491,Z491⟩,⟨(R u93 Z1530 93),(R Z5489 u106 106),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2555 113),(R Z6104 u10 10),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3591,Z7526,Z3591,Z3591⟩⟩,⟨⟨(R Z907 u20 20),(R Z5172 u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1789,Z5603,Z1789,Z1789⟩,⟨Z2769,Z6382,Z2769,Z2769⟩,Z3885⟩,⟨⟨Z1125,(R Z5264 u56 56),Z1125,Z1125⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z5713 u56 56),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R Z2967 u60 60),(R Z6616 u104 104),(R Z2967 u60 60),(R Z2967 u60 60)⟩,(R Z4274 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4322,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1180,Z5301,Z1180,Z1180⟩,⟨(R Z2237 u108 108),(R Z5748 u56 56),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u124 Z3032 124),(R Z6712 u64 64),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u72 Z289 72),(R Z4575 u56 56),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R Z1407 u92 92),(R Z5410 u20 20),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5982 u4 4),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨(R u124 Z3301 124),(R (R Z7183 u10 10) u11 11),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨Z564,Z5092,Z564,Z564⟩,⟨(R u93 Z1581 93),(R Z5525 u106 106),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2613 113),(R Z6166 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3690,(R Z7644 u104 104),Z3690,Z3690⟩⟩,⟨⟨(R Z960 u20 20),(R Z5199 u20 20),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1847,Z5641,Z1847,Z1847⟩,⟨Z2805,(R Z6448 u64 64),Z2805,Z2805⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4380,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1229,(R (R Z5323 u20 20) u56 56),Z1229,Z1229⟩,⟨(R u45 Z2312 45),Z5781,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z6817 u4 4) u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z4654 u106 106),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u93 Z1486 93),Z5438,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2510 113),(R Z6024 u4 4),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,(R (R Z7256 u10 10) u64 64),Z3385,Z3385⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),Z5121,(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u80 Z1652 80),Z5550,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u124 Z2663 124),(R Z6218 u10 10),(R u124 Z2663 124),(R u124 Z2663 124)⟩,⟨Z3793,(R Z7740 u64 64),Z3793,Z3793⟩⟩,⟨⟨Z1019,Z5223,Z1019,Z1019⟩,⟨(R u109 Z1917 109),(R Z5665 u106 106),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2835,Z6534,Z2835,Z2835⟩,Z4194⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4456 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u72 Z1246 72),(R (R Z5348 u20 20) u56 56),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2329,Z5816,Z2329,Z2329⟩,⟨Z3183,(R (R Z6931 u11 11) u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z4695 u56 56),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u29 Z1502 29),(R Z5460 u56 56),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2527 49),Z6066,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3498,(R (R Z7362 u11 11) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5144 u56 56),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1750,(R Z5582 u56 56),Z1750,Z1750⟩,⟨Z2731,(R (R Z6292 u11 11) u64 64),Z2731,Z2731⟩,⟨Z3857,(R (R Z7811 u64 64) u104 104),Z3857,Z3857⟩⟩,⟨⟨(R u93 Z1077 93),Z5247,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1975,Z5696,Z1975,Z1975⟩,⟨(R u49 Z2895 49),Z6580,(R u49 Z2895 49),(R u49 Z2895 49)⟩,(R Z4239 u56 56)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4526 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1352,(R (R Z5378 u20 20) u56 56),Z1352,Z1352⟩,⟨(R u109 Z2365 109),(R Z5865 u56 56),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3255,(R Z7117 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z5066 u106 106),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1534 93),Z5494,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2574,Z6118,Z2574,Z2574⟩,⟨Z3614,(R Z7542 u104 104),Z3614,Z3614⟩⟩,⟨⟨Z923,(R Z5177 u106 106),Z923,Z923⟩,⟨Z1799,Z5608,Z1799,Z1799⟩,⟨Z2773,(R Z6400 u64 64),Z2773,Z2773⟩,(R Z4126 u20 20)⟩,⟨⟨Z1136,(R Z5270 u106 106),Z1136,Z1136⟩,⟨(R (R (R Z2055 u8 8) u39 39) u56 56),Z5719,(R (R (R Z2055 u8 8) u39 39) u56 56),(R (R (R Z2055 u8 8) u39 39) u56 56)⟩,⟨Z2979,(R (R Z6628 u64 64) u104 104),Z2979,Z2979⟩,(R (R Z4286 u20 20) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4334,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1193,Z5306,Z1193,Z1193⟩,⟨Z2241,Z5756,Z2241,Z2241⟩,⟨Z3037,(R (R Z6754 u4 4) u10 10),Z3037,Z3037⟩⟩,⟨⟨Z293,Z4588,Z293,Z293⟩,⟨(R Z1411 u92 92),(R Z5417 u20 20),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5994 u4 4),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3305,(R Z7217 u10 10),Z3305,Z3305⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5098 u56 56),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1591 93),Z5533,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2617 113),(R Z6180 u10 10),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3735,(R Z7662 u104 104),Z3735,Z3735⟩⟩,⟨⟨Z969,(R (R Z5204 u20 20) u56 56),Z969,Z969⟩,⟨(R (R Z1865 u104 104) u108 108),Z5646,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2817,Z6460,Z2817,Z2817⟩,Z4170⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4388,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u72 Z1233 72),(R Z5330 u20 20),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u109 Z2316 109),Z5788,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R (R Z6847 u4 4) u64 64),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨Z340,(R (R Z4660 u56 56) u106 106),Z340,Z340⟩,⟨(R u93 Z1490 93),Z5443,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2514 113),Z6032,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3456,(R Z7284 u10 10),Z3456,Z3456⟩⟩,⟨⟨(R u80 Z756 80),Z5127,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5555 u56 56),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u124 Z2669 124),(R Z6240 u11 11),(R u124 Z2669 124),(R u124 Z2669 124)⟩,⟨Z3811,(R Z7746 u104 104),Z3811,Z3811⟩⟩,⟨⟨Z1027,(R Z5228 u106 106),Z1027,Z1027⟩,⟨Z1937,Z5670,Z1937,Z1937⟩,⟨Z2871,Z6546,Z2871,Z2871⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4486 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1255 29),(R Z5357 u20 20),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2333 45),(R Z5842 u106 106),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3206,(R Z6981 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z4707,(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u29 Z1506 29),(R Z5466 u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2531 49),Z6078,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3505,(R (R Z7387 u11 11) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5152,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1759 u106 106),Z5588,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2751,Z6362,Z2751,Z2751⟩,Z3874⟩,⟨⟨Z1091,Z5253,Z1091,Z1091⟩,⟨(R u103 Z2020 103),Z5701,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2933 113),Z6592,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4252⟩⟩,⟨⟨⟨Z244,(R Z4538 u56 56),Z244,Z244⟩,⟨(R Z1356 u92 92),(R Z5385 u20 20),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2385 45),(R Z5954 u4 4),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3261,Z7132,Z3261,Z3261⟩⟩,⟨⟨Z550,Z5071,Z550,Z550⟩,⟨Z1553,(R Z5499 u56 56),Z1553,Z1553⟩,⟨(R u49 Z2578 49),Z6134,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3619,Z7559,Z3619,Z3619⟩⟩,⟨⟨Z927,Z5182,Z927,Z927⟩,⟨Z1815,(R Z5613 u56 56),Z1815,Z1815⟩,⟨Z2777,Z6412,Z2777,Z2777⟩,Z4136⟩,⟨⟨Z1144,Z5275,Z1144,Z1144⟩,⟨(R u109 Z2122 109),(R Z5732 u106 106),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2990,Z6664,Z2990,Z2990⟩,(R Z4294 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4352,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1198,(R Z5313 u20 20),Z1198,Z1198⟩,⟨(R u44 Z2247 44),(R Z5769 u106 106),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3043,(R (R Z6769 u4 4) u11 11),Z3043,Z3043⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z4602,(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z5425,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u49 Z2490 49),(R Z6006 u4 4),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3314,(R Z7233 u10 10),Z3314,Z3314⟩⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z5104,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨(R u93 Z1595 93),(R Z5538 u56 56),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6196 u10 10),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨Z3759,Z7680,Z3759,Z3759⟩⟩,⟨⟨Z979,Z5210,Z979,Z979⟩,⟨(R (R Z1869 u104 104) u108 108),Z5653,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u103 Z2821 103),Z6472,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z4182⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4418,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u72 Z1237 72),(R (R Z5336 u20 20) u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2320 109),(R Z5800 u106 106),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6857 u4 4) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u103 Z344 103),Z4675,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u93 Z1494 93),Z5449,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),Z6046,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3465,(R Z7322 u11 11),Z3465,Z3465⟩⟩,⟨⟨(R u80 Z806 80),(R Z5134 u56 56),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5568 u56 56) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u124 Z2674 124),(R Z6256 u11 11),(R u124 Z2674 124),(R u124 Z2674 124)⟩,⟨Z3823,(R Z7771 u104 104),Z3823,Z3823⟩⟩,⟨⟨(R Z1037 u92 92),Z5233,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1957,(R Z5676 u56 56),Z1957,Z1957⟩,⟨Z2881,Z6554,Z2881,Z2881⟩,Z4215⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4499 u56 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1292 93),(R (R Z5366 u20 20) u106 106),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2337 45),(R (R Z5849 u56 56) u106 106),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3211,(R (R Z7015 u64 64) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z441 65),Z4730,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1510 29),(R Z5474 u106 106),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2551 113),Z6086,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3545,Z7507,Z3545,Z3545⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5158 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1763 u106 106),(R Z5594 u56 56),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2762,(R Z6370 u104 104),Z2762,Z2762⟩,Z3879⟩,⟨⟨Z1111,Z5258,Z1111,Z1111⟩,⟨(R (R u103 Z2024 103) u104 104),Z5708,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2946,(R Z6608 u104 104),Z2946,Z2946⟩,(R Z4262 u20 20)⟩⟩,⟨⟨⟨(R u72 Z275 72),Z4551,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1360,(R (R (R Z5399 u20 20) u56 56) u106 106),Z1360,Z1360⟩,⟨(R u45 Z2398 45),(R (R Z5962 u4 4) u10 10),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3293,(R Z7148 u104 104),Z3293,Z3293⟩⟩,⟨⟨Z556,(R (R Z5081 u20 20) u106 106),Z556,Z556⟩,⟨(R u29 Z1557 29),(R Z5505 u56 56),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2589 49),Z6146,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3635,(R Z7589 u104 104),Z3635,Z3635⟩⟩,⟨⟨Z932,(R Z5188 u56 56),Z932,Z932⟩,⟨Z1821,Z5620,Z1821,Z1821⟩,⟨Z2781,(R Z6420 u104 104),Z2781,Z2781⟩,Z4143⟩,⟨⟨Z1148,(R Z5281 u56 56),Z1148,Z1148⟩,⟨(R u44 Z2150 44),(R Z5737 u106 106),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z3016,Z6676,Z3016,Z3016⟩,(R (R Z4300 u20 20) u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4314,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1158,(R Z5297 u106 106),Z1158,Z1158⟩,⟨Z2233,(R Z5743 u56 56),Z2233,Z2233⟩,⟨(R u124 Z3029 124),Z6692,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u72 Z286 72),Z4568,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1402,(R Z5406 u20 20),Z1402,Z1402⟩,⟨(R u109 Z2420 109),(R Z5976 u4 4),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3298,(R (R Z7176 u10 10) u11 11),Z3298,Z3298⟩⟩,⟨⟨(R Z561 u76 76),(R Z5087 u20 20),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1568 29),Z5516,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2604 113),Z6156,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3649,Z7625,Z3649,Z3649⟩⟩,⟨⟨(R Z957 u20 20),(R Z5195 u20 20),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1830,(R Z5636 u106 106),Z1830,Z1830⟩,⟨Z2786,Z6434,Z2786,Z2786⟩,Z4152⟩⟩,⟨⟨⟨Z35,Z4370,Z35,Z35⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R Z5320 u20 20) u106 106),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u44 (R u12 Z2257 12) 44),Z5777,(R u44 (R u12 Z2257 12) 44),(R u44 (R u12 Z2257 12) 44)⟩,⟨(R u124 Z3083 124),(R (R Z6805 u4 4) u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u72 Z329 72),Z4618,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u29 Z1483 29),Z5432,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2507 113),(R Z6016 u4 4),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3341,(R Z7251 u10 10),Z3341,Z3341⟩⟩,⟨⟨Z722,Z5116,Z722,Z722⟩,⟨(R u80 Z1640 80),Z5546,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u124 Z2659 124),(R Z6212 u10 10),(R u124 Z2659 124),(R u124 Z2659 124)⟩,⟨Z3767,Z7737,Z3767,Z3767⟩⟩,⟨⟨Z988,(R Z5218 u56 56),Z988,Z988⟩,⟨(R u109 Z1906 109),(R Z5659 u56 56),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2830 103),Z6488,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4188⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4450,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u72 Z1243 72),(R Z5343 u20 20),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2325 109),Z5810,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3180 u64 64),(R (R Z6901 u10 10) u11 11),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u72 Z382 72),Z4687,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u93 Z1499 93),(R Z5457 u106 106),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),Z6056,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3493,(R Z7356 u11 11),Z3493,Z3493⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z5141 u106 106),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1735,(R Z5577 u56 56),Z1735,Z1735⟩,⟨(R u113 Z2714 113),(R Z6280 u11 11),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3852,(R Z7806 u104 104),Z3852,Z3852⟩⟩,⟨⟨(R u29 Z1044 29),Z5242,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1972 u104 104),(R Z5692 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2890 u104 104),(R Z6570 u104 104),(R Z2890 u104 104),(R Z2890 u104 104)⟩,Z4232⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4515,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u28 Z1322 28),(R (R Z5375 u20 20) u106 106),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u109 Z2359 109),(R Z5858 u56 56),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3237,(R Z7087 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z502,Z5059,Z502,Z502⟩,⟨(R u93 Z1531 93),(R (R Z5490 u56 56) u106 106),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2556 113),(R Z6108 u11 11),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3595,(R Z7531 u104 104),Z3595,Z3595⟩⟩,⟨⟨Z920,(R Z5173 u106 106),Z920,Z920⟩,⟨(R u103 Z1796 103),(R Z5604 u56 56),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2770,Z6384,Z2770,Z2770⟩,Z3886⟩,⟨⟨Z1131,Z5266,Z1131,Z1131⟩,⟨(R u103 Z2029 103),Z5715,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2970 u60 60),(R Z6620 u104 104),(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R Z4276 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4326,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1181,Z5302,Z1181,Z1181⟩,⟨(R Z2238 u108 108),(R Z5749 u56 56),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3033 124),(R Z6738 u4 4),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z290,Z4583,Z290,Z290⟩,⟨(R Z1408 u92 92),(R Z5411 u20 20),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2424 109),(R Z5984 u4 4),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R u124 Z3302 124),(R Z7205 u10 10),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5095 u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1582 93),Z5526,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2614 113),(R Z6168 u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3691,Z7646,Z3691,Z3691⟩⟩,⟨⟨Z962,(R (R Z5201 u20 20) u106 106),Z962,Z962⟩,⟨Z1848,Z5642,Z1848,Z1848⟩,⟨(R (R Z2810 u39 39) u56 56),Z6454,(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4382,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u72 Z1230 72),(R Z5326 u20 20),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u109 Z2313 109),Z5782,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z6839 u4 4),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4655 u106 106),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u93 Z1487 93),(R Z5439 u56 56),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2511 113),(R (R Z6026 u4 4) u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3451,(R (R Z7266 u10 10) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),Z5122,(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R Z1654 u92 92),(R Z5552 u106 106),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u124 Z2665 124),(R Z6224 u10 10),(R u124 Z2665 124),(R u124 Z2665 124)⟩,⟨Z3794,(R Z7742 u104 104),Z3794,Z3794⟩⟩,⟨⟨Z1021,Z5224,Z1021,Z1021⟩,⟨Z1924,Z5666,Z1924,Z1924⟩,⟨Z2867,Z6536,Z2867,Z2867⟩,Z4198⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4462,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u72 Z1247 72),(R Z5350 u20 20),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u45 Z2330 45),(R Z5838 u106 106),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3195,(R Z6951 u104 104),Z3195,Z3195⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z4696 u56 56),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1503 29),Z5462,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2528 49),Z6068,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3500,(R (R Z7369 u11 11) u64 64),Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5147,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1751,(R Z5583 u56 56),Z1751,Z1751⟩,⟨Z2734,Z6350,Z2734,Z2734⟩,⟨Z3866,(R (R Z7814 u64 64) u104 104),Z3866,Z3866⟩⟩,⟨⟨(R u93 Z1082 93),Z5248,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1976 u104 104),Z5697,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2902 49),Z6582,(R u49 Z2902 49),(R u49 Z2902 49)⟩,(R Z4240 u56 56)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4527 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1353,(R Z5380 u20 20),Z1353,Z1353⟩,⟨(R Z2381 u106 106),Z5868,(R Z2381 u106 106),(R Z2381 u106 106)⟩,⟨Z3258,Z7128,Z3258,Z3258⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5067,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1535 93),(R Z5495 u56 56),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2575,Z6120,Z2575,Z2575⟩,⟨Z3615,(R Z7543 u104 104),Z3615,Z3615⟩⟩,⟨⟨Z924,Z5178,Z924,Z924⟩,⟨(R u103 Z1808 103),(R Z5610 u106 106),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2774,Z6402,Z2774,Z2774⟩,Z4130⟩,⟨⟨Z1140,Z5271,Z1140,Z1140⟩,⟨(R (R Z2056 u8 8) u56 56),Z5720,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u124 Z2983 124),Z6654,(R u124 Z2983 124),(R u124 Z2983 124)⟩,(R (R Z4288 u20 20) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4336,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1195,(R Z5308 u56 56),Z1195,Z1195⟩,⟨(R u44 Z2243 44),(R Z5757 u56 56),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3038,(R (R (R Z6756 u4 4) u10 10) u104 104),Z3038,Z3038⟩⟩,⟨⟨Z298,(R Z4595 u106 106),Z298,Z298⟩,⟨Z1412,Z5420,Z1412,Z1412⟩,⟨(R u80 Z2471 80),(R Z5996 u4 4),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨(R u124 Z3307 124),(R (R Z7219 u10 10) u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5100,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1592 93),(R Z5535 u106 106),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2626,(R Z6184 u10 10),Z2626,Z2626⟩,⟨Z3741,(R Z7663 u104 104),Z3741,Z3741⟩⟩,⟨⟨Z970,(R Z5206 u20 20),Z970,Z970⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5648 u56 56),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2818,(R Z6462 u104 104),Z2818,Z2818⟩,Z4171⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4399,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1234,(R Z5331 u20 20),Z1234,Z1234⟩,⟨(R u109 Z2317 109),(R Z5796 u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3105,(R (R Z6848 u4 4) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u103 Z341 103),(R Z4666 u106 106),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u93 Z1491 93),Z5444,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2515 113),(R Z6034 u10 10),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3458,(R (R Z7291 u10 10) u64 64),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z757 80),Z5128,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5557,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u124 Z2671 124),(R Z6244 u11 11),(R u124 Z2671 124),(R u124 Z2671 124)⟩,⟨Z3813,(R (R Z7747 u64 64) u104 104),Z3813,Z3813⟩⟩,⟨⟨Z1031,Z5229,Z1031,Z1031⟩,⟨Z1940,Z5671,Z1940,Z1940⟩,⟨Z2873,Z6548,Z2873,Z2873⟩,Z4207⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4487 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1281 93),(R Z5358 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2334 45),(R (R Z5843 u56 56) u106 106),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3207,Z6996,Z3207,Z3207⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),(R Z4714 u56 56),(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u29 Z1507 29),Z5468,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2532 49),Z6080,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3506,(R Z7390 u11 11),Z3506,Z3506⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5153 u56 56),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1760 u106 106),Z5589,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2754,Z6364,Z2754,Z2754⟩,Z3875⟩,⟨⟨Z1095,(R Z5254 u56 56),Z1095,Z1095⟩,⟨(R u103 Z2021 103),(R Z5703 u56 56),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u113 Z2934 113),Z6596,(R u113 Z2934 113),(R u113 Z2934 113)⟩,(R Z4254 u20 20)⟩⟩,⟨⟨⟨Z247,Z4546,Z247,Z247⟩,⟨(R Z1357 u92 92),(R (R Z5386 u20 20) u56 56),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u45 Z2386 45),(R Z5956 u4 4),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3263,(R Z7136 u64 64),Z3263,Z3263⟩⟩,⟨⟨Z551,(R Z5075 u20 20),Z551,Z551⟩,⟨(R u29 Z1554 29),Z5501,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2579 49),Z6136,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3620,(R Z7570 u104 104),Z3620,Z3620⟩⟩,⟨⟨Z929,(R Z5183 u56 56),Z929,Z929⟩,⟨Z1818,Z5615,Z1818,Z1818⟩,⟨Z2778,Z6414,Z2778,Z2778⟩,Z4138⟩,⟨⟨Z1145,Z5276,Z1145,Z1145⟩,⟨(R u109 Z2128 109),(R Z5733 u106 106),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2997 u106 106),Z6668,(R Z2997 u106 106),(R Z2997 u106 106)⟩,(R Z4296 u20 20)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4354 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1199,(R Z5314 u20 20),Z1199,Z1199⟩,⟨(R u44 (R u12 Z2249 12) 44),(R (R Z5770 u56 56) u106 106),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3044,(R (R (R Z6771 u4 4) u11 11) u104 104),Z3044,Z3044⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z4603,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z5426,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u49 Z2491 49),(R Z6008 u4 4),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3318,(R Z7235 u10 10),Z3318,Z3318⟩⟩,⟨⟨(R (R Z694 u10 10) u16 16),Z5109,(R (R Z694 u10 10) u16 16),(R (R Z694 u10 10) u16 16)⟩,⟨Z1604,Z5540,Z1604,Z1604⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z6200 u10 10),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,⟨Z3762,(R Z7684 u64 64),Z3762,Z3762⟩⟩,⟨⟨Z980,Z5212,Z980,Z980⟩,⟨(R (R Z1870 u104 104) u108 108),Z5654,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2822,Z6474,Z2822,Z2822⟩,Z4183⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4422,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u72 Z1239 72),(R Z5339 u20 20),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 Z2321 109),(R Z5801 u106 106),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z6862 u4 4) u64 64) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u103 Z345 103),Z4676,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u93 Z1495 93),(R Z5450 u56 56),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2519 113),Z6048,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3467,(R (R Z7324 u11 11) u104 104),Z3467,Z3467⟩⟩,⟨⟨(R u80 Z807 80),Z5136,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5571 u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2677,(R Z6260 u11 11),Z2677,Z2677⟩,⟨Z3825,(R Z7773 u104 104),Z3825,Z3825⟩⟩,⟨⟨Z1038,Z5234,Z1038,Z1038⟩,⟨Z1967,Z5679,Z1967,Z1967⟩,⟨Z2884,Z6556,Z2884,Z2884⟩,Z4216⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4500 u56 56),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1293 93),(R Z5368 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2338 45),(R Z5852 u106 106),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3232 u64 64),Z7029,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4731,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1527 93),Z5476,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2552 113),Z6088,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3546,(R Z7511 u64 64),Z3546,Z3546⟩⟩,⟨⟨Z883,Z5160,Z883,Z883⟩,⟨Z1765,Z5597,Z1765,Z1765⟩,⟨Z2763,(R Z6372 u104 104),Z2763,Z2763⟩,Z3880⟩,⟨⟨Z1114,(R Z5261 u106 106),Z1114,Z1114⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z5710 u106 106),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2952,(R Z6610 u104 104),Z2952,Z2952⟩,(R Z4266 u20 20)⟩⟩,⟨⟨⟨(R u72 Z276 72),Z4555,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u28 Z1362 28),(R (R Z5401 u20 20) u106 106),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u109 Z2409 109),(R (R Z5964 u4 4) u10 10),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3294,(R (R Z7151 u64 64) u104 104),Z3294,Z3294⟩⟩,⟨⟨Z557,(R Z5082 u20 20),Z557,Z557⟩,⟨(R u29 Z1564 29),Z5508,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2590 49),Z6148,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3639,Z7592,Z3639,Z3639⟩⟩,⟨⟨Z933,(R Z5189 u56 56),Z933,Z933⟩,⟨(R u44 Z1823 44),(R Z5621 u56 56),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2782,Z6426,Z2782,Z2782⟩,Z4144⟩,⟨⟨Z1149,(R Z5292 u106 106),Z1149,Z1149⟩,⟨(R Z2161 u10 10),Z5738,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3018,Z6680,Z3018,Z3018⟩,(R Z4306 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28811 ok28811)
