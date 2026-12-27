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
private def s29215 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131954482987054) (lf 57349) (lf 57349)) (node (lf 8560081976655523119240) (lf 9298167915131978907694) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 129756131049612) (lf 140748629696550) (lf 129756131049612) (lf 129756131049612)) (node (lf 1135041812513980596) (lf 972886382169604132) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13490004103) (lf 774711505353801756) (lf 13490004103) (lf 13490004103)) (node (lf 132503030849705) (lf 1080987069562224716) (lf 132503030849705) (lf 132503030849705)) (node (lf 1024077) (lf 138005084799056) (lf 1024077) (lf 1024077)) (node (lf 17249067201) (lf 9003074065242245660740) (lf 17249067201) (lf 17249067201))) (node (node (lf 1543675923) (lf 1080958479172468766) (lf 1543675923) (lf 1543675923)) (node (lf 2056381) (lf 891797947766325260) (lf 2056381) (lf 2056381)) (node (lf 7047274535) (lf 891787498379329544) (lf 7047274535) (lf 7047274535)) (lf 3227973)) (node (node (lf 1581215) (lf 131954281611328) (lf 1581215) (lf 1581215)) (node (lf 46734412161093) (lf 1098963531162615828) (lf 46734412161093) (lf 46734412161093)) (node (lf 139104396091597) (lf 1153052356020912142) (lf 139104396091597) (lf 139104396091597)) (lf 918823944650850332))) (node (node (node (lf 1597579) (lf 131953610481718) (lf 1597579) (lf 1597579)) (node (lf 59926672416805) (lf 1144013269855010868) (lf 59926672416805) (lf 59926672416805)) (node (lf 184723389907016) (lf 1130537658700693552) (lf 184723389907016) (lf 184723389907016)) (node (lf 9372058511608756486326) (lf 972874287675736102) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 9887652997285959254020) (lf 9297933718055750565916) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12148170899) (lf 9372081019704308629600) (lf 12148170899) (lf 12148170899)) (node (lf 17248821465) (lf 1071984265065775208) (lf 17248821465) (lf 17248821465)) (node (lf 3350935) (lf 17181638736) (lf 3350935) (lf 3350935))) (node (node (lf 810733704834072708) (lf 918821191039942686) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107757) (lf 140754333827084) (lf 8389107757) (lf 8389107757)) (node (lf 15503777959) (lf 1153049057083326472) (lf 15503777959) (lf 15503777959)) (lf 3162467)) (node (node (lf 10773348927598900822020) (lf 123156577386580) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14430052551) (lf 138003206029334) (lf 14430052551) (lf 14430052551)) (node (lf 140203907735787) (lf 8560172037099036901396) (lf 140203907735787) (lf 140203907735787)) (lf 810737553727979550))) (node (node (node (lf 11074084997) (lf 131954818703432) (lf 11074084997) (lf 11074084997)) (node (lf 8707709976289488437388) (lf 8265105215404137693238) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 135804250415303) (lf 1130534361507938372) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072827) (lf 972885283463266352) (lf 2072827) (lf 2072827))) (node (node (lf 112711552966797) (lf 1080963976596471836) (lf 112711552966797) (lf 112711552966797)) (node (lf 1098981675319574676) (lf 891797947497889800) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1892515) (lf 1130538762775740532) (lf 1892515) (lf 1892515)) (lf 3490079)) (node (node (lf 100615985488007) (lf 94569274966060) (lf 100615985488007) (lf 100615985488007)) (node (lf 8523358271) (lf 138003205963790) (lf 8523358271) (lf 8523358271)) (node (lf 15638241481) (lf 1153018271025725452) (lf 15638241481) (lf 15638241481)) (lf 3482023)) (node (node (lf 8412526040113556504708) (lf 9371756731943835041836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 1130512369127571492) (lf 57729796874249) (lf 57729796874249)) (node (lf 141303419363561) (lf 9076590800270807924758) (lf 141303419363561) (lf 141303419363561)) (lf 105564391891008))) (node (node (node (lf 2617434119) (lf 138546787287107) (lf 2617434119) (lf 2617434119)) (node (lf 8781505959783715651750) (lf 1144019866924777536) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1827019) (lf 1130534361642156102) (lf 1827019) (lf 1827019)) (node (lf 1720444884563640382) (lf 972886384317087812) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11745222795) (lf 963856087936303132) (lf 11745222795) (lf 11745222795)) (node (lf 1107989974220161174) (lf 140747891343368) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6778560549) (lf 8559964864919107715080) (lf 6778560549) (lf 6778560549)) (lf 3457327)) (node (node (lf 1302683) (lf 98967321477172) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 1130494775867523092) (lf 17114325151) (lf 17114325151)) (node (lf 68726792478765) (lf 747675608838094862) (lf 68726792478765) (lf 68726792478765)) (lf 3408255)) (node (node (lf 6715398561535624495238) (lf 1080987067414741036) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679563) (lf 891803996086911014) (lf 1679563) (lf 1679563)) (node (lf 16577880275) (lf 1044953870872936470) (lf 16577880275) (lf 16577880275)) (lf 819749701120606252)))) (node (node (node (node (lf 77978150488493595035746308) (lf 98966985932852) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 8264961099116549947444) (lf 3154485291) (lf 3154485291)) (node (lf 13624729743) (lf 891809493645049904) (lf 13624729743) (lf 13624729743)) (node (lf 13798700558169410289718) (lf 1062939679261327396) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 13490266249) (lf 92369446404124) (lf 13490266249) (lf 13490266249)) (node (lf 11879686313) (lf 131955757334612) (lf 11879686313) (lf 11879686313)) (node (lf 1843423) (lf 17181925456) (lf 1843423) (lf 1843423)) (node (lf 17249050817) (lf 118760544010310) (lf 17249050817) (lf 17249050817))) (node (node (lf 12013723795) (lf 1080962877219045406) (lf 12013723795) (lf 12013723795)) (node (lf 2056383) (lf 118757658820620) (lf 2056383) (lf 2056383)) (node (lf 7986798663) (lf 118756383260680) (lf 7986798663) (lf 7986798663)) (lf 3227975)) (node (node (lf 1843393) (lf 963880282695057480) (lf 1843393) (lf 1843393)) (node (lf 97926681115941660810297348) (lf 738675561106538518) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127590573) (lf 7305586274501646270484) (lf 139104127590573) (lf 139104127590573)) (lf 107212853379100))) (node (node (node (lf 1089541) (lf 105564055699520) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 9371954894725486215220) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430134419) (lf 140754334122032) (lf 14430134419) (lf 14430134419)) (node (lf 17249001705) (lf 1153029267886997542) (lf 17249001705) (lf 17249001705))) (node (node (lf 10537246859) (lf 6715425576528734748700) (lf 10537246859) (lf 10537246859)) (node (lf 16308920467) (lf 1130481580922486792) (lf 16308920467) (lf 16308920467)) (node (lf 827427) (lf 140754334580840) (lf 827427) (lf 827427)) (node (lf 3227913) (lf 1108015258624950352) (lf 3227913) (lf 3227913))) (node (node (lf 810733704834072708) (lf 131951999221790) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 16980123837) (lf 738675560569667598) (lf 16980123837) (lf 16980123837)) (node (lf 197919140266084) (lf 972855594232954892) (lf 197919140266084) (lf 197919140266084)) (lf 3211625)) (node (node (lf 125905692598437) (lf 1135030262674980960) (lf 125905692598437) (lf 125905692598437)) (node (lf 14430036103) (lf 1130533258909286422) (lf 14430036103) (lf 14430036103)) (node (lf 17114734831) (lf 8560181044298291658772) (lf 17114734831) (lf 17114734831)) (lf 918841536971112478))) (node (node (node (lf 13221601413) (lf 963882483530252364) (lf 13221601413) (lf 13221601413)) (node (lf 61026184060943) (lf 9371954895824997842998) (lf 61026184060943) (lf 61026184060943)) (node (lf 118211661586583) (lf 1130538759554515012) (lf 118211661586583) (lf 118211661586583)) (node (lf 2072701) (lf 118759067615280) (lf 2072701) (lf 2072701))) (node (node (lf 9961448981879698046982) (lf 8265006121918684200988) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1499191) (lf 118757658787848) (lf 1499191) (lf 1499191)) (node (lf 1990851) (lf 972855593964519432) (lf 1990851) (lf 1990851)) (lf 3309861)) (node (node (lf 819742003734659206) (lf 1144008874627416108) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228243487) (lf 1130533258372415502) (lf 4228243487) (lf 4228243487)) (node (lf 132506789159081) (lf 8707754992490189996044) (lf 132506789159081) (lf 132506789159081)) (lf 3228023)) (node (node (lf 10847144912193109418018) (lf 8265006130714777223212) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128107668906183) (lf 1130531060825522212) (lf 128107668906183) (lf 128107668906183)) (node (lf 132507057856689) (lf 8560172038198548529174) (lf 132507057856689) (lf 132507057856689)) (lf 112163273637964))) (node (node (node (lf 10134560903) (lf 131956429316192) (lf 10134560903) (lf 10134560903)) (node (lf 8781505959233624260750) (lf 9298167925027583557696) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 2056403) (lf 1130538759688732742) (lf 2056403) (lf 2056403)) (node (lf 141304358953199) (lf 1044942872669454404) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 9597722761) (lf 1080981568782778396) (lf 9597722761) (lf 9597722761)) (node (lf 4362526773) (lf 698139315498287116) (lf 4362526773) (lf 4362526773)) (node (lf 15638241445) (lf 972867688592605192) (lf 15638241445) (lf 15638241445)) (lf 3277113)) (node (node (lf 10537312397) (lf 1144013272673927220) (lf 10537312397) (lf 10537312397)) (node (lf 12953575601) (lf 891797948303196180) (lf 12953575601) (lf 12953575601)) (node (lf 13429720636300764741676) (lf 972874286065123342) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 711654507528044572)) (node (node (lf 97318121824421) (lf 1080962878292787246) (lf 97318121824421) (lf 97318121824421)) (node (lf 1663115) (lf 118758397141030) (lf 1663115) (lf 1663115)) (node (lf 68727329415253) (lf 9076861016248450646038) (lf 68727329415253) (lf 68727329415253)) (lf 918828892922937388)))) (node (node (node (node (lf 1335429) (lf 131953476263988) (lf 1335429) (lf 1335429)) (node (lf 11745452171) (lf 7527172400960118521908) (lf 11745452171) (lf 11745452171)) (node (lf 16040648847) (lf 118759068229680) (lf 16040648847) (lf 16040648847)) (node (lf 17114783975) (lf 140748494864420) (lf 17114783975) (lf 17114783975))) (node (node (lf 9597722763) (lf 6420241642551826022428) (lf 9597722763) (lf 9597722763)) (node (lf 12953460905) (lf 138554572243028) (lf 12953460905) (lf 12953460905)) (node (lf 14967038111) (lf 138004548747372) (lf 14967038111) (lf 14967038111)) (node (lf 17248952545) (lf 1062968272603676742) (lf 17248952545) (lf 17248952545))) (node (node (lf 1946329107) (lf 8264961087021922041886) (lf 1946329107) (lf 1946329107)) (node (lf 1400987) (lf 1062934733606715404) (lf 1400987) (lf 1400987)) (node (lf 16577798375) (lf 140746615816200) (lf 16577798375) (lf 16577798375)) (lf 3244369)) (node (node (lf 1351843) (lf 1144024267790205000) (lf 1351843) (lf 1351843)) (node (lf 918844288368394372) (lf 792718756635082774) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9298240007368016167084) (lf 1153003977911222292) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 1008892084880957468))) (node (node (node (lf 4630585349) (lf 131954281570368) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577765) (lf 8265006136212335362102) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531287650685190164) (lf 138001863278660) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 17248985305) (lf 140748629082150) (lf 17248985305) (lf 17248985305))) (node (node (lf 11610988677) (lf 810733700471226396) (lf 11610988677) (lf 11610988677)) (node (lf 7852171301) (lf 1130485978969063432) (lf 7852171301) (lf 7852171301)) (node (lf 1892581) (lf 1130537662727225452) (lf 1892581) (lf 1892581)) (node (lf 3244301) (lf 140753059381352) (lf 3244301) (lf 3244301))) (node (node (lf 3691241495) (lf 1080987066475216926) (lf 3691241495) (lf 3691241495)) (node (lf 12684992669) (lf 1130500273023090702) (lf 12684992669) (lf 12684992669)) (node (lf 197919140249672) (lf 738667310071709708) (lf 197919140249672) (lf 197919140249672)) (lf 3342697)) (node (node (lf 99517413499013) (lf 6641611587432091074604) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259987013) (lf 1130538756467507222) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040943791) (lf 1062968269248233492) (lf 16040943791) (lf 16040943791)) (lf 963877533244899358))) (node (node (node (lf 1105927) (lf 1135019269370642508) (lf 1105927) (lf 1105927)) (node (lf 91277957943850287122169894) (lf 918839882737614912) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8191327264458147414166) (lf 138001997496390) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224719085) (lf 1044953872617766960) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 11745222795) (lf 7527172387765978988572) (lf 11745222795) (lf 11745222795)) (node (lf 7986405399) (lf 1062934733338279944) (lf 7986405399) (lf 7986405399)) (node (lf 7315726437) (lf 972858892499451912) (lf 7315726437) (lf 7315726437)) (lf 3227943)) (node (node (lf 963870386419851398) (lf 918829992770109486) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953575599) (lf 1130538755930636302) (lf 12953575599) (lf 12953575599)) (node (lf 7449976939) (lf 1044953870201847820) (lf 7449976939) (lf 7449976939)) (lf 3449251)) (node (node (lf 96218610196615) (lf 1080973873275011116) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502109321) (lf 1130537657895387172) (lf 119310502109321) (lf 119310502109321)) (node (lf 1085498367919587504) (lf 891795194960723990) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 16107503651))) (node (node (node (lf 11208351879) (lf 756691609286066204) (lf 11208351879) (lf 11208351879)) (node (lf 167130062790702) (lf 1080976074177347656) (lf 167130062790702) (lf 167130062790702)) (node (lf 1126021966727823514) (lf 16846094416) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 9445881521099733975230) (lf 1062968272469459012) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 11879440521) (lf 1135039057962696732) (lf 11879440521) (lf 11879440521)) (node (lf 171528109342772) (lf 738675560435449868) (lf 171528109342772) (lf 171528109342772)) (node (lf 16443547845) (lf 972874285662470152) (lf 16443547845) (lf 16443547845)) (lf 3522875)) (node (node (lf 157234323775510) (lf 963870387090407478) (lf 157234323775510) (lf 157234323775510)) (node (lf 1153027620231151792) (lf 118757658886164) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 132507057873101) (lf 972886380693209102) (lf 132507057873101) (lf 132507057873101)) (lf 774708756574732316)) (node (node (lf 128104984289447) (lf 7896026214343152943150) (lf 128104984289447) (lf 128104984289447)) (node (lf 59928820162573) (lf 1062940781927301158) (lf 59928820162573) (lf 59928820162573)) (node (lf 13724904574675183108148) (lf 1153012775078117412) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 810743601377476654)))) (node (node (node (node (lf 1335431) (lf 900827140072210486) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 918833285667848244) (lf 1417261) (lf 1417261)) (node (lf 130855441318030) (lf 1062946279485440048) (lf 130855441318030) (lf 130855441318030)) (node (lf 16577781943) (lf 9076861023945032040484) (lf 16577781943) (lf 16577781943))) (node (node (lf 1155085) (lf 7527046286976412385308) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497320616) (lf 9371954913417183887446) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1843297) (lf 138005219836022) (lf 1843297) (lf 1843297)) (node (lf 3187075) (lf 127557845188688) (lf 3187075) (lf 3187075))) (node (node (lf 5704687637) (lf 8265006123018195828766) (lf 5704687637) (lf 5704687637)) (node (lf 4362575917) (lf 1098963530625744908) (lf 4362575917) (lf 4362575917)) (node (lf 16040911047) (lf 1108004264716713992) (lf 16040911047) (lf 16040911047)) (lf 3490135)) (node (node (lf 1351717) (lf 131955086917708) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 891797948437413910) (lf 1630279) (lf 1630279)) (node (lf 9298240007367613317292) (lf 1153018271562596372) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 1134996726765027356))) (node (node (node (lf 4630683653) (lf 918844288233209928) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488486564) (lf 1080976072969388086) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 188024407908374) (lf 1130531062973005892) (lf 188024407908374) (lf 188024407908374)) (node (lf 140753999134936) (lf 1153049059096592422) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 13758734477) (lf 9297969746852769595420) (lf 13758734477) (lf 13758734477)) (node (lf 103915996881045) (lf 792718755695558664) (lf 103915996881045) (lf 103915996881045)) (node (lf 1876131) (lf 1099009161364930670) (lf 1876131) (lf 1876131)) (node (lf 3424537) (lf 9076861061328427384936) (lf 3424537) (lf 3424537))) (node (node (lf 47832447049751) (lf 810742502201393196) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564735) (lf 1130512367651176462) (lf 1564735) (lf 1564735)) (node (lf 15638257865) (lf 1153012773467504652) (lf 15638257865) (lf 15638257865)) (lf 3162479)) (node (node (lf 6641602578041397330052) (lf 810742496564248620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 57729259986953) (lf 792723704772952100) (lf 57729259986953) (lf 57729259986953)) (node (lf 9372026984762366017710) (lf 738672807629848598) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 107213927809068))) (node (node (node (lf 4764803079) (lf 123151745450051) (lf 4764803079) (lf 4764803079)) (node (lf 131404458762415) (lf 963875879145603136) (lf 131404458762415) (lf 131404458762415)) (node (lf 14564384969) (lf 1130531063107223622) (lf 14564384969) (lf 14564384969)) (node (lf 1153060609606975676) (lf 9076861030542101807152) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 11745353871) (lf 918820091528314908) (lf 11745353871) (lf 11745353871)) (node (lf 105015642742935) (lf 1098963530357309448) (lf 105015642742935) (lf 105015642742935)) (node (lf 7315693637) (lf 7231799291609604079624) (lf 7315693637) (lf 7315693637)) (lf 3375405)) (node (node (lf 188425) (lf 819754099502661684) (lf 188425) (lf 188425)) (node (lf 12819292319) (lf 1130485979774369812) (lf 12819292319) (lf 12819292319)) (node (lf 16040943819) (lf 1153051256375050252) (lf 16040943819) (lf 16040943819)) (lf 3391869)) (node (node (lf 100617059360903) (lf 9298077842039919706156) (lf 100617059360903) (lf 100617059360903)) (node (lf 972888033719779464) (lf 792724804284579878) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1990771) (lf 118757322784790) (lf 1990771) (lf 1990771)) (lf 139649252352126))) (node (node (node (lf 13356032135) (lf 711654508668895260) (lf 13356032135) (lf 13356032135)) (node (lf 11879702701) (lf 1135039060915486792) (lf 11879702701) (lf 11879702701)) (node (lf 794653) (lf 138004547862608) (lf 794653) (lf 794653)) (node (lf 141304359002337) (lf 140751985475652) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1450125) (lf 963862689837924382) (lf 1450125) (lf 1450125)) (node (lf 1564861) (lf 792718755963994124) (lf 1564861) (lf 1564861)) (node (lf 1892455) (lf 8560172030501967134728) (lf 1892455) (lf 1892455)) (lf 3473729)) (node (node (lf 8191210140077751713934) (lf 900825489865244736) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1630403) (lf 1062934734143586324) (lf 1630403) (lf 1630403)) (node (lf 130307900154029) (lf 1071975468100337678) (lf 130307900154029) (lf 130307900154029)) (lf 819744752848519196)) (node (node (lf 128104447385737) (lf 7527172397661583638574) (lf 128104447385737) (lf 128104447385737)) (node (lf 112713566560397) (lf 1098969578946330662) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980549861) (lf 1153018272636338212) (lf 16980549861) (lf 16980549861)) (lf 900827139535339566))))) (node (node (node (node (node (lf 286725) (lf 819754099167117364) (lf 286725) (lf 286725)) (node (lf 1044928033423917192) (lf 9371954891426951331886) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1062962225558880396) (lf 140754334040102) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023543) (lf 8707755005684329529380) (lf 2023543) (lf 2023543))) (node (node (lf 11342520453) (lf 810740302372831260) (lf 11342520453) (lf 11342520453)) (node (lf 12953460911) (lf 9298167931624653324364) (lf 12953460911) (lf 12953460911)) (node (lf 630813) (lf 135250333057104) (lf 630813) (lf 630813)) (node (lf 141304358904001) (lf 9076861041537218084932) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10134659219) (lf 8264925058224903012382) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 1130512367516958732) (lf 1564851) (lf 1564851)) (node (lf 7986864231) (lf 972886380290555912) (lf 7986864231) (lf 7986864231)) (lf 3293509)) (node (node (lf 1843359) (lf 1144019869743693888) (lf 1843359) (lf 1843359)) (node (lf 97926681115943860034904130) (lf 1130537656821645332) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 139104396091565) (lf 6124994653782087483412) (lf 139104396091565) (lf 139104396091565)) (lf 918841536836894748))) (node (node (node (lf 1335443) (lf 131954483052598) (lf 1335443) (lf 1335443)) (node (lf 59926672416781) (lf 9298122882434240004148) (lf 59926672416781) (lf 59926672416781)) (node (lf 184724396580940) (lf 1107982275759226928) (lf 184724396580940) (lf 184724396580940)) (node (lf 17249001717) (lf 9076590809066900946982) (lf 17249001717) (lf 17249001717))) (node (node (lf 9887797112474035109892) (lf 6641611578635998052380) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 16308936883) (lf 698134917183275016) (lf 16308936883) (lf 16308936883)) (node (lf 140752589668568) (lf 1130534363923857512) (lf 140752589668568) (lf 140752589668568)) (node (lf 3449251) (lf 1062977062656868432) (lf 3449251) (lf 3449251))) (node (node (lf 85771907383428) (lf 7896125284738862252062) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953559221) (lf 698139315632504846) (lf 12953559221) (lf 12953559221)) (node (lf 9076870068535266164902) (lf 9076861008551869251592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3195235)) (node (node (lf 88255274414894044026257412) (lf 16107503700) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 15503794375) (lf 1044920335768289302) (lf 15503794375) (lf 15503794375)) (node (lf 16175194347) (lf 1153029266679037972) (lf 16175194347) (lf 16175194347)) (lf 819744752982736926))) (node (node (node (lf 13221568645) (lf 1144024269602144328) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 1080981570527608886) (lf 1433647) (lf 1433647)) (node (lf 119311441649815) (lf 1098986071620747332) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089211) (lf 1153029268558086192) (lf 2089211) (lf 2089211))) (node (node (lf 7527046286980775231620) (lf 9371765730346996776988) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1098977826827436180) (lf 1130512367248523272) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1990891) (lf 140754334679156) (lf 1990891) (lf 1990891)) (lf 3178789)) (node (node (lf 118208171532423) (lf 963864889532268588) (lf 118208171532423) (lf 118208171532423)) (node (lf 4228309039) (lf 1044920335231418382) (lf 4228309039) (lf 4228309039)) (node (lf 15638241449) (lf 972885281047347212) (lf 15638241449) (lf 15638241449)) (lf 3195253)) (node (node (lf 1368103) (lf 7084369473998944649260) (lf 1368103) (lf 1368103)) (node (lf 119310502125765) (lf 118758262923300) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507192074417) (lf 7305793441184017317910) (lf 132507192074417) (lf 132507192074417)) (lf 109964250382408))) (node (node (node (lf 4764917767) (lf 138551552344148) (lf 4764917767) (lf 4764917767)) (node (lf 8781442908838841073806) (lf 1080981571198697536) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 2056415) (lf 1098987171132375110) (lf 2056415) (lf 2056415)) (node (lf 210015244697662) (lf 8560181070686570725444) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 96217938911367) (lf 1008892084881096732) (lf 96217938911367) (lf 96217938911367)) (node (lf 1107986125593821334) (lf 140754333794312) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15906709733) (lf 8707538817509052563464) (lf 15906709733) (lf 15906709733)) (lf 3178801)) (node (node (lf 1269907) (lf 1008905283852566580) (lf 1269907) (lf 1269907)) (node (lf 9371810785588483047582) (lf 792718756500865044) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 68726792233005) (lf 972868788506902542) (lf 68726792233005) (lf 68726792233005)) (lf 3506559)) (node (node (lf 8486285992611741450374) (lf 9298167914032467279916) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15772262603) (lf 1130512369261789222) (lf 15772262603) (lf 15772262603)) (node (lf 16309182643) (lf 1062968269382451222) (lf 16309182643) (lf 16309182643)) (lf 864785697394393132)))) (node (node (node (node (lf 1106053) (lf 963877534721294388) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 864790090139303988) (lf 11745468587) (lf 11745468587)) (node (lf 16040681615) (lf 1130512369932877872) (lf 16040681615) (lf 16040681615)) (node (lf 17114783987) (lf 1071946878650286116) (lf 17114783987) (lf 17114783987))) (node (node (lf 900812293645844612) (lf 963862689703706652) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 132503030833321) (lf 1135024762163740756) (lf 132503030833321) (lf 132503030833321)) (node (lf 17114603743) (lf 127557845606504) (lf 17114603743) (lf 17114603743)) (node (lf 141304224686305) (lf 1044943972181082182) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 14161207443) (lf 9297969747952281223198) (lf 14161207443) (lf 14161207443)) (node (lf 1466539) (lf 138003205947404) (lf 1466539) (lf 1466539)) (node (lf 7986798631) (lf 1044909887320621064) (lf 7986798631) (lf 7986798631)) (lf 3293511)) (node (node (lf 123158188507292) (lf 1008916278968844360) (lf 123158188507292) (lf 123158188507292)) (node (lf 97926681115943859833552900) (lf 1130493676490096662) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307497500845) (lf 675621313334919188) (lf 130307497500845) (lf 130307497500845)) (lf 963859940924637212))) (node (node (node (lf 872488965) (lf 105558753960000) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 1135039059573309492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309182611) (lf 891820488761327684) (lf 16309182611) (lf 16309182611)) (node (lf 17249001689) (lf 972886382303821862) (lf 17249001689) (lf 17249001689))) (node (node (lf 11610988683) (lf 7084360458003596869660) (lf 11610988683) (lf 11610988683)) (node (lf 1482805) (lf 698139315229851656) (lf 1482805) (lf 1482805)) (node (lf 843843) (lf 1071986464089030764) (lf 843843) (lf 843843)) (node (lf 3293449) (lf 140753326932048) (lf 3293449) (lf 3293449))) (node (node (lf 98966516703364) (lf 1134993975838146590) (lf 98966516703364) (lf 98966516703364)) (node (lf 12685058221) (lf 747682759824424974) (lf 12685058221) (lf 12685058221)) (node (lf 1621353597059760200) (lf 5534689831825006821388) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3228009)) (node (node (lf 99517145063557) (lf 1144037461929738336) (lf 99517145063557) (lf 99517145063557)) (node (lf 8486466154191170060422) (lf 1071941933532561430) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 140203907735727) (lf 118757188567060) (lf 140203907735727) (lf 140203907735727)) (lf 86867056287774))) (node (node (node (lf 11074183301) (lf 1008918479804039244) (lf 11074183301) (lf 11074183301)) (node (lf 25841409253391) (lf 7527172407557188288576) (lf 25841409253391) (lf 25841409253391)) (node (lf 122609976533143) (lf 140750642962500) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566573) (lf 1044931877553176624) (lf 8389566573) (lf 8389566573))) (node (node (lf 1215988393071165446) (lf 1080969474154692636) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 3691405335) (lf 138003205914632) (lf 3691405335) (lf 3691405335)) (node (lf 1990819) (lf 7231790284410349322248) (lf 1990819) (lf 1990819)) (lf 3326245)) (node (node (lf 963857191810515078) (lf 810743601713020974) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8523341871) (lf 1071941932995690510) (lf 8523341871) (lf 8523341871)) (node (lf 15638012073) (lf 118756651696140) (lf 15638012073) (lf 15638012073)) (lf 3252619)) (node (node (lf 10847144907794593103878) (lf 1080969475228434476) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119310502125705) (lf 1062939682415673380) (lf 119310502125705) (lf 119310502125705)) (node (lf 141303419347121) (lf 8707745990788493377558) (lf 141303419347121) (lf 141303419347121)) (lf 13087604820))) (node (node (node (lf 11208302727) (lf 1135030259721961539) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 9371954901322555981888) (lf 1450033) (lf 1450033)) (node (lf 1728667) (lf 140750777180230) (lf 1728667) (lf 1728667)) (node (lf 141304358887615) (lf 1107993268392165444) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1171597) (lf 1080987066340999196) (lf 1171597) (lf 1171597)) (node (lf 450613) (lf 1130484879725854732) (lf 450613) (lf 450613)) (node (lf 16443613413) (lf 7305658325498614562824) (lf 16443613413) (lf 16443613413)) (lf 3359035)) (node (node (lf 103914386137229) (lf 864791195288076342) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559295) (lf 1130512368053829652) (lf 17248559295) (lf 17248559295)) (node (lf 13429788191944845393964) (lf 1153018271159943182) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 878288799225069596)) (node (node (lf 92919941079177) (lf 9297969756748374245422) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 138003206160422) (lf 1679437) (lf 1679437)) (node (lf 68727329415221) (lf 1153051257046138902) (lf 68727329415221) (lf 68727329415221)) (lf 918841537910636588)))) (node (node (node (node (lf 1597573) (lf 1144013272338382900) (lf 1597573) (lf 1597573)) (node (lf 15772016811) (lf 1080973873811882036) (lf 15772016811) (lf 15772016811)) (node (lf 16040845455) (lf 138003206242352) (lf 16040845455) (lf 16040845455)) (node (lf 17114783959) (lf 1044953871812460580) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476770955) (lf 6641602571436743295004) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607913) (lf 1144052852273938516) (lf 132504104607913) (lf 132504104607913)) (node (lf 2089183) (lf 130856380489838) (lf 2089183) (lf 2089183)) (node (lf 17248952513) (lf 140751985492038) (lf 17248952513) (lf 17248952513))) (node (node (lf 46731190509587) (lf 1080963976730689566) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056363) (lf 1130533258238197772) (lf 2056363) (lf 2056363)) (node (lf 15638257863) (lf 1044953869933412360) (lf 15638257863) (lf 15638257863)) (lf 3293521)) (node (node (lf 1368227) (lf 112161461010508) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 1130500273559961622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855504637150434525356) (lf 738671708118220820) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 1008913529384468508))) (node (node (node (lf 2483134469) (lf 131954483134528) (lf 2483134469) (lf 2483134469)) (node (lf 130304812916909) (lf 1080969475899523126) (lf 130304812916909) (lf 130304812916909)) (node (lf 1761367) (lf 118760410406980) (lf 1761367) (lf 1761367)) (node (lf 16443580633) (lf 1044953871946678310) (lf 16443580633) (lf 16443580633))) (node (node (lf 13758472325) (lf 7896017197248293535772) (lf 13758472325) (lf 13758472325)) (node (lf 7852171285) (lf 738675560167014408) (lf 7852171285) (lf 7852171285)) (node (lf 1925349) (lf 1108015261108060268) (lf 1925349) (lf 1925349)) (node (lf 3293453) (lf 1108015265201700972) (lf 3293453) (lf 3293453))) (node (node (lf 5838725143) (lf 9298167906335885885470) (lf 5838725143) (lf 5838725143)) (node (lf 16980091053) (lf 882790748645785614) (lf 16980091053) (lf 16980091053)) (node (lf 16175145191) (lf 972867688861040652) (lf 16175145191) (lf 16175145191)) (lf 3195245)) (node (node (lf 125906229502117) (lf 7527055302971760164908) (lf 125906229502117) (lf 125906229502117)) (node (lf 40136939708425) (lf 140754333909014) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114718439) (lf 140751985082388) (lf 17114718439) (lf 17114718439)) (lf 1135014319085289502))) (node (node (node (lf 1006706695) (lf 1144026468625399884) (lf 1006706695) (lf 1006706695)) (node (lf 91277957943850287122169870) (lf 8265060184905422045248) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9076798002144061571222) (lf 118760544624710) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 141304224653501) (lf 1062968271127281712) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1171595) (lf 900805693018800156) (lf 1171595) (lf 1171595)) (node (lf 65424633258007) (lf 1130533257969762312) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852597349) (lf 8559955857719852957704) (lf 7852597349) (lf 7852597349)) (lf 3260711)) (node (node (lf 7896026205551422750854) (lf 963865989043896366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953575583) (lf 140747891392526) (lf 12953575583) (lf 12953575583)) (node (lf 16040960235) (lf 1062968268711362572) (lf 16040960235) (lf 16040960235)) (lf 3187075)) (node (node (lf 100616656707719) (lf 9371846803936382615596) (lf 100616656707719) (lf 100616656707719)) (node (lf 128106595131529) (lf 1130538757407031332) (lf 128106595131529) (lf 128106595131529)) (node (lf 1153054011731837104) (lf 972886381230080022) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 16107503779))) (node (node (node (lf 13355835527) (lf 6641539521041959993372) (lf 13355835527) (lf 13355835527)) (node (lf 167130062790700) (lf 1008916274136907848) (lf 167130062790700) (lf 167130062790700)) (node (lf 794709) (lf 127553751547984) (lf 794709) (lf 794709)) (node (lf 9445881521099197104318) (lf 1071975471724216388) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1450127) (lf 1144046257217454108) (lf 1450127) (lf 1450127)) (node (lf 516147) (lf 1130493675819008012) (lf 516147) (lf 516147)) (node (lf 16443547813) (lf 7305793433487435923464) (lf 16443547813) (lf 16443547813)) (lf 3350935)) (node (node (lf 157234323775502) (lf 1008906383364194358) (lf 157234323775502) (lf 157234323775502)) (node (lf 565315) (lf 138003206012948) (lf 565315) (lf 565315)) (node (lf 132507057873069) (lf 118756785913870) (lf 132507057873069) (lf 132507057873069)) (lf 783715955829489692)) (node (node (lf 128104447402121) (lf 8264961095818015064110) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315497029) (lf 1130533259983028262) (lf 7315497029) (lf 7315497029)) (node (lf 16980549875) (lf 7305703376888051138596) (lf 16980549875) (lf 16980549875)) (lf 819750800632234030)))) (node (node (node (node (lf 1597575) (lf 100066497560630) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 1008905279020630068) (lf 24741897609229) (lf 24741897609229)) (node (lf 130856783528078) (lf 1130533260654116912) (lf 130856783528078) (lf 130856783528078)) (node (lf 16577650871) (lf 1153051257985663012) (lf 16577650871) (lf 16577650871))) (node (node (lf 24740957888523) (lf 774704903452196892) (lf 24740957888523) (lf 24740957888523)) (node (lf 1466419) (lf 1135039061855010902) (lf 1466419) (lf 1466419)) (node (lf 23623114832) (lf 17181925592) (lf 23623114832) (lf 23623114832)) (node (lf 3195139) (lf 129756868477008) (lf 3195139) (lf 3195139))) (node (node (lf 46732801187861) (lf 1080969474288910366) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575901) (lf 1130537656284774412) (lf 4362575901) (lf 4362575901)) (node (lf 16040911015) (lf 140751984984072) (lf 16040911015) (lf 16040911015)) (lf 3318163)) (node (node (lf 10773132750418740527108) (lf 1135019267558703180) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687899719) (lf 1130512368188047382) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999)) (lf 1135014318951071772))) (node (node (node (lf 4630814725) (lf 109964249694280) (lf 4630814725) (lf 4630814725)) (node (lf 8707655931444491223180) (lf 963870381587464246) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311441748167) (lf 1062957274601717828) (lf 119311441748167) (lf 119311441748167)) (node (lf 135256306680024) (lf 9076861025044543668262) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 95118293049477) (lf 9371756723147742019612) (lf 95118293049477) (lf 95118293049477)) (node (lf 134702322458773) (lf 1130500272620437512) (lf 134702322458773) (lf 134702322458773)) (node (lf 1925351) (lf 1130537662861443182) (lf 1925351) (lf 1925351)) (node (lf 3359007) (lf 9076870070726705397868) (lf 3359007) (lf 3359007))) (node (node (lf 100615985488019) (lf 819749701456150572) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592311) (lf 85221681266702) (lf 4362592311) (lf 4362592311)) (node (lf 15638257833) (lf 7305703363693911605260) (lf 15638257833) (lf 15638257833)) (lf 3244399)) (node (node (lf 8412526040113757855906) (lf 8264952087519248678956) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57729796874309) (lf 1130500274499485732) (lf 57729796874309) (lf 57729796874309)) (node (lf 132507192107241) (lf 6494001593950499291158) (lf 132507192107241) (lf 132507192107241)) (lf 95668787241006))) (node (node (node (lf 1543626759) (lf 123158389325908) (lf 1543626759) (lf 1543626759)) (node (lf 131403519221903) (lf 1008911876090396736) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101272265) (lf 1062958374113345606) (lf 15101272265) (lf 15101272265)) (node (lf 1153060609606910140) (lf 1153052358302613552) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 1302671) (lf 7896125283639350624284) (lf 1302671) (lf 1302671)) (node (lf 135801968320663) (lf 1130537656016338952) (lf 135801968320663) (lf 135801968320663)) (node (lf 7315693605) (lf 7305586267904576503816) (lf 7315693605) (lf 7315693605)) (lf 3391789)) (node (node (lf 172041) (lf 864790095776448564) (lf 172041) (lf 172041)) (node (lf 17114325175) (lf 738675560972320788) (lf 17114325175) (lf 17114325175)) (node (lf 9224444023324234301610) (lf 1153052355886694412) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3416479)) (node (node (lf 127005875364007) (lf 131952938745900) (lf 127005875364007) (lf 127005875364007)) (node (lf 1044945627757707400) (lf 1130500274633703462) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986913395) (lf 1044917583902015510) (lf 7986913395) (lf 7986913395)) (lf 783720904101576748))) (node (node (node (lf 1122313) (lf 7895918118056491204636) (lf 1122313) (lf 1122313)) (node (lf 132503030849709) (lf 1008918473160163404) (lf 132503030849709) (lf 132503030849709)) (node (lf 696397) (lf 130852286480464) (lf 696397) (lf 696397)) (node (lf 141304359002305) (lf 8707908145663846449220) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1450121) (lf 1008898686111711262) (lf 1450121) (lf 1450121)) (node (lf 1548467) (lf 1130500272888872972) (lf 1548467) (lf 1548467)) (node (lf 7449944167) (lf 8707745983091911983112) (lf 7449944167) (lf 7449944167)) (lf 3547567)) (node (node (lf 1302685) (lf 918839888374759488) (lf 1302685) (lf 1302685)) (node (lf 1663171) (lf 1130533258775068692) (lf 1663171) (lf 1663171)) (node (lf 139104396091621) (lf 140751985033230) (lf 139104396091621) (lf 139104396091621)) (lf 864780749122306076)) (node (node (lf 128104984289417) (lf 131953072963630) (lf 128104984289417) (lf 128104984289417)) (node (lf 130305886822541) (lf 1130537658029604902) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549813) (lf 882795692287361060) (lf 16980549813) (lf 16980549813)) (lf 918829992434565166))))) (node (node (node (node (node (lf 90119) (lf 864790095440904244) (lf 90119) (lf 90119)) (node (lf 1044931881915957384) (lf 7379517383576880857140) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 129756131000460) (lf 882802294390292528) (lf 129756131000460) (lf 129756131000460)) (node (lf 65428660084791) (lf 118758262308900) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 13490004101) (lf 864783497901375516) (lf 13490004101) (lf 13490004101)) (node (lf 132504104607919) (lf 1135039061183922252) (lf 132504104607919) (lf 132504104607919)) (node (lf 1024029) (lf 138005219033168) (lf 1024029) (lf 1024029)) (node (lf 17249050865) (lf 1153051260133146692) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013707411) (lf 7379508364282998194206) (lf 12013707411) (lf 12013707411)) (node (lf 1564843) (lf 85221547048972) (lf 1564843) (lf 1564843)) (node (lf 7449927751) (lf 8560181037701221892104) (lf 7449927751) (lf 7449927751)) (lf 3342661)) (node (node (lf 1581213) (lf 918844286421270600) (lf 1581213) (lf 1581213)) (node (lf 97926090784102505085681668) (lf 1130538756333289492) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 132507057627309) (lf 6493929535256949604372) (lf 132507057627309) (lf 132507057627309)) (lf 89620667334684))) (node (node (node (lf 1597587) (lf 1144014371850010678) (lf 1597587) (lf 1597587)) (node (lf 33538124849165) (lf 1080987067951611956) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513262256791060552) (lf 1130538758212337712) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 16577896681) (lf 1153018272770555942) (lf 16577896681) (lf 16577896681))) (node (node (lf 9887797121270128132100) (lf 7084333436405832597532) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 12282388627) (lf 1130480481410842632) (lf 12282388627) (lf 12282388627)) (node (lf 843877) (lf 1130537662458789992) (lf 843877) (lf 843877)) (node (lf 3178761) (lf 1108013059601662032) (lf 3178761) (lf 3178761))) (node (node (lf 98966516703378) (lf 8265060166213724373022) (lf 98966516703378) (lf 98966516703378)) (node (lf 12953559213) (lf 698140415144149006) (lf 12953559213) (lf 12953559213)) (node (lf 1908841) (lf 1153051256106614792) (lf 1908841) (lf 1908841)) (lf 3342691)) (node (node (lf 99517413531813) (lf 138549740404820) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023060679) (lf 1130531059885998102) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203907735783) (lf 891794095449096212) (lf 140203907735783) (lf 140203907735783)) (lf 878301993499017246))) (node (node (node (lf 10000375941) (lf 112155823800387) (lf 10000375941) (lf 10000375941)) (node (lf 26941189316623) (lf 1080987068085829686) (lf 26941189316623) (lf 26941189316623)) (node (lf 135804250415255) (lf 1130537660042870852) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056435) (lf 972886382974910512) (lf 2056435) (lf 2056435))) (node (node (lf 1171471) (lf 7379562406379015110684) (lf 1171471) (lf 1171471)) (node (lf 9002857884217955877012) (lf 85221278613512) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1925315) (lf 140754334695542) (lf 1925315) (lf 1925315)) (lf 3195173)) (node (node (lf 118209782210711) (lf 1008900885806055468) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309023) (lf 1130531059349127182) (lf 4228309023) (lf 4228309023)) (node (lf 16175145161) (lf 1153029266142167052) (lf 16175145161) (lf 16175145161)) (lf 3162487)) (node (node (lf 30239724199943) (lf 819749695819005996) (lf 30239724199943) (lf 30239724199943)) (node (lf 128106595147973) (lf 138003206144036) (lf 128106595147973) (lf 128106595147973)) (node (lf 141303419363505) (lf 882787995705966614) (lf 141303419363505) (lf 141303419363505)) (lf 112161460944931))) (node (node (node (lf 4765048839) (lf 131956429054048) (lf 4765048839) (lf 4765048839)) (node (lf 8781505959783715651726) (lf 9298122889031309770816) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1826971) (lf 1130537660177088582) (lf 1826971) (lf 1826971)) (node (lf 210015244632126) (lf 1153030369411907652) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 11745222791) (lf 131951865004060) (lf 11745222791) (lf 11745222791)) (node (lf 1107989974220062870) (lf 698136016963354636) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16443580645) (lf 1153003977105915912) (lf 16443580645) (lf 16443580645)) (lf 3211569)) (node (node (lf 1269899) (lf 131953476304948) (lf 1269899) (lf 1269899)) (node (lf 1581121) (lf 882790749048438804) (lf 1581121) (lf 1581121)) (node (lf 13429788191944845590604) (lf 1153012773601722382) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3539327)) (node (node (lf 8486322021408760414342) (lf 9371954890327439704108) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13758980235) (lf 91269867634726) (lf 13758980235) (lf 13758980235)) (node (lf 9224480056519836713138) (lf 140751985098774) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 900814494413422636)))) (node (node (node (node (lf 1138821) (lf 1008905279020490804) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 8265006135112823734324) (lf 11611234443) (lf 11611234443)) (node (lf 16040845511) (lf 96767425773616) (lf 16040845511) (lf 16040845511)) (node (lf 16577880279) (lf 1098968476817162276) (lf 16577880279) (lf 16577880279))) (node (node (lf 1138699) (lf 1008898685977493532) (lf 1138699) (lf 1138699)) (node (lf 132504104607917) (lf 131956428505172) (lf 132504104607917) (lf 132504104607917)) (node (lf 1827031) (lf 138004280311912) (lf 1827031) (lf 1827031)) (node (lf 141304224686273) (lf 140750776565830) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 7748434236364146507923) (lf 7084369466302363254814) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466523) (lf 1044920335097200652) (lf 1466523) (lf 1466523)) (node (lf 6912794663) (lf 1062924286098538504) (lf 6912794663) (lf 6912794663)) (lf 3342663)) (node (node (lf 303139) (lf 131954818482248) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 747682760361295894) (lf 112713432342661) (lf 112713432342661)) (node (lf 139104127393965) (lf 972859992816402452) (lf 139104127393965) (lf 139104127393965)) (lf 963856087936163868))) (node (node (node (lf 1409359877) (lf 1008911876090257472) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577771) (lf 9372080995515052818484) (lf 130304007577771) (lf 130304007577771)) (node (lf 1089988771729391762) (lf 1130512371275055172) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577798361) (lf 118758396526630) (lf 16577798361) (lf 16577798361))) (node (node (lf 13758472331) (lf 7379508363183486566428) (lf 13758472331) (lf 13758472331)) (node (lf 7852171315) (lf 1130484879457419272) (lf 7852171315) (lf 7852171315)) (node (lf 942187) (lf 1130534364192292972) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 140753461166160) (lf 3326217) (lf 3326217))) (node (node (lf 1237015) (lf 8265105202209998159902) (lf 1237015) (lf 1237015)) (node (lf 12685058205) (lf 1130494775464869902) (lf 12685058205) (lf 12685058205)) (node (lf 1621353597059760200) (lf 972859992279531532) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3260777)) (node (node (lf 125906229469349) (lf 138554572603516) (lf 125906229469349) (lf 125906229469349)) (node (lf 1646665) (lf 1130534358420930582) (lf 1646665) (lf 1646665)) (node (lf 16175194287) (lf 1044916484390387732) (lf 16175194287) (lf 16175194287)) (lf 107212987596830))) (node (node (node (lf 13221666949) (lf 131955086876748) (lf 13221666949) (lf 13221666949)) (node (lf 34637770711055) (lf 900825484228100160) (lf 34637770711055) (lf 34637770711055)) (node (lf 135804116066455) (lf 140754334285892) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329366077) (lf 1062946276331094064) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1215997189164187654) (lf 9298023790048298139676) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 3691307031) (lf 1044920334828765192) (lf 3691307031) (lf 3691307031)) (node (lf 8929278100447367282850) (lf 7305577260705321746440) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3162407)) (node (node (lf 963870386419851410) (lf 819750800967778350) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341855) (lf 1130534357884059662) (lf 8523341855) (lf 8523341855)) (node (lf 8855486620552901755048) (lf 1062926485121794060) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277175)) (node (node (lf 10847144912192639614982) (lf 7527172396562072010796) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128106595147913) (lf 1130533259848810532) (lf 128106595147913) (lf 128106595147913)) (node (lf 141303419314353) (lf 9076680872263355498518) (lf 141303419314353) (lf 141303419314353)) (lf 117659019796566))) (node (node (node (lf 13355786375) (lf 1135030264486920288) (lf 13355786375) (lf 13355786375)) (node (lf 35737416622125) (lf 1135039060378615872) (lf 35737416622125) (lf 35737416622125)) (node (lf 2056395) (lf 140754334302278) (lf 2056395) (lf 2056395)) (node (lf 9445881521099734106334) (lf 140750642348100) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11879440525) (lf 9298167905236374257692) (lf 11879440525) (lf 11879440525)) (node (lf 532535) (lf 698140415009931276) (lf 532535) (lf 532535)) (node (lf 15906676933) (lf 972868788104249352) (lf 15906676933) (lf 15906676933)) (lf 3391803)) (node (node (lf 846763051944411276) (lf 900819992307105846) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 17248559293) (lf 85222083919892) (lf 17248559293) (lf 17248559293)) (node (lf 13429788191944442740780) (lf 972885281181564942) (lf 13429788191944442740780) (lf 13429788191944442740780)) (lf 92369916755996)) (node (node (lf 128104447402149) (lf 7379517380278345973806) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928820162629) (lf 1044926383417786406) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727329169461) (lf 747687703466000420) (lf 68727329169461) (lf 68727329169461)) (lf 94568939421740)))) (node (node (node (node (lf 1138823) (lf 864791194952532022) (lf 1138823) (lf 1138823)) (node (lf 15771984011) (lf 9298059832039456702516) (lf 15771984011) (lf 15771984011)) (node (lf 130856783528134) (lf 1044931880975925296) (lf 130856783528134) (lf 130856783528134)) (node (lf 17114783927) (lf 1062968270321975332) (lf 17114783927) (lf 17114783927))) (node (node (lf 11476787339) (lf 7084324429206577840156) (lf 11476787339) (lf 11476787339)) (node (lf 16174686377) (lf 1080987070233313366) (lf 16174686377) (lf 16174686377)) (node (lf 1826975) (lf 138004682965102) (lf 1826975) (lf 1826975)) (node (lf 9482770506746634698944) (lf 1153049061244076102) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 3557007381) (lf 9371765731446508404766) (lf 3557007381) (lf 3557007381)) (node (lf 2056347) (lf 1071941932861472780) (lf 2056347) (lf 2056347)) (node (lf 15638257831) (lf 1062968268442927112) (lf 15638257831) (lf 15638257831)) (lf 3391829)) (node (node (lf 1400995) (lf 963882481718313036) (lf 1400995) (lf 1400995)) (node (lf 1026930679425286276) (lf 882790749182656534) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9298240007368015970476) (lf 972874286467776532) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 131952335355932))) (node (node (node (lf 4630618117) (lf 1135012670153392192) (lf 4630618117) (lf 4630618117)) (node (lf 130303739076749) (lf 7896125297933001785398) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426780905495) (lf 138003206406212) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248887001) (lf 1071975469710950438) (lf 17248887001) (lf 17248887001))) (node (node (lf 11611119757) (lf 8264952078723155656732) (lf 11611119757) (lf 11611119757)) (node (lf 64324987297813) (lf 747682759421771784) (lf 64324987297813) (lf 64324987297813)) (node (lf 1990885) (lf 1130538762238869612) (lf 1990885) (lf 1990885)) (node (lf 3162383) (lf 140753462034542) (lf 3162383) (lf 3162383))) (node (node (lf 5838921751) (lf 9371954882630858309662) (lf 5838921751) (lf 5838921751)) (node (lf 16980091037) (lf 1130511268139532302) (lf 16980091037) (lf 16980091037)) (node (lf 132506789404873) (lf 1153011673955860492) (lf 132506789404873) (lf 132506789404873)) (lf 3244397)) (node (node (lf 125905692565637) (lf 7379508371979579588652) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729796874311) (lf 747687708499165220) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040911023) (lf 1153049057888632852) (lf 16040911023) (lf 16040911023)) (lf 94569274638371))) (node (node (node (lf 1543577607) (lf 117653516222531) (lf 1543577607) (lf 1543577607)) (node (lf 97318524477583) (lf 9298077853035035983936) (lf 97318524477583) (lf 97318524477583)) (node (lf 9076798001593970114710) (lf 138003206422598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606975724) (lf 1071975470382039088) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11745222791) (lf 8265042150715703230492) (lf 11745222791) (lf 11745222791)) (node (lf 65424633159703) (lf 1071941932593037320) (lf 65424633159703) (lf 65424633159703)) (node (lf 7047258181) (lf 1153002877594271752) (lf 7047258181) (lf 7047258181)) (lf 3309863)) (node (node (lf 1543675913) (lf 1008901985317683246) (lf 1543675913) (lf 1543675913)) (node (lf 17114341567) (lf 140754333843470) (lf 17114341567) (lf 17114341567)) (node (lf 15906726091) (lf 8707908114877520871436) (lf 15906726091) (lf 15906726091)) (lf 3219847)) (node (node (lf 127005875314855) (lf 918828887621337132) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107668906121) (lf 140748495478820) (lf 128107668906121) (lf 128107668906121)) (node (lf 1153054011731804336) (lf 8560181045397803286550) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 16107724968))) (node (node (node (lf 11208417415) (lf 6715326497336932417564) (lf 11208417415) (lf 11208417415)) (node (lf 97318524526761) (lf 1135017065582329928) (lf 97318524526761) (lf 97318524526761)) (node (lf 794701) (lf 138004279394384) (lf 794701) (lf 794701)) (node (lf 17249067261) (lf 1098997069488488516) (lf 17249067261) (lf 17249067261))) (node (node (lf 1155209) (lf 819747501761806366) (lf 1155209) (lf 1155209)) (node (lf 417835) (lf 747682759690207244) (lf 417835) (lf 417835)) (node (lf 15369543845) (lf 882780299124572168) (lf 15369543845) (lf 15369543845)) (lf 3375425)) (node (node (lf 10671546511) (lf 131953610522678) (lf 10671546511) (lf 10671546511)) (node (lf 581699) (lf 1044920335634071572) (lf 581699) (lf 581699)) (node (lf 139104127639757) (lf 1071934784022380558) (lf 139104127639757) (lf 139104127639757)) (lf 878297595318222876)) (node (node (lf 97318121808009) (lf 1080963977804431406) (lf 97318121808009) (lf 97318121808009)) (node (lf 59928551661581) (lf 1071947981182058534) (lf 59928551661581) (lf 59928551661581)) (node (lf 16443662517) (lf 792723699739787300) (lf 16443662517) (lf 16443662517)) (lf 878301994572759086)))) (node (node (node (node (lf 1204363) (lf 963877534855512118) (lf 1204363) (lf 1204363)) (node (lf 59926403964965) (lf 131953475616820) (lf 59926403964965) (lf 59926403964965)) (node (lf 130856783495310) (lf 1071953478740197424) (lf 130856783495310) (lf 130856783495310)) (node (lf 140204310421687) (lf 1153052357497307172) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 42333143932939) (lf 8264916049926136627228) (lf 42333143932939) (lf 42333143932939)) (node (lf 3691421747) (lf 1135039062526099552) (lf 3691421747) (lf 3691421747)) (node (lf 15101321433) (lf 1062977065811017832) (lf 15101321433) (lf 15101321433)) (node (lf 3219847) (lf 134154915053648) (lf 3219847) (lf 3219847))) (node (node (lf 99516339626131) (lf 9298023791147809767454) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389140541) (lf 1107970729880502284) (lf 8389140541) (lf 8389140541)) (node (lf 16577781959) (lf 8707908112678497615880) (lf 16577781959) (lf 16577781959)) (lf 3375457)) (node (node (lf 10773348927599370608674) (lf 1144026466813460556) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12027736542807803314182) (lf 85222218137622) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 69826438291503) (lf 882786896194338836) (lf 69826438291503) (lf 69826438291503)) (lf 1144003926019784732))) (node (node (node (lf 9463472261) (lf 963880284506996808) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488486540) (lf 131953609834550) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119311441748119) (lf 1130533261996294212) (lf 119311441748119) (lf 119311441748119)) (node (lf 140753999036632) (lf 1153051258119880742) (lf 140753999036632) (lf 140753999036632))) (node (node (lf 112710479093893) (lf 7084369465202851627036) (lf 112710479093893) (lf 112710479093893)) (node (lf 846776247694688404) (lf 882790748243132424) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1990887) (lf 1130538762373087342) (lf 1990887) (lf 1990887)) (node (lf 3408159) (lf 9076897092324469669996) (lf 3408159) (lf 3408159))) (node (node (lf 118208171532435) (lf 900814494748966956) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362592303) (lf 137998239399950) (lf 4362592303) (lf 4362592303)) (node (lf 16175145189) (lf 792710505600253964) (lf 16175145189) (lf 16175145189)) (lf 3285391)) (node (node (lf 8412490009117514285188) (lf 1080962878158569516) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 882795697320525860) (lf 44535120437257) (lf 44535120437257)) (node (lf 141303419363565) (lf 7231871356900223533078) (lf 141303419363565) (lf 141303419363565)) (lf 98967322124340))) (node (node (node (lf 2617368583) (lf 16106815555) (lf 2617368583) (lf 2617368583)) (node (lf 131403384938639) (lf 131954280923200) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159866687688) (lf 1130533262130511942) (lf 123159866687688) (lf 123159866687688)) (node (lf 1139548161054703804) (lf 1153056756349190192) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1433743) (lf 8265060165114212745244) (lf 1433743) (lf 1433743)) (node (lf 855784546461073558) (lf 1107970729612066824) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7852564549) (lf 675614716265152520) (lf 7852564549) (lf 7852564549)) (lf 3457325)) (node (node (lf 153933104447496) (lf 900818892795478068) (lf 153933104447496) (lf 153933104447496)) (node (lf 12819226783) (lf 1130493676355878932) (lf 12819226783) (lf 12819226783)) (node (lf 1941613) (lf 972859992413749262) (lf 1941613) (lf 1941613)) (lf 3359103)) (node (node (lf 127005338427527) (lf 1135001672419541036) (lf 127005338427527) (lf 127005338427527)) (node (lf 1044953874296258696) (lf 882796796832153638) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16577896691) (lf 1062931982679932950) (lf 16577896691) (lf 16577896691)) (lf 878297596391964716))) (node (node (node (lf 1188989884648439812) (lf 1080950782456741916) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 106114751783081) (lf 131955086229580) (lf 106114751783081) (lf 106114751783081)) (node (lf 1024085) (lf 138004682096720) (lf 1024085) (lf 1024085)) (node (lf 17249067249) (lf 9076843027138708570180) (lf 17249067249) (lf 17249067249))) (node (node (lf 96766553849992) (lf 7379472335485979164702) (lf 96766553849992) (lf 96766553849992)) (node (lf 1548459) (lf 882790748511567884) (lf 1548459) (lf 1548459)) (node (lf 7986815079) (lf 9076680864566774104072) (lf 7986815079) (lf 7986815079)) (lf 3178821)) (node (node (lf 12953313437) (lf 105564391243840) (lf 12953313437) (lf 12953313437)) (node (lf 1728707) (lf 1071941933398343700) (lf 1728707) (lf 1728707)) (node (lf 132507057823949) (lf 9076861011850404134926) (lf 132507057823949) (lf 132507057823949)) (lf 864776894858919964)) (node (node (lf 792726454291169416) (lf 1135002771931168814) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 129756131049668) (lf 1107976778201088038) (lf 129756131049668) (lf 129756131049668)) (node (lf 16443547829) (lf 972885282657959972) (lf 16443547829) (lf 16443547829)) (lf 918841538044854318))))) (node (node (node (node (node (lf 548871) (lf 900818892459933748) (lf 548871) (lf 548871)) (node (lf 1044931881915941000) (lf 819754093865517108) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16040681671) (lf 1130511270421233712) (lf 16040681671) (lf 16040681671)) (node (lf 69826975031351) (lf 1044925280483409956) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 110512261111941) (lf 918826693429919772) (lf 110512261111941) (lf 110512261111941)) (node (lf 16174686383) (lf 1008923970718318676) (lf 16174686383) (lf 16174686383)) (node (lf 15101321431) (lf 17181139024) (lf 15101321431) (lf 15101321431)) (node (lf 17249050849) (lf 1153052359644790852) (lf 17249050849) (lf 17249050849))) (node (node (lf 14161191059) (lf 8264952079822667284510) (lf 14161191059) (lf 14161191059)) (node (lf 1564827) (lf 137998105182220) (lf 1564827) (lf 1564827)) (node (lf 7449927719) (lf 1153030365385375752) (lf 7449927719) (lf 7449927719)) (lf 3162439)) (node (node (lf 1843357) (lf 109962437754952) (lf 1843357) (lf 1843357)) (node (lf 97926681079912863791333380) (lf 140754333892628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127590605) (lf 7231799298206673846292) (lf 139104127590605) (lf 139104127590605)) (lf 85767544659996))) (node (node (node (lf 7158066364012550996100) (lf 900827140743299136) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403915789) (lf 9298167918430513791028) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309215443) (lf 140749300785200) (lf 16309215443) (lf 16309215443)) (node (lf 16577896665) (lf 972885282792177702) (lf 16577896665) (lf 16577896665))) (node (node (lf 9887797121271134789642) (lf 783712102706954268) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 16308953267) (lf 698136016694919176) (lf 16308953267) (lf 16308953267)) (node (lf 876645) (lf 1130538761970434152) (lf 876645) (lf 876645)) (node (lf 3211529) (lf 140753058463824) (lf 3211529) (lf 3211529))) (node (node (lf 98966046916740) (lf 1008893184392724510) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953559197) (lf 1130485979371716622) (lf 12953559197) (lf 12953559197)) (node (lf 1621353597059760200) (lf 1153052355618258952) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3178857)) (node (node (lf 95119098552453) (lf 131956429095008) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503909063) (lf 1062934734277804054) (lf 15503909063) (lf 15503909063)) (node (lf 16175194343) (lf 972886381095862292) (lf 16175194343) (lf 16175194343)) (lf 900827138461597726))) (node (node (node (lf 11074117765) (lf 112163272949836) (lf 11074117765) (lf 11074117765)) (node (lf 61026184060967) (lf 9298167919530025418806) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804116164807) (lf 1107993270875504708) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056427) (lf 8707755012281399296048) (lf 2056427) (lf 2056427))) (node (node (lf 25840603750407) (lf 864776895999770652) (lf 25840603750407) (lf 25840603750407)) (node (lf 1098981675319459988) (lf 137997836746760) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1925283) (lf 972854494452875272) (lf 1925283) (lf 1925283)) (lf 3227941)) (node (node (lf 118209782145159) (lf 131952939434028) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341879) (lf 1062934733740933134) (lf 8523341879) (lf 8523341879)) (node (lf 16175145129) (lf 972886380558991372) (lf 16175145129) (lf 16175145129)) (lf 3211639)) (node (node (lf 10846928735012479320070) (lf 8264961094718503436332) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 110514274869385) (lf 1044925283906158628) (lf 110514274869385) (lf 110514274869385)) (node (lf 141303419347177) (lf 972885281718435862) (lf 141303419347177) (lf 141303419347177)) (lf 112161461657676))) (node (node (node (lf 9597689991) (lf 131956428505155) (lf 9597689991) (lf 9597689991)) (node (lf 8781505959783715618958) (lf 1080987068756918336) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1728715) (lf 1107994370387132486) (lf 1728715) (lf 1728715)) (node (lf 1720444884563640382) (lf 118760409792580) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 11745353871) (lf 1134992876326518812) (lf 11745353871) (lf 11745353871)) (node (lf 9076653868811560468630) (lf 1130481581190922252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15638241477) (lf 738665111048454152) (lf 15638241477) (lf 15638241477)) (lf 3244337)) (node (node (lf 1286173) (lf 1135006073419169844) (lf 1286173) (lf 1286173)) (node (lf 1441187619047702576) (lf 1130511268542185492) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 13429788191944845590572) (lf 792711605111881742) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 734173611149213724)) (node (node (lf 8486322024707295297670) (lf 8264952088618760306734) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1925323) (lf 137999850012710) (lf 1925323) (lf 1925323)) (node (lf 2007157) (lf 1153049058022850582) (lf 2007157) (lf 2007157)) (lf 900827139401121836)))) (node (node (node (node (lf 1204357) (lf 1008913530995081268) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 9298023803242437673012) (lf 15772000427) (lf 15772000427)) (node (lf 14966907023) (lf 138000521101360) (lf 14966907023) (lf 14966907023)) (node (lf 16577880247) (lf 1107975676206120996) (lf 16577880247) (lf 16577880247))) (node (node (lf 1006739467) (lf 131952670900252) (lf 1006739467) (lf 1006739467)) (node (lf 16174686381) (lf 1135030259721961556) (lf 16174686381) (lf 16174686381)) (node (lf 17114587351) (lf 129756868862060) (lf 17114587351) (lf 17114587351)) (node (lf 141304224555201) (lf 1044953874094161990) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1220629) (lf 7527091324072197799966) (lf 1220629) (lf 1220629)) (node (lf 2056371) (lf 1130531059214909452) (lf 2056371) (lf 2056371)) (node (lf 16040927463) (lf 1107960283043332104) (lf 16040927463) (lf 16040927463)) (lf 3178833)) (node (node (lf 319523) (lf 1135017068535447624) (lf 319523) (lf 319523)) (node (lf 1026932878649893058) (lf 1130494776001740822) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 9298240007368016167116) (lf 8559964871516177481748) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 1008895937198424092))) (node (node (node (lf 2483101701) (lf 1008913531800387648) (lf 2483101701) (lf 2483101701)) (node (lf 97318390243469) (lf 864791189650931766) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327135043605) (lf 107762542051396) (lf 64327135043605) (lf 64327135043605)) (node (lf 17248985321) (lf 1071947978161913894) (lf 17248985321) (lf 17248985321))) (node (node (lf 10537246853) (lf 7527082315773431414812) (lf 10537246853) (lf 10537246853)) (node (lf 3557072917) (lf 698140414741495816) (lf 3557072917) (lf 3557072917)) (node (lf 106994141370981130044981282) (lf 1099008061853302892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 1062977069904658536) (lf 3195149) (lf 3195149))) (node (node (lf 2080563219) (lf 1080981568916996126) (lf 2080563219) (lf 2080563219)) (node (lf 16980091061) (lf 792718756098211854) (lf 16980091061) (lf 16980091061)) (node (lf 197919140266056) (lf 7305649320498383061004) (lf 197919140266056) (lf 197919140266056)) (lf 3309929)) (node (node (lf 125905424130181) (lf 1144052855092527228) (lf 125905424130181) (lf 125905424130181)) (node (lf 44535120453701) (lf 1130537656955863062) (lf 44535120453701) (lf 44535120453701)) (node (lf 17114718443) (lf 140747421122580) (lf 17114718443) (lf 17114718443)) (lf 963859941058854942))) (node (node (node (lf 13221798021) (lf 131955087138892) (lf 13221798021) (lf 13221798021)) (node (lf 61026049777679) (lf 8265042170506912530496) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798002144061571270) (lf 108862053679174) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1711436585663037500) (lf 1071953475720052784) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10671480971) (lf 9371810766343270563868) (lf 10671480971) (lf 10671480971)) (node (lf 7986405415) (lf 1130531058946473992) (lf 7986405415) (lf 7986405415)) (node (lf 1876069) (lf 666607517010395144) (lf 1876069) (lf 1876069)) (lf 3211559)) (node (node (lf 963870385950048390) (lf 900815594260594734) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12953575607) (lf 1107970730014720014) (lf 12953575607) (lf 12953575607)) (node (lf 1925227) (lf 140746884251660) (lf 1925227) (lf 1925227)) (lf 3342711)) (node (node (lf 100617059377319) (lf 900814489111822380) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906181) (lf 1071946881670430756) (lf 128107668906181) (lf 128107668906181)) (node (lf 1153054011731837160) (lf 1153029266813255702) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 123156577935456))) (node (node (node (lf 10134610055) (lf 138554572562556) (lf 10134610055) (lf 10134610055)) (node (lf 167129056133164) (lf 918844280784126024) (lf 167129056133164) (lf 167129056133164)) (node (lf 1663131) (lf 14496784464) (lf 1663131) (lf 1663131)) (node (lf 9445881521099734106302) (lf 1044953873959944260) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1171593) (lf 9371954881531346681884) (lf 1171593) (lf 1171593)) (node (lf 532533) (lf 1130485979237498892) (lf 532533) (lf 532533)) (node (lf 15906676901) (lf 1153012773199069192) (lf 15906676901) (lf 15906676901)) (lf 3473723)) (node (node (lf 1302559) (lf 918834390816620598) (lf 1302559) (lf 1302559)) (node (lf 17248559281) (lf 137998642053140) (lf 17248559281) (lf 17248559281)) (node (lf 139104396091627) (lf 1153029266276384782) (lf 139104396091627) (lf 139104396091627)) (lf 107213659275292)) (node (node (lf 97318121824393) (lf 7527091332868290822190) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388872717) (lf 1130531060959739942) (lf 44535388872717) (lf 44535388872717)) (node (lf 13724936101522781798452) (lf 972868789983297572) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 131952939393068)))) (node (node (node (node (lf 1204359) (lf 900819991971561526) (lf 1204359) (lf 1204359)) (node (lf 8633859947400709554314) (lf 9371846808334429126708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 122059348295822) (lf 1130531061630828592) (lf 122059348295822) (lf 122059348295822)) (node (lf 16577781975) (lf 140751985213476) (lf 16577781975) (lf 16577781975))) (node (node (lf 7453250302387237781643) (lf 7379472334386467536924) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16174817457) (lf 9298167937122211463254) (lf 16174817457) (lf 16174817457)) (node (lf 17114587295) (lf 138005085618292) (lf 17114587295) (lf 17114587295)) (node (lf 3162371) (lf 9076861042636729712710) (lf 3162371) (lf 3162371))) (node (node (lf 5704491029) (lf 7896071241543333707806) (lf 5704491029) (lf 5704491029)) (node (lf 9224227824150015983770) (lf 1130534357749841932) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16577847527) (lf 1071975467697684488) (lf 16577847527) (lf 16577847527)) (lf 3424599)) (node (node (lf 1466531) (lf 1008918477992099916) (lf 1466531) (lf 1466531)) (node (lf 1026932878448541828) (lf 1130511268676403222) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9298226494919463764140) (lf 9002803822876323872788) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 131951864864796))) (node (node (node (lf 2483200005) (lf 918844280247222307) (lf 2483200005) (lf 2483200005)) (node (lf 6936768500368374268044) (lf 8265060179407863906358) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 188022327394326) (lf 1044942876092203076) (lf 188022327394326) (lf 188022327394326)) (node (lf 140753999134952) (lf 140751985229862) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 13758603405) (lf 1080962877084827676) (lf 13758603405) (lf 13758603405)) (node (lf 99517816152213) (lf 1130494775062216712) (lf 99517816152213) (lf 99517816152213)) (node (lf 1876163) (lf 140754334613612) (lf 1876163) (lf 1876163)) (node (lf 3244303) (lf 140753864687732) (lf 3244303) (lf 3244303))) (node (node (lf 30238650327059) (lf 783720904437121068) (lf 30238650327059) (lf 30238650327059)) (node (lf 9298023808193998979228) (lf 891797947900542990) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 132506789404841) (lf 972868788372684812) (lf 132506789404841) (lf 132506789404841)) (lf 3309933)) (node (node (lf 125906229436549) (lf 7527082324569524437036) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 1130494776941264932) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718383) (lf 9076861015148939018260) (lf 17114718383) (lf 17114718383)) (lf 94569275613228))) (node (node (node (lf 2617319431) (lf 123156241842260) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221927) (lf 9371864829330008408128) (lf 131403519221927) (lf 131403519221927)) (node (lf 15101272279) (lf 1044943975603830854) (lf 15101272279) (lf 15101272279)) (node (lf 9445872513900345131196) (lf 140751985311792) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1171591) (lf 9298059818845317169180) (lf 1171591) (lf 1171591)) (node (lf 100617327796375) (lf 1130534357481406472) (lf 100617327796375) (lf 100617327796375)) (node (lf 7047258149) (lf 6124994647185017716744) (lf 7047258149) (lf 7047258149)) (lf 3326247)) (node (node (lf 188437) (lf 1144009974139043886) (lf 188437) (lf 188437)) (node (lf 12819292335) (lf 698140415546802196) (lf 12819292335) (lf 12819292335)) (node (lf 15906726059) (lf 9076861010750892507148) (lf 15906726059) (lf 15906726059)) (lf 3375485)) (node (node (lf 127004935774343) (lf 1080976072298299436) (lf 127004935774343) (lf 127004935774343)) (node (lf 1044953874296258756) (lf 140754334023716) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1153054011597586608) (lf 1153030366324899862) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 138549740724348))) (node (node (node (lf 13355901063) (lf 7084261378811794538524) (lf 13355901063) (lf 13355901063)) (node (lf 106114751783085) (lf 9298167929425630068808) (lf 106114751783085) (lf 106114751783085)) (node (lf 1024097) (lf 129752774836304) (lf 1024097) (lf 1024097)) (node (lf 141304359002353) (lf 1108004268743245892) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 11879424137) (lf 918826693564137502) (lf 11879424137) (lf 11879424137)) (node (lf 1414164371881738282) (lf 1130494775330652172) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 9003074085041038983332) (lf 972885280778911752) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408193)) (node (node (lf 14966579351) (lf 1135007172930797622) (lf 14966579351) (lf 14966579351)) (node (lf 1614019) (lf 1130531059751780372) (lf 1614019) (lf 1614019)) (node (lf 139104127639725) (lf 140747018469390) (lf 139104127639725) (lf 139104127639725)) (lf 810737553593761820)) (node (node (lf 128104984289445) (lf 864786791604420654) (lf 128104984289445) (lf 128104984289445)) (node (lf 130305886871749) (lf 1130534359494672422) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104664576181) (lf 972874287541518372) (lf 139104664576181) (lf 139104664576181)) (lf 900815593925050414)))) (node (node (node (node (lf 1335435) (lf 1008913531129298998) (lf 1335435) (lf 1335435)) (node (lf 26941055082509) (lf 1135006070466052148) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978770662473870) (lf 1130534360165761072) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140204310192311) (lf 792724799251415078) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 42334217805837) (lf 1080958479038251036) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282405043) (lf 1144046261780856928) (lf 12282405043) (lf 12282405043)) (node (lf 17248821471) (lf 1130533264412213352) (lf 17248821471) (lf 17248821471)) (node (lf 3293443) (lf 135254426697808) (lf 3293443) (lf 3293443))) (node (node (lf 99516339626117) (lf 9371810767442782191646) (lf 99516339626117) (lf 99516339626117)) (node (lf 4094074925) (lf 1130538755796418572) (lf 4094074925) (lf 4094074925)) (node (lf 16577781927) (lf 9076842994153359736840) (lf 16577781927) (lf 16577781927)) (lf 3514795)) (node (node (lf 10773348923200854310916) (lf 117659019165780) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 137998776270870) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1648378493627318318) (lf 972885281584218132) (lf 1648378493627318318) (lf 1648378493627318318)) (lf 92369916772382))) (node (node (node (lf 10000343173) (lf 131954818441288) (lf 10000343173) (lf 10000343173)) (node (lf 8707709974640019669132) (lf 1135007169977679926) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610110881991) (lf 1071964473856475204) (lf 122610110881991) (lf 122610110881991)) (node (lf 140753864818904) (lf 1153052357631524902) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 112711552835717) (lf 8264961085922410414108) (lf 112711552835717) (lf 112711552835717)) (node (lf 1098981675319574692) (lf 1130511267736879112) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1892547) (lf 140754334629998) (lf 1892547) (lf 1892547)) (node (lf 3440927) (lf 1153056760375722092) (lf 3440927) (lf 3440927))) (node (node (lf 118209782145171) (lf 918828893258481708) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592287) (lf 118757658837006) (lf 4362592287) (lf 4362592287)) (node (lf 132506789388457) (lf 972874285930905612) (lf 132506789388457) (lf 132506789388457)) (lf 3342703)) (node (node (lf 8412526037914533249156) (lf 9297969755648862617644) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 891802896575283236) (lf 57729259970569) (lf 57729259970569)) (node (lf 132507192107185) (lf 7305658333195195957270) (lf 132507192107185) (lf 132507192107185)) (lf 100066833752118))) (node (node (node (lf 4764852231) (lf 138549404860500) (lf 4764852231) (lf 4764852231)) (node (lf 7010555477762724118670) (lf 1135012667535818816) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1827027) (lf 1071965573368102982) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 891820483728162884) (lf 2089087) (lf 2089087))) (node (node (lf 96217938911371) (lf 1080976071224557596) (lf 96217938911371) (lf 96217938911371)) (node (lf 1107989974220161190) (lf 1130538755527983112) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7852564517) (lf 972859992011096072) (lf 7852564517) (lf 7852564517)) (lf 3359023)) (node (node (lf 1286299) (lf 918833291304992820) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 747682760227078164) (lf 17114325167) (lf 17114325167)) (node (lf 68726792478797) (lf 738668409583337486) (lf 68726792478797) (lf 68726792478797)) (lf 3383707)) (node (node (lf 127005875298439) (lf 1080981569856520236) (lf 127005875298439) (lf 127005875298439)) (node (lf 1044953874296242312) (lf 1130511269750145062) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 16443662547) (lf 140747555340310) (lf 16443662547) (lf 16443662547)) (lf 810742495423397932))) (node (node (node (lf 11342520455) (lf 9297870667660967264284) (lf 11342520455) (lf 11342520455)) (node (lf 11879702697) (lf 1135019264605585484) (lf 11879702697) (lf 11879702697)) (node (lf 696349) (lf 134150821412944) (lf 696349) (lf 696349)) (node (lf 17249067233) (lf 1153049061109858372) (lf 17249067233) (lf 17249067233))) (node (node (lf 1204243) (lf 8264916051025648255006) (lf 1204243) (lf 1204243)) (node (lf 1548443) (lf 1130511268005314572) (lf 1548443) (lf 1548443)) (node (lf 7047274567) (lf 1153029265873731592) (lf 7047274567) (lf 7047274567)) (lf 3195205)) (node (node (lf 15100797085) (lf 1008911880922333248) (lf 15100797085) (lf 15100797085)) (node (lf 1613893) (lf 1130534358286712852) (lf 1613893) (lf 1613893)) (node (lf 132507057823917) (lf 1153051256509267982) (lf 132507057823917) (lf 132507057823917)) (lf 900827138327379996)) (node (node (lf 1044931881915957412) (lf 1080987067548958766) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 112713499443340) (lf 1130538757541249062) (lf 112713499443340) (lf 112713499443340)) (node (lf 139104664461493) (lf 891802891542118436) (lf 139104664461493) (lf 139104664461493)) (lf 131953073610798))))))
set_option maxRecDepth 524288 in
private def p29215 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c967b786ac895f1b5c25786f30e493e1603b8f84881f103c238503186f201dc22683aaa05f01341ca474f80ae1d3a816c7550e6540ae1f08470883b07cc04544198832118420e50298086022a813c7530d691cee3a5873aa04b088c26c83f51fe5408e7a4826e9ff3063c7fc5021807e022a39fc6d70de61cfa80cc17502951ade12281cb0da21d2c35b80cd011e40623afc15b1b251bae3af86eb05ed407e6dc901d82b2339a80dc5430999406607a8d30a02f3cec6fd501581f208fa7e6c18f1f99404e24484a2a023138c2a985bb0b25403e2178960a01b0b347e9471983261c62805cf8b01991d3e2858f650bb618243a786d6a013186c1714fc980ca3f247b2500781f637d2802c325046d400e1bb8394a0030e747ffc0cd1f121c227fec46708c2113a7fdc0ef1abd3fe60e582711e933d243664ff7859a07327f6c37700923fb27fac3e108353d960c78f649fe715442b44f858a260de41e48f849fe30dd416a8f9b1fa63efe7df870a9fdf0de42718049078a3fb61fd83929fd70fe42384fc99f921b5a787c3790a220f247874fe98a0a0e727f3c05907393f9630584cc9fc712947a34fdf82b6364c0ba8f729c0f3f7c7034fe1878a15323a7c6f30e9d1c8e3aa8723095d07960c981e48e8b1d4c3a24fdf9c0a18d47084fcf89ce3f3a7eec01d01853f6e0c780571ecb142c7b24fd986e600c41c44fd788660b240a74fcf86ee3f3a7a9c213062d1bfe7a986fe9fab05ac0944fc388863f0a7e7c04d1f9d3f4e0c7850d03993f462848f469f9f0f3c1ca4fcd848a072a7e5c70b1f7e072a7e4c6f30e1a19aa7e3c169008a3ca2786c2571e193e867d086d69d9f002c00d8ece9f8b002c00b81229f8705646dc4fc18016005c7d84fbf8e361b527dec4c30b713ece7d9807c9f7713442964fb98a5a3ede1ce8fb59e6a1c9a7d9c02d1b26040c7ce80291f6305a40914faf848e072a7d6c6ad0de61c341ce4fab86f20f1c79c4fa989e23cea7d3c3771d9d3e9627e85db0c1210cc21a8dff1c0a0de403c852107560eb41e18f9f079637ec3978ce70e36015401886ab00f93e8e16a82c69f431bcc39885289f3f0eb41e1852d09aa37ea7cec02f005634c27cdc509086a0e7a7ccc71b0d553e5e034808a85cb147403683aa85c70b8c18182e4806f063401b4f9580da146421f83aa858f063c1634f9380823e46036808a9f1f036c0a64f8d831e0b3c0e68f4b0a5d3e2e3688f898e961ada7c3c4c9097a3e1622183aa9f07003c00581489f03002c0a542c78a0201840e642c3858e0bec1614f7f869a3df63318f7b9d9205c2788c48d0742113a38cc0790e313bb624985a90cd905461af8eec829b054400b814c8e83185478841b98322011c0dc459987c2105a2cac5990966165236ec7410db93de627f852c9eef13d40e04f7586ae0b727b9c10302953dc625884b30b713dbe37987309edb13b47704f6b8ea61c1c1ce419f831a00cc113819e9e3f040c09347658326079e28f81e68df70d4478f46f18eca0bdc37d86f09ed30ddc27a83968e871d543a14f67832a08340134f4780b23d1a7b2c2cf03993d8e00c84cc8cd714341cec3750739096612c866b0b713d861ba8065073d3d7e14f83169ebb01340914f5b8326146c2664f598e421a927abc10b087a10b27aac489082d1b1603e86c51ea71d543534f518e561b9e3a586e69e9f14ac7a6c1cb1e971c8439347138e361c4a7a4c7530dc51c3e79a870e9e8f0dd41ce8f4580fa1c1c7a1c7530d493d061e083b515853cfe105825e9e7b0abc5c14f3b86ee0f4479cc04307293cde26686450bc211c2327c31d0c9d0e1e1b983869e6b1d4c3834f3388de0ffa798c2cf12d93cbe0c6819e8bbf19142ef4f2d86e613541dd83869e571ac436345df8bbe11c201bc2af09ae00dc0d04f298206048a793c49706c219ca792c643091e187c3384f23868a04c40b84f218a8a175a78fc20b04ee099278ec3550ce53c6e21c86a30d7d196e1f38647092616bc33983050ab504ae32086590cb6177427584cc824b0494007812a8d3b01341c8469b80121a7434d47518c86182c338845f0bc91ae63a886b89e33139c1c74f1789d207b42a64f1589f614ba789c4d7033d3c461ad866e9e1f11041d54f0d832614540f881e29e170a7c16f4f09809a049a783c7530e4d3be60af8ef89e0b040c0a746e98e7a1ba2781c3770322013c01347398ea61ce25a5cb4d169611c2780cefd0e513bfe27a804f07251c0e38d87029dfb1d543624efb8206012c365c2bb024d1a8635086ca812f059404b4ef988e20c040b64ef787c20ffa77ac59b04c93bce0c981e69de3040c0a44eef81ce0992776c643092616dc3394eeb832614840f34ee98e021ac63a586b08e6b1d2c39a4ee78c82196a38fc7550dfd1c6629081e48db71d6c36d47178e3e1c62351c6a30e2d3b96381871b0d9119be321866e800f001c00084d5070e14b4771c6ff0eaa1ca2770c5530b213b7e10582609dbb06540cb83169db7082c11e4ed98c820ccc2c6865c9daf069419582369dab0dec1be84709da70a7c768c20b06560c5a767c4f107293b3636187218ea61b3234cc6990e4212ba370c7410dc11b7e3af86de8eb31d6c3ac4ecb8dea1aee3af86ba9d931d8c360c71f0d811d763af875c9d8f0cac11c4ec5867e05c2761c55b062211c2760c3e70829) (q (ReplayFast.packedGroup 6 0x732835c4d30a593fee01a8ffaa0d313741c44fbfa0863efc1cf5067892a0d640bc50658086418e2738392a0c3023c82fc2450199402e80581c6a0bb0e747da8530a0b70b3480350598326009a82bc42f14dd41562528386a0a707bc0358f868a6314c4252852ea0a313b47d9504f80da3d325e0cbbf178211c2826c69f0da9412e8208708a0930fbc1c3504789c616ec2a650458e0241063768420a07b0fbc4c2503b9dc6405a7a5cf4b202d40d680b84d500721ca438f8388a0630fac210502f80ba40ea814c5010395405e26a852aa01b14641d550078cd63efc78b4ffb87de3cb27f8c63f0bba18f27f6c2ed14113fa67b9817b1e513f7e02f870c8daf1b5c3354fd7873a3ed481a4fd389a614c27e5c4ed07253f0e2a1862d0c6617942664faf88be119c20b4fa586ae0b7a7cdc4e720053e5605480269f170b2431040cd819a3e2c0e54f8d9c020ed4709470d8cd6143412286d78e1a1b5c0e54f8784ae3dde28d81e29ed338041d78dfc9eaf12242cc4f4f8a420eaa7a6c51307553ce62808f8c9e4f14047a74f138a023d32673c50119cd3b0e2828fca8eb70f3c8144755809e3da23a9c6471d851d3e029903a8e9b0b3c3a7474b86f23e5239ec0651fe11c6e1ba8f9a8e23019480642598b8a0962379c18d1e2506760c6819c834706340d1419b831a066a0d0c18d03410e0e1b98382870b0dcc1c2438b86e60e2a0e3c18f038d0e7e1ba839e8397063c0e541c9831e0722356c6f30d591a7e38d869e8e171c6c38546b38e361aca34bc75b0d2d1bbe39e874c8ddb1d2c38846af8eaa1aba004c75300110bde37782f68d2f1bb417b40098d2e002234fc69f00113c9626185909e3b017c7f44f1980ee3e1a78bc0651fa50b961bc82e49e0f06447bb419f89b6067a77fc37d1ead3bb63218eec8cd70194335469d86ee1a72775c6431e39383e1bb8f189c13145478b410d82c604322f2c6450bc9085e0ca82168cdb190c33646718c8619c2339c6430ce5078e0c981e282db057c0b641c1832207020dfc191037d06ee0c881ba837b06440de41e1832607821c8c37707210e5e1bb83968ab7191c2ad46598c82196232bc6410cad1956320865487570de41d5442d86fa10b20bcc16102f11976320865c87270ddc1c9438f86ee0e3a703c51d206138161ad8f249bff190c7934ded80f23baa398c3771dfd1ade185830505bd029e39886b71bfe029c02f8ffa9abf0ddc79c46b78e62357c6f687310d6e14841bc80691f4a0eaa6afc7311abe37b61e58e049abf37b41bc87310d6e01a470385251f5e0b947078e051f8638246af8f07001e4062067c0cf004d3ebe35b8fa588863812783c08b01e207fa704ce070a0201747d08f649b73129c2cf472d8ca61a520e6c501031e04bc0e646b78e62381c6dc86b71c0a03bc6af805b014e37ec70782d11c121cc46dc8e051c0e03bc6af805b014e37ec70784fd1f861d3439e872d0a5109061558167024908ee11d82fd048137d62d685d08d6f36e43988ded01f637d47d78d5f1c0e1cc40308501031e1ada769c0fb03fd383604780cc9c133e947064dfb87960de422082e49a63154c2c746cd89fe1b347838f78814f029c702473389da3fb22b6c3571da5029e39890071f86029c0e18e071bfe13fc7eb83b1202e37ea053ce071bfe13fc3988ded00d63f7c1d683b11c0a37ec021808b03de029c6fa43958e5214a2053c73100860ddc7e18e07072a0e4427683eb1c1214a4394875501ea03bc39986af1a62357c0478223014e12142b6501f81de10627efce051faf3f0c7038fdf1bfd1c1e0c381248daf1bcc36b46cd831e0dd43668707039a3f5c1cf501d8866053a80bce071bda1cc4292826b03fe14a47cf87271b721d4c3668ff69fbf13fc7dc4fc38e62381c26784d5202d3d360c78f15048e3d327d9c3e108013ebe07787309e9f063c1238f4e9f3f010c1e88f969c17154c7604ce79eca04be7a5852c819704bc065475f87c21052398cce71c0e079c1df8dfb06ee38141dc8dff075a1cc40268395096240746dc844320791cc63af8ce68e2b1d6c38a46b586ee40ba0f3ce0519ce3ebc7e181e68d57063c12781ca87130dcc1c441e799ce079c028805500a636e47ef8d5e83cf407c0f38fb319cd079e7d783790d6a37d46738e070d5a1aac379805100ae015402987311bda36e46af852104aa0eac0f38e0f09fa3e7a355cfaf06f21ad46fa8e070d5a1aac379871b0e621b5480f80771c16383c27e8f651f3e37b429083aa9c17381c28e90311f3e13ec2808e0b208237b2821c18f03993fde0c785011fed3ebe7d78dfea083095c0f34fcb831e3fa41278fcaa07f13fc7d64faf99ce016480f8faf0de61ab47d941e780ea064c16d81e69f5f1c347038f9d89fe0e727a1c1690241384607080269b27063c7d746b59c2238146738fc31c220de47a18ce702b2056c6dc8d9300ee040c7b9814f02de0d640ba8d5f00a640fc1d583ad1f8e34c47ce808f00fa1ad4065503f9abe09ac27c851d0a42146416f8ded04ce0a7c122894b05de3fe281ec077075540ee2808fcca073135481bc4fb0a553846673815b1c0a339c6ff81591b72016470383b91b263f1c7ce807d0d5a1bcc39890351c1b38343188e10a06b134c7bc4fb789fe3eda7a1ce0704d6149410346b59e861ad2819cee31ef13dbe3568f6f0a55) (ReplayFast.packedGroup 6 0x412e8258e9707a2348c6be8053222544660248390a22710fc1e88d232226445e03e90b79f3242da889c3d11a4600a40178e1909ea3acc87cc3c32005412e6be90f920963a0a87cc4ff07a2348c1dc90f8a0970f4469180531ede386427f83b90eaa0fac8258ea8a22313c41cb510789ae4172866c6e704dd3dbe27f83b9005e3c3626b8f6e9d7f129c75f8eb91e1a01d485ed0cd1bd13afe6be83d11a463afc88283d11a46014c85e8e19005e01f285ec4a704ae146c1e88d2303d2078c03a90d29d7f129c12b851b07a2348c6be80530d4a3cd475f8e1903d242f275fc3d11a4600bc3538efd21ca3af475986311d7d42f60f180791d2e0ee47ce4ebb89ae13ec85c905c8a5f00ac029807c894f14bc8888de9220e129c6ab8ebb217a3ae427d83d11a46444c028805700b238ec74b8ea920763a0c759911588860f0c7a75113a20e0f4469184a7221a355a888d10707a2348c2538d570056015403e852fa20e3aec85e8eb909f63e64397852ea21f13d40279002a21b00ac03e510b9f3201f2884c02b09f63dbe7b7807ca20f42f475c843f87a24414691443b887e10ec23844a7a17a3ae41e88d23094e44161e08ea8a0fb0fac1c344a7a17a3ae42538e1909ae3aec27d91051ede41f2882c3d11a46014c0758d7ca0fb41f487fc3d100fa348a253d07d07a2348c0758d7d00a601f40758d7d1d7642f475c84fb0d4a3e6487f87390e5e3964253852aa1ff0f446918053008e42f475c8ebb0d4a3e64390872f21fe38ec881c24f205141f675490bd1d7200a41e88d23005e38640188e83005a36dc8818ebd09a641f474b8ebb09f614ac39586ed08420fac39883c31d65440e27a910185760e5c05c81c0a0fb3aec85e8eb909f60f446918059073a3d1c3848029005e00c43768e191d0613d4754907d084143fe75d90bd1d7213ec11781e9037a133c29650fd89f63ee287dc04d1f4d43e60188f46a1e7087c13750af83da42ba207c409081d364e2838d92a1cb0ac487950a187a2348c03e90e51d2e3aa41de8e831d663f3c7c290a0a1cb0f4469183b321c943de1f590f589c20e1a86ec50700564372879c4df034143c62709048a1df14140158f46a1db0a7c17050eb9b6e0f440ad8d22a1d341c435250e782b636da872c15b1d063acc7e78db6a1c70b344b650e180923e6a86fc50700ae437612790db80fa3d640e550d98a0a3d1a86bc3bd1d514356385839ca1a705646f450d180ea42ba866c3d102b2348a865c3c50725432629081e2a16b03e472c50b1876e3aa2851c3b50a5542866f481571b6d418602e9060a0bb00cc10f8f2e87a30f4485e8eb8a05700e415781a08e970184166904287a303ec72c83d11c763acc280874b1d2e417429487270e4240bc8158d7d00c210446f48ebb0886091c0e482c91f1d417675984d509a63a0c7d48ebca057140481781cb1afa091c850474ba1a241721e8ceb3217a3ae43a583cb07a23a5c74184d521951d2e86481eb1c321d2c75982b11d7a3ea474190bd1d723aa41dd85310e521c7c7fd90b48e9742f475c90c903d6386426b902b00d63acc65a8cb321463a0c3a58db721623c2474b869d020e3d3c1f0843f08e11d2e75990c903d6386485e8eb909ae01ac65a8cb3006e3bf4394852909f613fc75d8e970e96403421d840708e14326815806b204236dc86482b3055e3af470c804109e606fa864c06b217a3ae4045804300823a0c8518e18a17b3acc31a8ebea0573acc81590bd0c663ae285eceb320563ea474182ab00d613548518e19008207ac86450a389aa00ec0d08efd0e5214c41dd8ea8a0570aac0358eb31d7a42f470c82c309be43340f98eb9214642c474b8f4f087610fc754902b1d0600ec1dd81a11e0214c2815c2c3196a32cc815869ca16301ac70c90cd03e63ae485890d1876a3aa2858c4ff1ef21ca43938efd1e6a42c2867c03b076206847808f78a1473acc1d683cb07a23a5c7418f790076428c39450cd9d6640841e583d51d2e432c75c50bd9d7a01ac7598cb5196601040f590bd1d72134c864d0c91d2e022c865c4ff1d660eb41e88f791d523a0c39390331e6a355c0748d7d00be0e72864c1eb008201ac1e585210e323e5c0f190c7853e0d5c17050c584863d461378f510a61430e020808aa1830cac76d50bf80d6022a85ec1f9008201ac85750bb89d206f282ec4ff01de35f402f905ca1733bf4394852aa16f1cbc29850b581ea355a859c7050d420682858c1a100020e72857c51509d242b60f281e3037e15b40de50ab89ea06fa854c4f50379429e11781bca14b12347fa50a39dfa0682850c4111d753d2e2808f4aa13f143403282470dad427629080dd03c540ce26a90331ff5426e12e90998a363bca067c103019e3dca7bbc25d1eed40ee81d8ffaa12f0aac09250958be61332849c3eb0b1d421e1a78370894f129c843509189da3ffe1fd83969e3b017c78e82491ffd423e14f82bca11b147c0f1421384261332845c45f08ce106a825d04b07391c3e387839ca11311942378416a10f09242cf50858976163a841c49502f1024e0498216a1033fec1f79044a0ff13fc26a8fb8a0fb0fac1cb4ee989b2023c01a8223014a3ba41c3416f82de41ee24c818aa0f30fb4796507787c20ff283ac4ed072d3fde0308ff69e973d2c81750738e4e41c679a866aa0df1784216506d89aa))) (q (q (ReplayFast.packedGroup 6 0x9a89ed13d07e20fb457e513d960a0fd461750d585fe0c4411e913502c605945888bf121aa009c0c884b91796087c3db913d187644fc62d850d162206445e5821f0f6e00cc25c914307260eb47a3808915a1450e2378400a27f11bc89f8401072544fe1e383c5040144f617f8311047a06445e58b11043e11bc1bf840322761fa286ac2ff062208f489a8b1108de0ddc2018c3b21aa44f45e550d597e20de462d850d06ee30ec01a84b7037a435464e81f915a20ecc7a350d597e20de462d80650a1a0ddc61d83b109aa4354286872f214631da89ac46f02c605940c9802706ee0de425b8403226a2c4461d8c5b006a44fc5e581bd03d607b45688c9d077e450627f8f46a27f0ddc61d913d843e1fac89dc3ef18ed44de1bb8c3b09c2087c01a837918b61ee40f98ad1076644da3f3c37918b60ddc61d83b10de61f9c3dc86c901123e64568913980b201f289ac46f06ee100c899846f06ee100c11087eb226a2bf41f68b04a26b0ddc89a513780b21c2a899c4b706ee44cc11187eb226b0fd41f88c2ea267058c0af8af1037a07ac551815b02462ba2898cb151622134417f8311047a2be40b1830702ca2bd413082470fba088457881911e06009c57e8379160201941d88f268fbb058c0b287dd0fb6009a897c22115e144b6020804b1546056c57450ad8a4201e4856512b8a9208040c88027035e13322b8c5710afa13321bec37d06f21142894c6852135449e3428335223a3b9c2f985fe8ab3191c2ac8470828706540c9825e827b04f40a18026a24b0aec88d5123842209922ffc57b0ade13322fbc5f70bfe1332890c16d21f61012745c0bd02d939a614091209a1739a468583b31d1544860e78262a23f035c1d48418a23b0cd432c4e8385fa0be40e88e82a23713cc0e051138b6e098a133c613091e19c2131c267060a098a882c0dd0b5a0a1c13251018cfa184c77650ff8b020ff2875c1cf21cf1adc13050d788520432869c3a90b3143461948ee6a17b1c6420c50b59c0e3d3c16f50b1869a19921f4c3e9012d428627781bc9f7b12f47de4ef5818a3bd284dc3351dcd425e33e85ab0e8141a6343904f8bf619627f0c3e901a6025a2bfc1d91ee915ce2bf857309993f7e1a086628e2f1c5c21c4e19866638627dfc0b10156009a7d6c289034a07f27bbc29f05813af627690029d67180c09682e29d530ccc34386589d2f1d743324e8381aa097a70cc68b1c313a060d282be9cb30e9c2664e3b80e2009a70cc5831dcd36fe2c280b9047936de1a686631aaf3b240b94d238ac623c2675c6070cc51c5e38b876299af01347e54cb5825a180c17046cb839e097a0ddc4e90375129e25386cb00ca018c66b46cb894e33ac0308cda894f015402b80591b7d104e270905c881713a402081bc87a30f3482742f789ce3f82125c4e509ce3a02051ceb305ee0f4469180a3005200bc0188e191d0613a480140a38496129c05184111d2e0f446918ea9076e1b2c03e424b894e028c2088e9707a2348c75483b70816104c36582f7049632d465986a70d4a3bf479a866b073a38ec252819300e207c40f68e591c32417401781a11aae0abc0488db7008a3b542388107004d3ae628681ca9d670bdc2a5824a8e171b1482e46d9894a072a365c4a701460f443658d2285ef028c25383d11a460bdc365c0590db10bde05184a70db23ae427f83d11a460ee4759802900623a0c0168db70056355c1ce83d11a463ae41dc84ff0e161cbc17b8e1909ea3ae483586ca9d670f446918eb9077213fc7d690fe9afb01c484d42f787a2348c75c82f71d2e1b861dc84ff1af90d0e01786c5220d0bde0518411094d094e28080572052410c14e834304a61b8417b4de98a02135c2954d7d805e3d1a125c0a3094e0f44691824b082242c474b424b894e028c12586d988223a5a125c3d11a46092c6db802d094e028c1208e3b087f14347a3424d885e41a2125c4a70496028c1208e3b049a040c28683d11a46015c051817520323bc421982c91f7d093625380a3048238ec82d8de88497028c03790bc848301c47bb40a3849a092c1e88d231afa014c1208e83006201f435386af21d6059c0b48d57011e028c1f78ea8849b092c1e88d231afa014c1208e83006201f43538efd21d609340258e1909c2425c0d0424d87a2348c87581591e5237a2125c2411d060f4486b8d22848343ac21f8e3b07a2348c6be805304823acc7e78eb91d7a386401790d10457135c017850100a61a9c3528efd0e421bcc0d0874f2052410c14e831f0496093437586d904553af621f8e3b21d6013475982411aae35f427a90f920063a5c1d68fdf21691b2e8808ebc8483428475c90eb009a1b2c7d38ebd09a60f446918d7d011e00ac0299003072213d41f58e1904821a9c868d10500f909061e88d2300561abc77e80a304820682365c43f1c760f4469190a11d7214046be83ad0a5e1a94390805320863e64397843f1c761404875804d059a37a4296810309ae134c70c86cb1d7942868758fcf1d653afe02381bc887f0f4469190d307a2348c75f8e5921a23864017843f1d7235f402990a10d4e3bf40ad8eb31b6e3f3c7418fc709c241746ab50d187a2348c21f8eb9196a32cc0f690bd21a2012c8734fd5808a3f52856c4f5009e42b2825c04b09e60aec0df443f887e0f446918d7d00a6412c7418031222d) (ReplayFast.packedGroup 6 0x14385807b01fa10443198ee998a60edc63749d989b600a41f8913d13b20eb41e2870b00b2313a4ecc3eb1c1d15ae2088c4e8377088c38682ff062208f4237816302ca15ac0dd8ee91e06012c0d5840313b23dac1fa8f489ed7057c44c89b7022a18cc5b849d988de100c17f815f0cba44f44db889913b227542f6811b17013ba603d81fc93830e1c30ec6ff00f906ee111850505fe0c4411e81bb17aa17044a341bb8e1a0bfc188823d08de058c0b28f03009606ec201822305fe0c344e0456b8446141438682ff062208f42378163061a059430e856b1e06012c0dd840313830b0449f862f07ea312a2b5c2410ad51876282870d03da270430e86a908221bb40538bbf07e22c661db842093831c342b5cb29011e088c014861d0d4e1abc05283f50ad526c61fa8ee88e6f1cdc38183868a0b0c4418385051003037413247df81de09923bacb19058a10bc15a89b88ea71d4c027804315651d4e55e8041177917660ad8b688ad72ef42b4c04d02b62d6a282c70d05fe0c4411e8775225e416489b8569156614144008bb48a0b1dd489b85690a0a2acc17f8311047a1c3482c8551225e1764103861d0d4e1aa481686ed014e0fc421184770ad51876014846f08ca11ac30e807d00b201545e08b891f0a2f0a30ec15b02b22d6c5e18b89009a3e145de83b3177d176689889468ad3136c282913705fe0c4411e870d0eea41642a8912f033e1b1c39a856907e22b1428282ff062208f4386877520b2154489784db033e1b1c39a856907e244f4386804d0b3b056c5b64505a26e0bfc188823d0e1a1dd482c912f08ca11bc235875300522bc455184db1e5e1b0c3908f6b0a0a2bd402b8d928a0b154457884db00523cbc77e87290d860634008801305fe0c3489d8b0d0a2a3bcc2ce8afd06e6141434c85d9099a139429f8b19057e0ac44de45058a06141458e8b011e1e2c222cecaf1031a004400982ff061a01342738ae9057a133415785d90fbe26c434c85030b3a2c7430e89c0a27713ec29583bf07722bf45808b09009a445489ccae902aa2bb27b5c2ff062208f47b5894722622bd289bc2ff062208f4386877520b244bc89b8af109b6010c2a8802922723cba89bc46f0e1a010c20182ff062208f43ba90590aa244bc89b84db033e44e63638735227a15a289bc043177a44ce1fa8083127d41668978bcf09b62c540cf86c90e064164021804d15aa44b60ad8b7ca0b32c54014846f02be100c61f83f511320e1c1c5905915aa00fc08b8b7ca0b30ef463d47758e1a0bfc188823d08de058c0af81651e06012c2018775187e2c545be83f50446226449f81ab136704544db477588de05940b18f0308061c34020802905fe0c4411e8775225a088c82c83f509b240944d989d70e6e091c381838722622ad41de8be4a263078c28a85d0a0b3088c55e8f6b17ba078c2908515185630dc02c83b909a244227b5c247126d1dd6025804102ca058c7818029035644b43ba8abd1e93056c5b24801848e141c02b826f1e92072a3f3c44105c11dd6111815f07ea136481289b3113226dc39b82470e060e1c1c5811b16be2aac0f683bf16e91c3617f8311047a11bc0b1830702ca1c343f3819103323c0c8958f6b004e100c1bc90590eea088c8998b1515fa2c0457a913104c2091c586880103f2152455183b30ff11dd61bc846f08060c440af8307162232ac61d8c5b226e09845f882470ffa027c3ba51378a0a00d40f581ed15a232741d990d580b21c9603e8725202d416617f8311047a1f9c0b2816308de3c0c20187eb226e0bfc188823d08de05940b187e71e06100c3f58191004e3dac0cc870d060e44cc130905922711f9e38682ff062208f40b1830702ca43548a1912f0fd61f9c1308193004e0ddc89e8377226f2c4489d8c3a8fcf44bc3f5816302ca1f7489c905919562f2c123803317e2064c01387e7226e327282cc7dd0fd611bc0b1846502ca0fc463d8415048e0de482c8be4a2731f740b1816516222c541238af50326009c1bb913ca25f44e48978b10a273087c1118bcaa26b44d4124824517e944d6237846508d62cac1238b4aa1ab0bfc188823d08de306486a8af88e1b0bfc188823d08de1c3460c8af91ed643562008bb9044e1fac1f88c0c9ed72be460c82ff062208f4237816302ca0644781912b004e100c602837907ea136401a8c091ed620e41c380890e0a2ae435691389ed70ec41d98c1503f22ae2386c2ff062208f42378163060e059489a90d51ed6097c89f81911e0644ac013840306f2452c57a8ae515fa2c0402e870d07620ecc58681f91545452e111914f0fb944fe18382ff062208f489a8f6b04be4354237816302ca452c111913f0fba009c1bb8403229f1fac1fa914d97ba0914599514b95ea2b94578824504421f7289fd0d504460bfc188823d21aa3dac89a87b7097211bc2328401082e1fac89f913ca29311948a2c379082d44ae0b1816522893dae86a82ff062208f489a846f080210440b181652256088c3f5913d07e20ddc7818be5189e009c053850d00ca12e40cf83930d860eb47b5512b82c605948a48af104421fac89e8377004e132c25c84c1098e1edc3f78393011244aa8a4c41116022c140b1816503223c0c0138afd227a0ebc3e4884f107202242a483daa28f3d6403e5145837a064425b80268fd7058c0b287e90fd6)) (q (ReplayFast.packedGroup 6 0x30ba1a1c08722aa45741a1856922ce2cfa2b4c08722aa45741a1837914de058c0b28bc3014e3aec5e784fb20762ef41e1883f0ad2009a75dc08722aa45742b5834294df021c8aa9163005629bc5ea914106871494237846508d62f041a18ebb00ae014c62f8be1166e081c12046e198561b845de4bd580561494237816302ca3c0c1ff83db17aa43568a08c2a97ab00ac5ea8c4f09fe43525eac19102c6057c0b283ef207620e44c288d109fe009c0d5804b142204545b44a6fa2aa021c8b1852508de058c0af816506f22f546378b3f17860644781802718660ffc1ef804b07de29bc5b84b3f86863aec0298c9308222cfa5eac08722aa458c8b38bd504a645ae0ac8b8897ab0274043915522c62f548b4c37902c605940c88f03004e012c63f8b6522cb094c0aa8b949907130c2cb4c7f86f231fc394871f22d23fec0aa8253173931fe81c908118f52f568b383790056058c0b285530b7a14648b286a71f321c7c3978bd5032213bc7819169099a312c7fd9017049a13f463f85dd190545a60b1816503223c0c013804b16da3fec5b25165805614bc03e805504a645928b3c3431d76014c02a8253175645962088b24a2c72c248ac916115e200bc85b915f80fa01548af5161a2b20de40b181650322009c0258ae902aa457e1298aeca2b3058c0b28b0122b213fc02c8f0315fa00c4392515d805645028accaf10dc22c028aad15915aa13ec8aa8abd154640ec562515b88de119420a4f1d811e3c728acc09d15c216f48aa8abd154614942378ac507fe0fbc538856b07b54006047805f200145565518087013a0c440b182ff02ca3c0c11b8ab3043e3aec56a855322aa455e2de8ae0a2ab13b41bb816302ca164c4e887ef22a70e34013515180b20e7a8a7c16302be012c091513d8e5214c25b1c5531eb527566338c6b0c46318a10dc4fd0a59021e4ea8c150436021c5b18ab9078230325b1c043180a0eec606425382c60584221814a810f275460a821b229e00a457c846f02be094c0218041007e30145dc8b63181a0ffc7fd83ef0e0a1a840d08115110e021c468425393aa305410d802918222be455c8253227a01f28a7c4d509ae30140278bb8a28706c411b513d8d4e3bf438f913d180a3fec606513d809e01345dc803716c5094e0b1816100b2015c02a8c0917b22e4488a844302a60b6c6028c0d18460fbc27e80068437086c608422582c6057c091421b93aa305457c809d02c6059489e80270322064c25c8bb917b200cc26b85012286453c29587290e4e1cbc77e87211f323cbc0d0822504363af479d83c315723024877852f04a5453e25c914b875a400a8a1cc0d15f2301489fc3bb207544f660689d5182a2be41bb8c0522773fec38086ed07de0eec210470d8c661c32899c2cf100529be468811714dd40ae25d859687170e2c38286a1205527564ea8c10a25f004400984e3061a11ac780c5bb0aa63f0c2a6470d8c6a19620d1c2cf12b10276386809d18322be40d18c051822013c5dc822700862ae4014819f0d8e1b243588f991e02305460683f107820294002807c9e030f3c23784011c1d275631a8c268347027457c8c190e1a068c11389d51771068e04e870d03462756020804b157226ce0ad8b62834711bc1bf8403013a2be460c83f509b21c3401482ff062208f40d18ab917720fd426c819f0d921c0c1c38899877a30320d1cbb902be2264014803f16c604540af81a30d921c0c89d838a8eeb119420b409d813a1c344ea8ad100820bfc188823d0eea30ec588912f007e2de463b846f08060fbc4d949d5813a1c343ba8c3b00522c444ea8bcb0096136a4eac4130d921c0c4ea90f118ed27561de8c768eeb010c0268ad109b7056c5bc409d8e1a0bfc188823d013a136c7808043007e11bc2018775044644cc1fa89d516e2057c89dc117113144ce0218c329e03136c04e8ac88a0b023c05244db85fe0c4411e870d0a0a02743ba8223005211bc8998401158a0fc44eb80fd22761d4c55e84db139a104456083b5159a170457044db89b60f3c1e18acd158213fc8518f01033d44ee11183f109b244ec1d69044a277273420883af158144ce3ba846f0086100c8998043007e2d94111913d136544ce23780430806088c899513782be44c644c811713a926ce0af8899007e010417f830d057a26ca3bac0291546010c020803f15fa44bc5789131161a1dd43198b088eeb2ba45788afd05fe0c343ba51318de61b243819079160941168228386813b02748988b0100f615ac2825131813a1c3489883b7160944c6014805900fa1a9c38f8efd226e2bc426d9130a26f00a40b181651e062bf426c913d070d44c68978f2f15e104461fa83bf070d027603d8505022202741f88f6f989e15ae20880fc813b04442378401013a01ec282870d05fe0c4411e80fd0ad6088c03d9059139a3dbc20883daa0b30f042088c569edf01340af889913aa10444ecc11716d104462378401013a088c38682ff062208f40af81110377226423f89d4822301641f8913d18e6013c7b780a6813b088c282870d00520bfc188823d08de057c18681bb0332063426d905d0d862764200905906ea016438583b3076e30bc63f804d058a2db415a8893136e02740888008a0b301ec07e84111e913dae0ad8b709e93314c31a8c6a93b3136c82e86c70d62088c01489d9014a) (ReplayFast.packedGroup 6 0x12a241bcc3f106e2cca254c05902ca058c781802b010e0d0c137838500fa1a9c38f88d103da12a2468c26f01fa11bc232866b073a129420a8387106f09045ee44a98cd60e7482a8bdc813723443528f350e421a9c043821f043200ac04e834304de0e142718837013643bc2548bcf0aa616ec80889bd8b223ccc47e866b176923f61bb82ff061a11ac8ae8f5a89530864237816308ca059478183ff0227404420a409b8e3e087c10c846f02c6057c0b28bbf1e060ffc615901106e60e1c62f84a909ba364c6318be117aa07b45b488870136044a41bc087068609bc41b838491a3021c10f8219068609bc1c2910d106f016402b8be1177e07b4895804b0bb10e16237816302be05945868acd18e6315c01583b706ea016447e89bd043e2f1c0c88f0307fe0f6c61b88d1106e20e404d802700962dd408986a700f9044e38f869b02260e124decb0d159a31cc62b88fd076e11bc0b1815f02ca26f45e381911e060ffc1ed88d1139a20e4013804b03622dd408a8a10937b01641db802b0ad123f602c83b70056058c0b283ef186e3c0c5e385699fc61c2a137c34304de15a456688fd02ca058c1bc8193004e01345ba81551746445464548fd810e0d0c2b48acd04de30dc0b2816306f2064c0138029161a31cc4488bc700964552448c3bd22bd15a60b2816306f209bc0c98027013a0c4417f830d08d6138c2b485530b763d6c3a981ed046e164c2c88f33071a3d3c30685f30bc91d4e27183790aa63d6c2dd852108de0c34235871905ee183c1ff85e50be6163a371d0c9213a09922b4c5690dc61d4c31a86e515911d4e2b486e315c2312c1de8c868dcb30cc1de8c6e8dc71b8c13780fd0a964272371c46f0ad20ffc04e86e315462b1455e83ef0a9e29c2371c46508de106c13786e303da4272371c08708de09bc7a7856907fe0c4417f82370dc63e145848bc3043e273461983ef18dd1b8e232846f08361b8c372873982b22bb2372c21f22d51b8e0628161060e0c3447e80dd1bda0b8430f86031b6e274a2b5c5210ad603747794569810e027413782ff062205940b18f03046e15a4232846f083605940b183790326009c02680dd1bda3dac2b5c307061a3c3c7c282e08ad305940b183790326009c0268f0306fe2a8c3a9821f15560bfc18682bd055e26f42a7c5c715c109be043831102c60c1c0b291590a9e2a8c55a856b04c22b5412385070ad23c0c5598033043e09bc37286e31dfa1ce46dc8f2e8ad32ad45628aa308de0c1c18683ff157a0fbc5648f0f1f0a2b741738aaf05aa27ba2a7c08722b2144c1bc846f0a9e2bd402b856911220ffc7b7807d0d4a1c846c98b1519720f2458448918ad2153c57a8057010e058c0b28f030ad63aec58a873b80fa3d646c945698a9e2c148ac83bd15fa2c247e78f852271153e8ac851306f227442a7856917d23f3c7c28b5f02aa2e322b4c9d106f24564289854f0ad60274271873b19263f3c7c285688e77015c17f831102ca058c7818237075a00ac043815f060e05842cd82470a0e364c13086cf0da23bf4376873b1ff20d940c5849918fe108a39dc16502c63c0c0af80a7043e066c44887dd022a01345b6454f875a021c04e846f07fe32e48b1916700ae091c6c986cf0da23bf4373854f0e760ef420980a68e7743cc5de454f80ae364c368873b0a0e091c0b181650322009c025854f0b8e16741de8c4a8a9f0eb4271854d034e164c2a7859ea2cf2f941de8bdca2c731ec1de8c3e99730274271831102c60bfc0b285530b76164c2a68237034e064401349d1810e4564289809d09c60de4237831105fe0c3423589d107fe32e42a985bb0b26163c11b8191099a45762f985e50c52196265cc02b06f2058c0b2915d0322009c025916300ae01f435386a50e3e1c846c98c3f16fa093465c86331925458e8ae816502c60de40c88027009645865af8155171a3e145f4515d805645745f28bdd176a457e2098ee521e14576015805700fa1a9c3528efd0e42364c5e78413187d27460439159013a0c440b182ff02ca3c0c1e282370ad6457402b89d0a2bb05940b18f0322ba27465da821f13a2171c600515d805601f4352872102ca058c7818d93179e087c0fe893ca2b30d0c0438b0d159a31cc5f691590ad632828acc0570056058c0b282471b261b4436a86e71f3209bc03e821f077a2f1c7818c36a2ab056c5ba4f6f805600c457e4f4986e2062a052cf2b0149314e62983b318651c3617f870c9d7700bc0158af097ab012c8924a6f94de0ecc7a48c5694df30dc619863518950d0e04e8a6f06860eb4043816302ca2cfc2768f0317aa2a8c5598ac5043e00cc88383b50d8e2b043588411154e141463fc3eb071d2f561a18a6f07820ee47b74a6f8686058c0b28a6f1e062cfe59f83bf078230ba59fcac507762af2537c343010e057c0b08a6f15462acc10f91070d8e2b24373827306ca062c2508ae094df058c0b283bf07820ee46178c6f160a31ec0538c4f06ee087c88386c70dce09bc1238be5032644540138b9d009a05545b6456996fa05545d54343a2aa0d0c584915922c22bc426b802f22be3e64397852b09f615ac58a4343a2aa0d0c2b48bd4907f135403e8f990e5e3de22b4c56b08de05940b183431e060ffc8aa8a6f0a4a15a441f8c3307be0fbc538483fa2aa45a41a1456982ca058c7818c6f18fe)))) (q (q (q (ReplayFast.packedGroup 6 0x57c3b787cb022e453c5b640878726021c1c287dd0136064c4e78c2f08de0ffc18882ff046e15a4137893f010a1fae49e838112811f7604d83850326273c1c98c2f09aa2c14043816302ca07ac053905d1dfa1ca4041802706f2313c3edc3b1084b13fc80b439381360e140c989cf010e058c0b287dd072607cc0f587db084a30dc5e38c5707de00d410f84e11e5e0ebc350cee5070d1096237846508d610943f58ffb20761c1427f86a1220e2f023f5cc2b177a13fc88384d721710e4e04d83850326273c3f587fb072610961da83bb18550e4e3fd87eb070a1b8c28d81e304861f742cd809b0326273c0e18393185620dc27f9000872705940b1838503260e4c01387eb0dc61f74237809b139e0ffc04e82ff02be0c1c0b083ef1ff6213c38085bd0dda109424c8f488727021c3f583850136064c4e787dd06220bfc020823707251fee04387eb070a026c0c989cf0dc6146c0f187dd0622058c17f816506f2009c02082370ff60e4e84080410726021449e47fb877616b41c989468fd702741c2846f0136064c4e783ff0dc61d4c12080870fba0c440b182ff02ca30dc1f7908906f2009c020803f046e2f1c5ba821f226d1d4e120846f08ca1d4a3eec3850dc6027423784650fba09043f58b0d0ea71d4c20b47eb870a1b8c3ee82410136064c237816308ca05943f580410ff51fae0c989cf15fa0eec237816308ca05943f587fba28a009a3f5c03f15d22bc417f830d057a0abc042895c8fbb026c1c28193139e2bf40f981eb161a2bc4041803b09aa058c0af8165004e0de458084ff21461ca477e81a1006e0aac0948ae88dc7026c1c286e308de119420a819302c605943edc3790106009a3b9d107219a1b1a371c38506220c1c371915a8e070de420a4569960a087c05343938ffa2bf21c2c7dd05fe0c443f582370ad2026c043809d11a20e1489a87730f7200cc10f87db220e1b1c36486b10e060e4c7fd914c872713b4021826f01120e4c1f58505139e1fbc2de8b528fb72d0c1228bec8f732ed41228b288ee711bc23284e320223ccc7d58416870b021c46883070622097c1c282ff0fd608dc04d815f0f7212e43ed8773043e027c5df87fb1f563cca3dcc569010e2344183831104be0e1417f87eb046e026c04e846f02c605944e783ff137a1ee401389cd126e087c5de83bb178d24de0418936939b11bc23289cc939f058c0b283770086009a4dec569060e0c4412f8385013611bc0b1816507fe1ee44de8026939b404420d49bd810a020c4a748d186220e1417f87eb046e15a404d8087013a11bc0b1846502ca2c0457a8ae506f2106c4de802700860ffc57e88d120223d2c58649bd813a1194237809b0ad20c1c188825f070a2c043f5808715ea2b94122841b05fe08dc25c87bb01121fdc7d588d091fb19d432c48d188de0ffc57e901107762c3244bc5ad04c11ff610f8bbc8eeb11bc1cc87748fd7026c237816308ca05940c88041004e0de420b87dd81de026a3dcc3790136021c5808c2b07de03bc1bc8be106220c1c12f8b37048a1ff22b4c09b02c605941c28c4f06f215a40c88041004d15a65f28b050136021c18882ff060e08dc053821f01de097c59d8245126e020c3ee43858732026c2378465068703bc20b426f82c605943db87b9004d044e1cc915a8137026c562826f189e01643f58087160a0d0c1c2846f08ca105420b8113087e2f9444b8569014d044e137809b189e2b140438343070a0274188816305fe059477483b30d5230bc781823681370274043834304de0e14237831102c60bfc232816501360fac08987eb082a105c80882371e0629bc44b88d107de30ac21f8bdc91a32c0421f8af48fd7058c0b28ebb1e063dba089c09b07d6021c1a1826f070a0274237831102c60bfc232816515460fbc55e8f03046e044a04dc09d010e0d0c137838509c611bc0b1846502ca026c5518ac10fd62acc78183ff157a00d41d7915b0aa616ec2c7841715c2194456c84dd070e1bf479a866b156a225e0f682409123037407e47eb813609bc2378465082a0bfc1888199046e021c04e834304de0e1427185530b76143c80885911e6623f438683cf15911c360fe854c8d53138c386409b813a021c1a1826f070a138c188816305fe059404d83b7077a3ba46158f03046e1aa462f870d8aa616ec38685908d5311bc232859b0829026e137809b160201640b181650d522bc47818f6f15fa1c2e03e86a70e3e3f8c1c346a980b200bc254c07d20821aa204dc087068609bc1c2809d08de0c4417f802b09520664448823701360ffc615901121de30fa04dc09b010e12a417f8311033208dc468826f0e161fac0269137137a2da2385c37705fe0c440cc8237010e02741a1826f070a138c0b18165112e009c0c984c70fca15242c889bd00562f8463580570ca21c2c26f8c62912f0bfc1888199046e021c137815f009a0e3444b89cf13b226f601580590ad123460b181650f6e24fc3dc893d22a63cca254c087068609bc1c2809d08de0c4417f846508d612a411b8bc100b200ac27190ef00fa2f3c35285530b76404479a89bc8953026c0158087068609bc1c2846f02c6059478183ff095230ac46881ed17c2015c03e86a70d4a1c7c39083871eca13744ea48d182ca058c0c8815f127e221c3e48027009606c45b4811512bd12a601580591e8a) (ReplayFast.packedGroup 6 0x1cbc353871f06f202745ee84db16be154c28c824d202e2fe427e84eb17fa17742664739977a2ed426a86f38a0214aa370c6a1005a0de4112809d02c605940aa86e107d60fec37989d100fa1a9c352871f0e421fec7968bbd17ba06443a7802700e61ce24e8c16302ca014402b802703222ed2379c2250d421b84016837902aa274404e83fb07d61a9c7cc871f0e5e3cb46f48bdc8dc300b41bc81550d4208940af81650186086437086f30d923e644e8c07d00ae014c0758b2a8dc302740b2815f018608d410c837902aa2ee45da80570a0215a403e8bcf0d4a3e64390872f0e9e405c37046a1805a0de4112807b013a00a4018802f02aa424435046e188221ce2350c43f177900b6112809d13a200040148031005e00b435084ff13a60fec3708b65046a44947eb8c4293a7057c0b280c3046a41d45de49d193a2450462749d193a2274c353807d00b2014c0758b3693a70274237815f08ca11ac0b2871f1dfa274c86a8f2d07d6030c10c82350de645045e049d3a12202724e8c047008a01244e886a700fa01642ec49d18dc23bf438f84d5071245045b48bbf139f04640d047fb87d60fec6068f2d18091b160af81650d891cf610c80c28e770fec61746a188de057c232846b02ca2f043508c2a8e73057c0b28b330d422ca2362c029006200bc6028bb90d430fec11a80c28d3700a47a3443f840a04da112c08709561a6c03882250d4210fc57a8be121de2fd221fc0870d3601c411284ab0d4210fc03787390a02021c028807d0d4a1c8481486c5048e3d1c60446c5810e01bc0ac8baa887f021c0288c15161a2fb4650802b0e750896043869b00e212ac3fd822518ae2c345f6802b087d0896255869b0ff6021c028800b0d8a1b547cc807d005600b41128ae88d8b12ac34d86c50ff6273c04e8553010e01bc03880510032006c17f89d109fe3d1c1ce8f6f00561c242768b050e7a1bb428b88370256424c21049d189561a6c4e7809d010e01bc0388be117323e8c6338517106e31aa4e7c0d5010d1fee3fd8c730772313a39ecb0d15da2bd458e83b90e791b16043869b00de1b1439cc02b0e711b1604384ab0d3601c404e85bd18d624dc362843f17d927364de8837025526f62328307061a11ac2f286510ce124de27f83b91e8d234626a8386906f154c33485bd0b711a8635083b90d8b0edc63946a198ae0f04627469b895642222e1c5071b26072c1278b2e89b72fb45fa903917b912ae03d8087058f01cc07e4137808e04da125c46f08ca106a115c04f019904de2778235037904a6033908881e303d404340cd84624282064c03f0245027663b80c9013a03d458840c9813a2c44094804906ee03245a380cd17962b440178053026e05545f880f100fa1a9c352822b1dfa1c8464e90e51eca32bc3128cb282ab058c0b2819300f2009a09bc0c9211104a60668bcb187611bc1fe80c9168e0274588815f02ca04a456883bd00a6040410c80c3008a136a094c31105fe057c0b2803d01ee08e4061410189c200ec3628f2e819b0274588816302ca064402380cd17e204040948f03004e30ec1bc8c5b026e03a45688031087d04de04e8b1102ca011c2378163025206448a48026825304a42378465082e019c56880cd17e204a462d8101013a2c44874805100fa00b47e08b78825301dc03686a115a1040608080f195a20f041de8837193a30ec6478ba71f9e03c2080c101075a0274588804700da316c1da83af193a30ec0fc90bb01724192080c09d1622011c0c8816302ca3c0c013837918760ebc62d40cd88de11940668071020103c60aa8b78819b02745888047032211bc0b1846502ca009c1bc8417019302740758b10813b033456880c9168e026404e806f0d410276079809c819b03245a3809901e10326237809901922b4423280c5082e01b407d809c81930314237809908ca03240668087020301e420b40cd818a11bc232841b019200ac04c816302be033408081e903e214bc5e58c9d0d4e135c38f8efd034243c401b82ab18762de4026812882033e1c03a86a081930264066852f1eb20322066c46f08020eb41e083bd193a383c61d40c9811e014c5f880cd195604dc5d3818f005611bc04c8401060e0c3429786a70d4a1c7c77e8f35019219ac1228c5b183214641669043058e12ac64e869b0b8604045bc82dd04962f2c0fb82f712de0fbc61d424b88de026420090f121ca30ec125804d219504de5f8802b00a620dc29786a70d4a1c7c79a866b18b623443909043059204da468c4a50a02142c64e8cb31c0e0f148248c3a906f0edc1e08c5b193a3e1464741378d4a3cd40b181610cd6316c03b8148819b093c28380cc8193063c81387210396071c06484ab026e00223fec3c10a023c32078c06701e202723fdc3b720b11f7628e83aa8e4b2cfc3928c2e8eeb303463d8d9317c91dbe03c90c88df30f0426b91088dbb1b7437c475381ae03f2371c3b721dd1a860ac8ba68a9f2ad455c8311060e2b5413082470a9e27d21c9c0870726035c5534569848e408c6c9441389c6006400d830d08d6143c780439387262b0455c808700f22ad403b8aa3011e01441228aaf059a402a1c9c0c50ee90e16271854c84df00ec27086a10825026e02e905e810f026c04e83850dc60e4c0438c7303e61d4a043c09b070a064c1c9816302ca1f740438041004e)) (q (ReplayFast.packedGroup 6 0x44e8ad80bf817e00b404e846f06221194183837902aa044c043807304be11ac20d411381d604041d6809d0e660de405f8155005a144c1888465060e097c12585530b7611ac2dc86e50c6a3c3c338410182021ce40894101822603ac1bc80bf02aa040402b8053165504061838379017e0554188825f044a05940b184ab004e0644089802d013a3fbc16385bb02022ccc5ee824509b61fda080c191005a02747f78379017e0554112803100fa1a9c352871f0e4212a408083eb21ea0e1c3dc86d8820302fc1bc8155005a02740c883070622097c289822509c601ec0af81650186086438681010f72136e2a587ba8953057c0b28bb50952136c08044ab822600b404e8fef06f202fc0aa82250622057c183816500a201dc039825f08d644d4163823501860fac2ce803100fa1a9c352871f0e420e1c25584a50c5e072c600459d82b22e52255c031070e129426e81cb17f111ae00c851306f2138c2a985bb0b7211ac26642c789560b1c61787750062451a255c15f02ca2f3c61f802f020201f410c86a701861c7c87b42c782be0594163821901860fac2548d9320821b42254cbb517ba00bc30e90f4858f15a45da810117b9044e25582250226021c25482c700a2006400d809d005a138c580802b00fa1a94390908900e22f846c98c5f0aa616ec287858f0b3a1332254cc4f00ee05645ce42c787d6021c03d82c7010e01440898b01005612a234dc1ed026d044e08983990e7119a600d8f628b3b16742a982ff137a19a40954113810e0e64016809d0226170e00c801b09c6154c2dd850f099a1674235c465060e0c34235860b0ce218bc2f2459d88de11942e185b8844b00b404e822518121674362873d183a1cec043869b0dc11cf604e86c5044a30242ce90d88d8b00ac3628af88e77089439cc46f08ca1c9607584168dc33f44611469b8a1e309c2378465106e170e07284168b3b0edc6064225982216741d6822500e62cbc1bc80bf02aa2f6402b802d013a104c60e85c3049e1b447c4869b1c1a2be234dcfef113230122ecc23503f916761128073165e0de405f815517b2015c016809d18220f242098c1d21ba170c57c86d50d8a442a112c379017e0554016809d02c6059404380271fde301444c82251821136e1f5873c844b2f64183830d1e1e3e141e48c2305ce2e4416a8816817f002c04380451366002c0438045044a02fc26d85d902b6002c0438045005243645be425d81d6021a05fc09d005a167428a846508de002c04380bf04ba089420b459d8b3a08940058087013a00b418883070d36143c05f86d781ba097a34dc00b010e01245ee8be1076600a486c8bf48b3b002c0438049044a1a6c62981c3008e027401684e300f616741ec85bb0a1e1c3234dc057044a002c0438029013a00b426d859d0a1e02fc121869b0d42319c28590da8d43143436b469b8c5a00b22cec02900ae01f435287211e6a364c3358c5e8ad7143c89744db8016021c024843f887e0ecc1de8c4e887f30ac1db8c2e844b002c043802d013a11bc232851309b608941e4912f087d089628980450092002c11280490dca015c0238029013a01f435386a50e3e1c846c9856b070e2f0c64983eb02020864808456b808e027425284e103962f3c12180bf8022004c27182ff0aa616ec26685b9139a163c05f859089b7056c016800b010e136c04e804516e2144c005846f08ca0f24897856b0835136e016800b010e01148b0443f81d6106a112cb6522ca30ca016c07b013a089401683ad0e662cfc0168225013a0eb43998c37077a31ca016c02d0d422fb426d8c57087e143434d443f805a1a845f68057044a01ec04e859d087e2f1a26dc02d0d422fb402b8225182a136c61b8031013a057c0b286e1001601cc2ce8b4300fa2f1c35386a5046a1c7c39080c31f9a0fac82a46e186f200b4112816302ca1b845e3870b8322011c01346e1844a1a840168bed00ae1b82350c02d044a1c2c1bc86a102a91c2e26d8c37006202740af816518ae01643928bc7046a011c06183eb0e151c9602c86e18b3a1a8602291548b3b136c61b84e10062057c0b2807d02021a9c10c871f20fa030a26dc09d03cf13b40248ffe805b089403d809d02be059426d802d005200c4017873b018608d40f3402d89b600b4112859d0d421d3c1bc8155009230ba350c225005a16741bc86a102aa012402280470e711a8601684db0dc2058c0b286a11e06029c63d8c0d17ca135c35646e180a201e40398c0d0e4a2f922cec59d09b600b4370874f97ca015c60684110e4b2cec8a3874e8dc316741bf84db0d411ab602b8f268d4301ec63d84fb17ca015c392459d844a00b41bc8155008a167426dc02d044a1a843708049008a011c26d86ad08221ce43fd903922591fee005872f1f3201f402a815b16ae094c5b84739977a2d9426b8c3f09f614ac382c7291dfa00da356c049008e01141bc809d0d5a2ef45b28b3309ae014c03e86a71f323bf439781a10a560ad427e84fb1886311c39c8c3e8d5b011c02287fb02c21c1438f86ad0e5201f480b805300aa13f45928b4f05b63e0a3fdd13d09aa0e2477e85310e5e3e6403e80531652273c59147398aa617742758f5a89b71b8400586a1005a136c03e805700aa2e341298be889b708943708047008a012400886a1005a3e64397873909b6015c3fe44db9f32) (ReplayFast.packedGroup 6 0x3b9c2ba84a895bb0cb456e4c0987c216a420d4c05885211c2592c32d023e2c92600c31906cd2ff620d841907ce39625a7c359169d1c5e303871b026a1c5a5fccbf51d7e0af2586c34d0d761d745864bf5857a13cc1604bf186b20b7a5f6c6370c7e186c22e466f80ee053a2d1c3e10836168c3374a6f853e29ba560c2bf09de2b025f4c1ff040e01ac7794be5820e048a5f0c5810cb92f762778ee097b30d041b34bcf8a8a18fa5e5c54721752cce14f8b32978f151c2eb468386aa1a0a337c41b0b4e13342b884f107f916962d2866e8d071a0c5784bc38a3e18da594c20b04ea08e2254c641095237fc24b851716512da619581b116d12f06009802502452efe301812d1ef92b16213860d0bea2b1255cc573157213325dec5b704d12ee61a68f7b21612eae1d88d00974f0a7c16e4ba38b82106229bc53709992e761d08b99891a10525cac30b046d2e4609182bc971b166c20c4393892610fc1c9867282730d3438d81391ef50ade15b831696fb05d404b4b79865606c408f82bc96eb0a7c30a82de96db18bc1014b69807a08da5a9cb5302e51d9610381ff00d61d925b2c06b21312d4e76490b096771854254427b84f6082c1ae8b3a969f186c599c14505c103060608b328e8316a43a04b4781823eca5a1c3610cfa2bc24b9c2ed12e52cfe2fd868522392cee2d68eee966f160c342846a9623166c5884b33834a0a2c11d4b2f8bfa06b41614b2b8b0a08ea594ced502552c960d582bc96471574328822903320afa578c5a915e12c762498ff4962b16047734b11818a3fd2048c30306160242586c663196a05c2585c4950b5a039c7fa4b09832e2ad2582d0b11dea05ca580c647041e0c5a57ec32b03662be62fe82be95eb03040b64af1892619ca3a0c67d0e812bb6765817095d3151c14581a503fd2b960728e1095c3058c1508ed095bb047c74541e380ea078a559c11d023e009a3a8c35b053e151433e87510e8218545598e050b42169425482df05c219a47ad802502952b66195830b056e08da56ac35b15a3124c3384acd86160bf415f4a41948204cc4884ac585461792560c2bf0582012c0de4abd90ca21a42664751854617d43a84ab987ce156a55ac2a1004d2ace2fe8636955f01241ef42139dba084c18b472385460c5a162c72305892a9e18b8edd041e1332381c37b0e052a8e0d9823a8bc300740a742178bc2133204ac095042d29be1ac831693eb011c85349d9827205c24eac4cd0c32076c16f49d3853e1dd2391c30b047d17a62f487228c33183c30c84cc93a3168c2d384cc939f069410349cd891a106a4dec3af1f6d04be1da812e936714047dd489989c2433a41bc3b52065205e27f90a28ffb0eec7a547fb876241fa308c3e10c211fde27d8fba8437134c10d47b9851e36fa3bac32b1d011d3e03790188e7b015c881473b806643c239cc05d1f991c6e1a38cea8e1b12247fa446b865e11aa21fc493087d1c2e0328eb88e0b09fc74142f78a260bda126c03904991b9602690f88dc3018c38d469b892a1a6a0e5c4f1039505561bc81548db3013c854440b83f2102a365c0791e9d1b160278f068cc70d3433146a9839e3dd2353c60f0c3215c2350c48b06b619c234dc35d01ce05e2223c51d088e0eaa308d05107fd02461508090856b0a3c2a382b48bb316ac33e8dfe8b872c2c58484708b3b0514833456b9e3605c22a7c13302e1136e1f0858d080112ae1ab86ca8953125c1b0867088d717ec32b409184c209940488e3a887f16cc308866c8827013475e43f78b1a3b9a1c9c5af09990e261af85ab0cdd0b1e3088fe4856b02d419881a51dae081c185807f01060af408e8f6684a70fdc238424b89d62d8a0b5c04502d63f747ea41cb809a0e5a0b2c4e71f55054e0b181650e1504be03290fc825301dc1294101825e072a016c2cd039900a6016802902022b22014c029020304a403680f0813b02e42c74029805a092c1d6812907862af41e48acd06f2054c0aa8393008a2aac0238ab300522b543829038805300b41c9812906f2092c0a981550166058c03c81931f7e02741d683c3157a0f2456684d50052011455580471566040456c84eb0aa6455c2c9415387862af41e48acd09aa2ae41d68ab50a023d2c80b8aa70e4e1c842088073156a14041d68ab902c6058456a8f27048e01840e483a1155e0b240a9424b805a0e4c094809d060e0c341258acd1f0a2abc15a8ab30d3608d455a86a905ba0b342a742b5805a0e4c075802d013a04a41258acd15720e4c2378465154e0ad4354841a856b3e14557805b013a1ccc55e803b09c20de410c80b11e5e05543618ab50e423f346c9850b15aa2b742098f0e849700b41c9809d0e662cfc0168393025202741258acd01d611bc23282b50ad6106a15acaa715720de4237831102c61194183816502aa2ad412f82450fee009c209841a849700b404e83930e662af455c812906f2092c0aa8ab501d63d2c553424b89aa002c1258729207214ac56a84fd201a110456e4129825200b439c839284973bf438f84d50052011402383891556273c5594129825203c2112c0650d41044e0328ec28203093415a90b2817f03d40fe402d813a040405f802d00f6089403880fd075a044a112c3ad010e044e399843e805b02740168101017e3ba41d684e300f6044c2dd850f0b861aa42a685d9010d))) (q (q (ReplayFast.packedGroup 6 0x357c50346b5861a0c1c16e4165875a027c316862902ca1ad2359c033043e14144a386b3094a1b2482e49478e72141435886d08d6b1ad44a3416b8c5218b4848816b009a010c4a34a079a363a4c1db8ea0928f346c0ad8db282d74244312862d0c52424c01f8041212a0f4430d82c3128e39e41d68eb71b66385c0b582b1085e281a84ac9471d25424e68d8e79077a3a82848c6290c5a027c8489095075a424c68d5095875a400c68d83b31cf1424631686292122251c31686291d260eb47c85091813e452a812c7bf0f820ba43de4f61845e1b625d3c05700f926062868f608e6f0fd401a87372049251e4a38e78813f150c29e8541131a18a431684e7013e39e24a3c3af1d41027e314862d0a82027c84a8d1a82d73a4c70387191bca0b3471b409f8a8614f484889810c4a13a404f90010586150401f82ed12ea022c034806b174d027e29e854312ca18a431686250a8214f427184e70a86027c85389a30bda3ada04fd09b08d610ac32b8d01131a223c4b289a3128e266408d809f0702367c0b58d42a1530be417d8e070d960b72853c5430a7a26b2851c9db0ac629f284ec45f0945424631686292026424284cc185024542561d9909382b23a4c7038de4a12314f42a1909108ee269a848c5430c4a138c314853d135a0ca432b50898d0e4472347c68f0cb1024615185b10121420634490d0a01717ec805465b8cea196a83fc3290d1a2c52814d02908313b2e2398477134910ae1998eca87d303841f442a9855210aa83ec3110052157417f823c8d9b01943664e97868e3a5a067c06f019d3f0e29d8fc2a0eb01dc85a4e35888640ca6fbc49501b63fd26bcccf70776344a6b4c2bf21f60af26b1cdf71ac635e41238d689bef38d46fb8e20a0cf18d42e8506585f20b8282fc51d0c41005600a800b018541662318416a0ab0cfc2a7505180ea3dca824c6cb083140ee231846d083540ce03b83aaa05714842665029939a0eaa811c47508e6264a80cc5fd20310b161628390a03306cc27b4ab9899a083c55c501189620eaa805c32f0cb9400618182f9057d3ffe02b8f389fbb06447ee4ff988c611b420a4fef877e399a537c16114dd3f9609182c29fc718c41604fdd832a08e27eac47508e629425ecc31d17b13f3e27785969a9b088410f8d4c9f9b1cc41c7869d09e20b0a7becf030ba13dee0ac8dd89eeb139427482be9edf11dc7b5c47314bd3d8e23c847508e62362162c04f0589211e23a8473108d3d6619785f70cb9320e25a8c829ea70cb458482c1057e06445594f4f8322064c1014f0d83223c327a5c0b3004d3d26258902a9e8b0cfc1b34aa786562a9a79bc47708f2239e23988e69e6705340864f1b899a3c3e01181489e1b064c0fe4f079d123a641dc8d089e0713b41c742c58656012402682c49cab0eac25e842c956b3b7455a83169c6b09241228e349bef093c72a4b478b0a2d1a69fcd3f044e37da6cac32d02be130c04a872294ff11dc23a847314fd33ae678815b1b29178600a85e089530d84254465b887e124c67585750cb5355e1a0833f126933ae6758d5705f219c2780c3490a9d3bd627585929c77150c71d48eb830a23ac23f8a8c8daf073c36b429d853a0c7a774c4e309d618da520c1d5040924b64968a409dc3138c77041c189de070210bced5042e11c2772c197004600640a582e69d9716242fc8656895305843218edd09513b261578df895eb0cc457a4ec382da412c11b4c7f822a31fa582c3571609396601f8e589d7f186c0a54ebb86520d3c6f44eb9849e3892745c2a50d5112be0c784af03913a0e30686170ae13a0622286209cd3147479b4697868a0d34524431f84120c7c34b4e59802e049a71dc4b109de2fa25dfc357039e0d343548bbf05bd36e677085531b710fde19983f69c230ccc2f986588a7f0ccc18b45378a7e14da6ffc4ef0b1d10ae21585e482870d74073814285eb06440c981fe84a30bd414d82509bd31a241b84dbf8d260dc26dcc4b10b7136de2c086548de31aec3ae8c47216203143784d579a020b1a643c1ff190e0812378c59b04d1087610e86f09a03161c2fc865499d73b9c32c85750b0e425265cc513099932d62c08fb2996719d459d4caf8a960812655c357039e09f465586c10ec6198c85886030b36439a655c27d069a311c0b880c5025a327664e84aa99431a043384c9d86161aa2568c35b0c2a1a045684c938b5a39a2647c67d1675321e020911a84a30b7c0e18250961b08dc2778041037d2c1635d875d161a0c2c5824c7f8232238a63dc4e904752c161a68b0493b30d144ec4c77809e42aa639c28506a20dc2635c047008a0af2114c3190451319e2a4820698c7135c0d04c5f865e2b0432e4c5b9e52309a62bc32f002617dc629c2c100960afa627cac10cad312e1a68170988f0d340b9497392e625fa621c5ad1fe930fe24b80e70b6f0f842db841a987713a427282c2925b04d4098892c986f166c0628262986742f413141b789d6164208fc11f036e0b0a5e1c53317850fa610883e8985f06540c98260982b2b9460a4c2ba1620d346ab4c27857a2fd40de4c2389de164260ec29f0bfa17d44ea45b58c8e3d4a2d8c5b10b6a133260cc1410276009a60ac2632246076401342d3868e198c16981708e4719143914c1184ca097c28d81e491fb0cbc2fd88fc981b17ec33a911c8953) (ReplayFast.packedGroup 6 0x2e6c5cb8e370c4210cc1cf8fb50fb51c460e28711156e364e0ac8b8e8e230714388851715be2cc60ac8bb08e2313e40e284a7038e07dc2918b31059a2ac45d28b9b07723edc3884bada21e385a5c9c3ad038a2b3c5a6c3b11697443c55f4b31966212be2578c54966313e482187210e4e07dc0e287111662056456783b5158d2cc60e2853102b22b3a388cab1174a0ee48358bb30c462eba0e3c1c5040a14ec0e34343989a0ecc57141c783220c3c18482dd038a081427481c70c8e191423184691d6a13341bc8455068618cc31a854b0e222cc45a58c6d169a0ecc5cb8c45086a1d325a6cab1059e10d440e4b4b95be31a41d98c4896632adc5f183b317bd0d0e1bc83430a961c46231846906f21154187830905ba190c40c883d10860df63038bff059a2ec21a1cacb18aa0ecc61a41c78c8e191423186430a221884266862d06f907160e281c70e220d0c598851d1d6a27ba598c343164f31543a2c3b518e10d0e1d68dfb221e12bc1d883428e23071c0e283ad0e22443c39c47118e2207141d6846308d201b43a28453201a03bc81d47458e22071c0e281f503d601b41bc8041062611b41878469032203d40778097004e03fc08686e50e8a31245ef8c0715fe2cd427e90608e8b0dcc1dd8b9f17ce2c1c59e80611fee063c01a808f20991b9627a86e48e2307141d681eb06120c3c03487111c0e0b7c3a284432126403481d4745838a071c3a289ef986a0eec6384745a1221c460e381c50e221ce639c83b5077630b239ccc51076230c2388c3ad221d1b4662a83b1186912be3158c6c868718ac62641c7838e09c623684630685071e0fa81f9182e07ac5f781c704e203bc5f78ba5059a0c3c18482dd0626097c81d83790c8e19140c885191d6a133463a8c3909de41dc64f83ed13dd071e0fc81eb17de071c3688f89095e03bc5a2805d01ea383458744af83ea07e460b81eb17de09c61238270838f07e40f58bef038a0eb47038ca7059e142c0fa8c170e7207245a282470822328a0e2c1f503d607e4184830f095e1c840e28bef182e071c5d2874518b21c446fd83cb194e0b7c7e98e348e8b07140fc84af03d641c45f7471183f2071464641c780c21c441668d9318b2071c138d069194507162578f350e4207d40f58b31038a09c428087450e962e823a2d02f0a023fdc593874517620b3c78b81c91736091c2088bac8e8b37ec3358b9a84e307ac0e284af1e6a2e3c1388e3717c6018c1ce4271838a07ac5c7830f06120b740fa84af16621d1418982710a3a14645ff826117ee0b445f583cb13da09245a64271969601b41bc86470c8a064426684f317f609c45ff82d10bb6182421983ab07962faa5a5c4fd04e22ffa0e2c1eb0a621ca438f81c509f214047c78e36838b07ac0fa84af16621c843228643038a2e4c81790430592416c5a590a78a3a11343104b4b9e6a1c846c99043059240bc236864508c6190c23490a70c42145c0778b4aa14f10cc1cf80ef1671416e25787211eca03bc5a84b93838a07ac2578f3517260e745f14b9383d614c4394871f06120c3c13882df1f1e146423684631726106a7c7c1eb06f20104323864503223ad42668bdf09e606b45fd824d1e3e2d82138cdfb17d507160e282710112381a138c1eb03ea12bc59887211f1e03bc1384f8f83d62f8c02f8b4d81de2cb20e2c1eb03ea12bc5988721038a03bc1388be300be2cb2138d02f00ca2ce20e2c0ef169a07ac0fa84af166214c439586e7038a0bb413841c5838a429a5a6c379061e0c240f582df03ea12bc59887210c8e0c4c32281911f1e097c82d90a7205e091c5a685191d6a133459a84ef000e2d241f68b3ca14f0de4323864503222cb41248bf70a323ad42668bdf09de001c5f983ed17cd416e04489ec9f1f0c3c18481eb05be424c1bc81f90c8e19140c8863b09e613345c9c3a71f1d2cc63908309061e2f6c7fb8b9320b60b7c61282cf1eca3c5c02e8c0b1662304c849c4431f1d424627a8faaa0b7304c79a8dfb0cd6302a257c1f503f21c9c2578531182d12be39381eb03f214c45f784af18b23f240fc81eb0e4e14c45f784af18b208940fc8ca7095e31640f58bef0c8a190c1238ca30a2e416c8038ba5059218842228c8c9d6b191c322819106ee13d426644af83f212bc65386ef9bf63232257c1f903d607d475a8c3906e60de45f786470c8a0c2418781910c06142c16782df1fa6133426784ef09e6327c65285db095e328c3779069848a10445a246ef97de0b3c285806d03921b4c377860908663adc80644af848e15442574fd397de0b3c18983090a320984651824713da3ade1e58c8c9d6b0de45f78647062611b4322831508c60c24187819109ea0f1c73484cd194e0b7c28c82cf04c2328c12389ec9d270de4323864503223a4c26684f90a32405c78a8c409d2713bc2798e570a023f4c5fd4e579f7641ac6584e3789fe14045f14e1798b230e41d98ace9bcb13542698c448d1f0ca43474db380ba09140804d33844234ca639c69318e535ee1d783ed09b20e7400083869abf143c2e0854c820314040804ca1813e14442a64a07865e41a24a3c355194105ae034902082cb18a4316862502d605941d69093212a07e40fd81f31c0e38dc73c8eb71c2e395c6f2803b059a018487286c30e42364c0e38eb5048a10446bd4165875a027c316862902ca)) (q (ReplayFast.packedGroup 6 0x1840f481ed038a191c236864503222b3c56183790a423ad42668abf099e13bc27981a9035a0dcc5698adb0a621ca438f874315962b1c1fe907907da000c1c184ad073a13f4571862b15bd12b618083090c8212b428485ef150a36fc1778a548a1317b42b089b6873b40b42f48564800307141ce8509157e0004563439f888a148a000c06103da07141ce8acf09aa0e7c27f8817227e1ca43938aa50e3e3cd46bd800109de2b4a000c4ff0c8e19047ce8d7b00022b4c46882350a59142603083990c8e11b4322846306ee13d47ad8414873f01840f681c5073a2b3c1d68b4c873b0e6403081ed038a0e7c366806103da0e7c1ce85090e121bb463a90310ea914261ce8eb509f23f9a1cec06103da0e7c02c8399187200c436986a51e6a1b5402c839d0a12206465346d5873e01840f68c8c8da701840f687f88a5b0fac2cb45238c8a190c28f82db0c410bc6820872a844b08d42cb41119d6a1464651821900ae15a460b4061838a0c241878061022214b4112820517de20f416f82f118b2148c88783c31919148e41e8ca7059e11b461c8523051608c41178c9f08062c3c1fa8a388a4714bc0818bd50c76110c33742f1822208945f7852d107a329c7ed86d51f32015c1cc82f1187200c43fc42f1844a044429681c5040a2fbc41e8ca71fb61b5464683991f32015c75a852315520bc41178b0f00561fe2178cca71fb61b4c37482cf0c82190c36282ab05e2056c1b28b7717aa18dc250869495530a2c2e2863717aa14ba41ecc8d103318ac65447f9838a01f4366c3ad175914be0ad8b76844b14ec0c884e9022607dc29686470c8a3ad42668225185a00c429785cb877a3142297c52f0c5231b2297cbe300ae31a48a38fda844b118c1848643061e11a429783b30b960b7c112854b108620641678607180620f431a844e844b2ffc61283130612151c2a5822504c232f412387f88b9718a43168c9a8a5f30d431a8c4c8a5b04440e28191159e13a429d8eb5157e044c2968adf0c522b8a296cac3156e0b3c8038ac3075e2b1a089c6470c8a0de465c411180c2071429282050226044455b8abf0a5a01745548501038a2b1c0e2913f01da2a92296c1c50a5a2b0c28086450c8614bc39387211eca410c56f82c9214d14be26a85010a5114b626a8501038a01941d88ce715be14b48358adb0c462b8a296c3b100ca3eda088c111073f0ee429883b900b23eda088c11300c206440888bdf00ae0e7c79c84af878230c21cfcc2d0c8a190c62484af089a147470384cf0c420eb416481cc82230efc08882bb8e3e44f2088c06105760e7c1df81110a5e14b45fd824d16c114b61df84d50c8a190c02b81cd0592056c2e58b6b088a417a088c4d500620efc1c383eb00c20aec1cf86470c82064402581030a5a015c0e682c9024e048c0d681a50b2e1b3462e816902222c0a366c64708da0c5423183790cde39a42218c988a5b040c025864708da0c54231819117c62ffc1bc8e69035a049a1cfc3bf09aa0c24187860309fa0b7c29687290e4e1c7c3908fdb17c62fec03b824d17d62d842218f0485770efc26a86450c8213cc36684fd0a5a1c9c3908fdb0c020aec1cf46cd89e6191c2368645062a118c32081910d9a0de4734852f05761802366cc690c4e3152297c15b170912be323846d062a118c6248c2d06f239a21cfc15b16c1044e1cf84af02262ac403085cb02062fac65d852f09a6325a297c3b90de61cbc7cc86cd0a5e01bc5a04cbb838a14941028cbb1d6a190426884d3163632c411783fb1e9132ee1cf84af02262fac1dc90730de52ac627a86450c82180415d85cb82b62dca089c39f095e0ee402c81130b962fec3188c028b973ad427c8fd6822712bc1cf8eb500c2172c28b86271d6a13e408983b91f12056c5c1411387723ad427c84f5009e040c1cb8ab118fa320408984d3167a01bc3664ab1877241c4393906b19761b8c4d98b1b07f632c22e5c39f095e0ee475a84f90b962ac46608f89a0e641aa558c6311989172e1dc8fc8895f0e7c0e28ab7095e172c3188ae28b973ad40e28adb09a6443c03283ad19ce2b1c56f812f0a2e2b5a257c1c515950e7e0e284af15860e7c56544af838a149410284af1f12317455885cb18d93e2625781c50a4a08141cf8c91052a2ac2257c4af073e3ad423184f503220ddc323846d062a39a426884f91932308c5f544af89a23ad427c8be3184612bc6344c239f423f6a1cfc3c3221d089632386430b72090c11241118056134408841c787ea0e1a030c1c703ee0e7c0308e0d038e0e7c0308c230a620eb41e083bf1b27443c6184c238e4e1c847ed8d9297632fdc2e28c02973f05645cf4b3182b22ea2558c6470c822cc2030c1f7038a2b3c55b8ab11f461c8439380610a02071479c8529075a13545a54b318462308a388c3bb158d0e7e0e381f7061e0c2416e81c50c8a190c1cf871115be1474310844115951c466c987110a3a2cc2388c05706f2191c322864303223ad426684cf0e2238345d8862108823e225d8c02d17613e2602b802d174138360ac8ba48e2319143218711194e18842208c8c8e23191432183bf189230d4253c4410c410e7e0e381f7061e0c2416e81c50e223ad41cf8e17094e2e4e1dc83bf1859129e0e28b9315850e7e253839f1c1a2b3c55b8abf059a41b2706c159073f19143218ba51762) (ReplayFast.packedGroup 6 0x2a426c806300720ff41cc81c5000219140c88c7507da26143e4838707b61c040208735037a08647f989d1194514d626c84ff0a561ca438f9079038e2c1a054c06307fa07143238641015231e4277858f0dd231d427f9035085e31c426ecc81044b18c464440a987fa071400081910152089427984dd0c8e19143208c91191a163c29985450f86133226ec00108da118c234883707ab324409b85c2844b018c0548399038a0004112852507ae261c2178c96844b018c05483fd0732071400087db07aa10bc4c387cb07b20f5c29a87448153018c1fe81c500021c4411287db07aa137421789870f9614d464f8745015114d600086470c8a19040c8813709de2c3c26685350b1d1f6e0878001060202641f7816d1326045c443422580c61c440e288370fb608941ea47118c6218cc6548837196e000409b8b208c3b3d6c7fc43d5800232c409b8b1a8153071400080a9026e2b4c02c80310c3a3f62031c1c500c60f54563805900621b5441f8c748e131f2429146d598e218d464443d580c61b543fc8c0f07aa03dc58343d580c60ff436a871118f200048258c8109ba07141fa81c7130a1c7c384872907aa1f6c63a47f987fa09ac38880012096012c0e2831306021fe463a90bb01ea08f23fccc791902137427f8e570e521c7c0e380f5160d071e01a81c68e23000402586470c8204dc27780cd0b1e2c1c607871118fa16f46444711838a3c740778b3c8dd3171c64440638daa0ff41cc86470c821ba41f683ef00c613a438887450b1e16ec7fc474589d2071400086470c8a064458989f518361d1426685150a1e2fcc3f3d09f19591d163e183d519211c460258001217613a40e286470c8a0644054813715a600c486c8cad0a1e133401280b5024502a627481c50c8e19045528b130062163c2dd90d9162d018e1f783ed0152018c3888b0f154a01644de87da8e23000409b8ad302b23f1c5d44063800205ac03140a987da0fbc025839907b61c440548f2900c703d457780630ff62c3a054c3ef0002412c02580a9096e06f405a80ef161e2b9c02f87fa8e23012c00081bf09de03d458946e987fa00044c986d507fa00043e48641133607144c2904b00960e64323864503221c442f6895f090a221c3a286e907b51d163e480a9862611b40408f53015203bc04b47118daa00041fe81c520961c4465284ff0e8a32c409b913f16351d1626a84ff0a561ca4393871f1e6a35ea389c3991ff11c4600087c90c8e1914184830f032213a426685150a220b7c5fd8cc1059e25ba384c00107fa1f240e289850732191c322819107ae1ba627485228dab0ff45b786d516e61ba43188b868dd32dbc1cc81c50002191c32283010c820c3c0c88b8305821b4c0df80130082011c2668aad07b62bac371850f16fd1b5600083010c820c3c27784f317ea2dec5c183ed1326266c2f6895e8cd73cd432386450f86133428f866b17bd1b4e4c789870bda2572366cbdf00ca339a2e5c36f0d29148e29c84cc838b0eb429186cd0e6207142e583b7076630c22e5cac7075e2afa0e2c523075a1b3439881c51586172c61646cd875a443c1fec00108da0ffc09b83fc8d4b315456583b718e117be5c98ac307622afa2f4cf41158e0ee462845238a46019c23181c508da105a2b2c4af0e6114b662c8c39075e31d2291c3ad0002430a1c1cc550e8a32320e2c3ad038a129c1c145099f2e408408644a780023e4a0e2c1c5035e0eb4253910f187104460d7819109ea12b45f7800102221b62257c00108da08ac7b08400894f07141d683c11b250e0e0e283ad1695018656b8ab706260c241308061157507160e283bb077e0eb40008f93158d07b616e8054838b00040d781d5159e0eb47c941af832213a40894061848e253202ac6450c86147425340038e321f9c3654001838a01840f680030002148475a8055035e2b3c0eac3bd18e906be1df871080ab2afc2578c388003000c000806103da07145618c5907823142001c055000231440c88061095a06b40d784f303aa015400181ed173e31d46408f1f16de14c4112cee3049907560ea80551861075602a800100c2064427a84ad18a1015600180610002064402a84f3095a05645cd815b1df62daa02ac00300c207b40c8838303aa089429084ad1d6a133c0d781ad0a12015429587290e3e12940ac8b9680ab30e45d2803107da01544e045099e3e1424389872f1f7614ba284c42107da056c5b3422583aa15741c18003000201840f68c591cae1ca438f81591736056c5b58225185a12960189078844b11b43aa8fc708010756001800100c20c4c2368191044a0ddc02784f51d6a12b40ea81d702b22e6c0ad8b6b1e52040c7788fc71e122df47a94225894a0e0c001822509de06bc0d68c3d1962395c394871f049a05645bd8f1f1751089625283830006000403086470c8206442568c65185a41ac018913f0e522c0c38f8f2d07d6089462e44ad8c8e19141bc902a894b000403081ed0c8e19140c88c59193e0de429084ac8707000c000806103da191c322819109f23ad41c184a518b2327c1bc84ad89de1332252c06103da000400184f91d6a07140c883830c8e191427e84fb073a13bc266837907b6318442085bd18d90e76051815919220e7c5d44383870630e461684fd189205645cb844d0a450e0e25281a980620fb482240038002))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b4c55f8137045e2a9427d913e836b06f40e381b5192208be1bc80070002191c3228191026e13bc26684f90a3244fc58b41c786f2191c3228191187a31042778519099906f61fe81c5032206f461e84ef00be0fcc2568c0704322f7c1238f50837b13ec00381c509aa06d429387290e3e3fec000846d08c611a41ea41b580da010400081c681ef018c1bc800707fa07140008647062619141848191193e30e4567813709de017c58784ad099a305c1f78bef0a32328c13082471d6e27e2031c1c500c603dc0da8c3901de2d1407d80f5182e26c458741b5836a31040e281bd17be08bc07d8c06845f13446d98411166906f6000876f20a6090c60381c51ea2088c07a8afe836b01b40208001036a1dbc11781bd04ab3e1c126c255207506f60da8c95038a0004236846308d209046098b41136203d42e141b5800e0fb42ae837907fa071400086470c8a064407d81b50a32133427981bd17d62fec03683cb2042415c5b041bd8a020fb40de422f80da071e1e5808a81ef018c2ae800707fa07140008acf15ae2afc1f680f7037b0bc47dd40f7959e140427e8ab715be01e47c389851332148c1ef4063800e071407b8acf157e06f455d81c7154a3fec38086ed00c5071e2cd80ed207506f600380f7157e0fb42cd855d07fa000413581b58ba2266207bc0070b3615741fe81c5000203dc0da826b0ba21ba413584d10b360c4c18481bd01d2099459a876f1b662f7a0dec26b0aba0c4c180823d15fe0fc411189d6836b071400383fd01f6166c2ae8c070ba20fb453883cb182503de2ae800718720fb40da8c1700da01041bc800106260c3c2348191191a0f2c284802701ee3f820dac59b07fa071413585d11d6e29c2080c0570201063e02b90da800f012c0e280010c8e0c4c2368645062a118c18486410c8606441fe8c5118620de40d78c75037a001c63c84ef0b1e017c2b984ad1cd2303c27c851917ce09846428c7d048e40e44ab894f0e4e0e9439089530c0e0722003c1bd043230c40258c51035e31d426a837306f20714000864708da0c5423181910aba147c640800718fa154427d87f70e521c9c816871f0ace071c583822f0ba21f4434c85db0bd632144b281b31cd1001e0de81910c8a191c0258c5106f2146426681b5036606bc63a851f043230c426a81c5000214c439487270e3e071c583822f181e001c2808be7218a1dba003cc8118621c7c1268b6f000e1094638400798ea320461884d506e6190464285db0a561c645f3818f19ce0b3c34c80070abe25da295c309061e3c7c170451f809631440d78c7506f230c40e280010c8e11b4322831508c6064427984ad1cd2133427c8c8517ce1354184830f05be0b3c611896d158e0f2c63841bd9862012c62881af18ea13541fe81c5000206440de8b0707e631e40e3871f0e52147c64084f3095a26cc5f3451f986213541fa83730a56147c638452b8c82266a1f9c6470c823f3a0dec04b18a206bc63a8001008e06f42798c81026e31e461884d506e60ff40e2864118e2147c1f9899a8a3f322428f862b1909147e10d85db09fa1c9c28f893f0f6a157c34c451f8ac2158c3e28698884b18ac644442181ba105a12dc46d08c61812118c6470c8237fa066c5b904b6105a04cc46d20b1018e1f8842080bf191c32084ef0462165a025c1c50002018c28f8b672096109461c84ff1bca012c57f852b0e4e3cd402f80eb1669017e02f8f9c8097018c000851f16ce012c61883fd0732026460380cd187a0fc44cc8c4d0b8a3fe204cc099084a0004031851f16ce412c02581c50a6a086411190a1187914d61358c4506260c0461c84ff1bca41ac3938f35189a14d44c68713127a16f411e453598720e641eb83db0c56116462486cd0dc201ac7f48b968a3f018c1fe86470c82147c61e84ef0b1e1c4c2de8c4c8a3f018c61883fd038a000432386450c82190c0c8855d084a30e427f84d10a561c9c28f87c3131e26144c6856307e224f457f822f0ba21b543358f5b189214d45ef46d5838a000432084f303661b4c622451f80c6109461c84d109fe071429587270e42043c1cc86450c860f5c28f84b10daa31243848bdf1e2e11647c54709873e055c5cb46d580c6109461c84d109fe0714295872707fa0e64000846d08c6190432185350e262f7c302c241082d147e212839907b601041eb80631872134427f81c50a561c9c2ae83fd0002191c32283010c82190c18781bf0a3e3124389853517be414c7ad87d51fc6175a29acf350e420dd40c78f17130218143038699135e157c4ce451f80c6109461c84d11862191c32281910a6a133428f851717be04bc6204535873210941eb8063186215741fe80010f921f541f88aff13ea148e31585d6884b0714000819109d210941cc86470c8a1f0c26684dd8a1e3fe2212c4e90002191c3228191015315143ea852280c70ff40e280010c8e19140c880a900c613a421283ed0e122612212c6d500c702a4031803907fa071400084dd09e614d427f8425190210bc81a4425a0f23b8c212453598ea32941f6842f1325137605483fd000214d426e86e918e9137629a80a907fa000426e86e987da266226ec4ff0a6a018c1cc81c50002263481a83d7085e137229ac0a909b215740318039038a000437484ff0a5614d481a872913ea10bc38f85d720f231c43188c808dd3) (ReplayFast.packedGroup 6 0x18bc0b28e751cee137c7b286cf1dfa4174088c0f51a850406177882e81ef0c8c63940ed894239b2054c37906f6125405440e98b521052067c64309163b52054c0db082d028e23f883a814300f4557407d81f603d4031cd4b014e087c7244039807213841c54061896212ec2c9405f82320454444404b92c2045c441403582b636c2003c21f00660fc40cf8f2b0a0900161f7826e800300146388007000a000463a4007800e0f3c8874001800a00d464084d3000100d60028224800300140038eb509f2000463b84f5038a0c0418785e705821b946288f3b158e01647dc4005800a09c400383c7094d001601a80071d6a13d41bb80010c8e11b418a846306120c3c0c8804b000a2b0c2568e690a322adc018c2df15be0b3c0304005809600d40188001000e1b6410c8eb509ea0ddc0e286470c8a017c28a85211eb6317462c8c0b18c204dc5818f151ea200ac394872b0e5e092435786e71f322ce4139807d02b20d940028b9b18da315405084a102ea059c0c5405f809600d400080070db2086475a805f022231646058be30a1e015c2b48c6080bf012c01a8031000e3ad427c81c50002017c09b80631606302c5f1802b031e015c79c824718d2145c6304063800e3ad400086d9043213d40278377038a191c236831508c60644734851906ee018c5ed8bf71ea20924596815902b62e3c5b08beb0886033a031c0571e7230942b48cbc80bf000400386d904323ad462e8c1b17e6146402b85691959012e01a8031000e00042b2822b18ba0f0c6484035800e00d41cc8647000e0ddc32284f50c3a00c40038eb50002017c051804b1836305c09b850f15f61b8c60f404b838a001c75a805f014600c427c800100c6143c28b8c9f026e012c7a3406380c600c400384f500021b640e286470c8a064484f8cad194602a439885851319028e1cc84dd159d017e0e2805f01462aec55b909f15ad028e0188001038a016403190b700fa00ac05181370fce306a051cafb213e2c5a031c03100022fcc5fb81370dc62bda02fc5250062001c75a8001038a145c02f805900c62fcc09b804b222d018e00380591d6a145c01880a300b207140318ba6814714940e28001009604dc79c80a280c7071481f404b838a00ac025405f800e3ad428b81c5156e2b7c0328f3880972c3c57b8fff163d00d625787548063000400386d90eaa11b42ae80b90801001e000804b00621dbc03c82550322012c01884ad099e017c0d78035000e071403181a91871018e02f8035000e071403182bb0949018e02f804b006200043b78243006a0714180830f180e3d4410c822315fe056402381b917f205a462d8b968063017c02581af006a001c0e28063006213440748c0717be36cc02b8b351e4e104462040e9800e017c0e28035009606bc01884a50e3e1ca4749406380be012c0d78035000e0714031803198722fbc01884d907da015c4e0406380be00d400381c50002191c32184d100c62f7c28080571366040439382430e42410c07483f115fe27d407684b1166a1cf462085b90b8a3132074c2c9009606bc01a807b07fa07140008643130a26741ef80551892181c22c899480c7071401a805f000e129438f872913660fb41fe80011332405c27d8bb080bf012c0d78379006a071432386450322017c61e8c9f0062018c6568519099a13cc65880e917e6140402b807d1f321cbc83540e980be0644322864700960de40318cad0a3213342798cb1006a30f401881af193e071400082411692014c03e8f990e5e086c1ce406380be012c00083130612166c0318bf30ede200402f804b00c62fcc000876f0b360932031c05f000e018c61e83ef1626012c0d78c9f09aa00d401881c500ae437c7938b4901da306a02fc063009606bc1bc8035000e0ff40e280010c8a064409b84ef00be08c41f98573095a146407483ef161e2c5c57d8af709aa1ab2074c191009613bc25683fd00be06bc01a81c51872071c6038bdf00ae3c4a031c04b07fa000418983090322018c61e81c709de017c2cd84ad180e09845ef824712a1018e02581af06f200d41fe81c50c8a06440188063193e13bc02f823107e615cc2568c1709f214645f78ca3048e063a031c035006201ec02581af000e018c1ef81c509aa3cb438f872901d240dc11740e989aa071407486f317e503a60258035038a064425684f31962086c051839f1661018e1fe81c500022612025c03500f6001c1fe804b038a0004616806307b603a462e8137207a2c0a074c04b185a018c003803500f60f6c1fe81c500020fb44c24063806a012c616803100f6001c1fe81c50c8e19140c884e900c6317426c83ed070e1c0439a80e904323fcc630850f099a20e4636863507b103a60258c2d000e018c62e83ed006a00c40e284d9070e1bf439084e90002191c32281912176004c26685110a2a31a47ed8be2806b001c1fe804b032200d427481af185a018c62e83ed1ff2191c322850f099a213c2e08c6c80c7012c0d783fd0462171c63640358096018c56180fb000e012c6168c59006a31740e28001181603dc58181b517c61ff40748b38836b3fe4000825a81ef135439b89b101ee31841208b38806b012c616800707fa0714000813707e62c0c10c803507de3fec380871f0d621ca42828b3901ee090481c8c6081ef38dc89f4063800e000403180f7036a)) (q (ReplayFast.packedGroup 6 0x49c03b8c6d00ca401a093c02d15c6019e0ac8bb280cb3b3c1a1402d8626118c184830f08d203ec614802d00ce01ac036806916aa097c6018c6d17660b7412282cd00ca331422a843513e100b6000830106120c3c64d802d025e049c316863305be0b8415f81f31f2e408401e8b8702da012a097c00117ae0ac43198cc2824f00b464d800106020c3c3198cc3057e049c810875b170e403c6264127802618b46628647061e11a40f98fc32266300a016c013193600045eb80fb0c8a0c04321830f1952049c6fd8c6d039a04bc3138899057e322462683b5005a010c509880718062f0c2eb86211d063f2a0e6c00117ae0ac43138cc2825f004c6548c9b024e37ec636800117ae03ec180830f0c4e226415f8c89189a0ed40218a13100e175c3538fca824f32a464d800117ae03ec180830906e20c3c66286371f523134097812705c2073444c8c6d0a4238d20e6c00117ae0aac1578b87007e3c7a093cfa9189a13f40008bd718520c4c32283010c820e545c3803f039a0aac300812709d6040c65b82391766088416882ef138507360008bd70076135c0e681a0872b00045eb84d7006e073677e8394825f33140008bd701f60c04184830f180607fc16f82cf20422e1c15e82af12b10196000894d13da05943b2402d80022f5c26b86450c8637ec6368065025e32fc28b81cd005a0b247408bb2896f0c24187860305be3cc21c3c20b09560d5c18b86a9005201bc2ae8387047112be18582fd0579129e10f8772815f004c0568f4a80bf004c0578f948097017c02543f5802613bc5b143878026054c04341af801e3e02080c101035e352c1f68d42835f0fc41fa8e6682033a6c6a983ef1ce102a610580a880371a1458a4013802606bc00d40a986ba3bba00dc01b020202a40c58387108d12966b58eb91cb510e61a882771dbd0f2e05a8236874b151c2ea437b8cf63baa1bcc34d0a9d0dde34985450c7909761948de882cf0374131401b80360ddc77b801306f2059a112c6330cb103a6113821f1c99006e00d8101030a0e92051c001014e0884607402586260f2a010c3b5078233ca00dc1af002703a40808187004a004c112801b090a11fc431401b804a004c112879b08fa1e22009c01b0f061214009885080371204241879b002703a408080a3093a1284012801b002600843208e191daa030c17f80870b7e3b9a118c3ef1aa903a6054825d01d211d43d440e981d209742cd837906f642c41a687630d8205cc0628417091a11d411844259a560fbc6c340e9804a03a412e847510a510867368e8d076634421fec2211a69099e0628c2a84bb11e40128225070e11dc3cd40cf81e60972012c267004a099c245837b06f2105c00d80eb019e03cc04343f381723bda133c267097e13142dc837906f60ddc06e841707fe122405b83f302010f2e000823884cf099c244884702010d16197904e84cf12fc26285b906f60de421042418bde385a012c025020108c62a78848804b02a4012415182b63632012c0e902a200941208832804b124c012801b0462052c30a835b0c860b841868ed4846305443218499091e08c40c5424185da208a0dcc499181a062a0a8c01b097e0094340835504ce052c56881511de6124c4a3837906ee0d143d281b907961ecc12087ad0ed62f0408b8d871b1a36246c1862d00ca1fec6c743cb890a06143b543458d02054456883fd068a0f2a1fec493128e180c340835504ce0de41bd83fd0d7e1a8c20b8425094a04cc21c44a5903a0bac4054425864603cc1b843fd9e46153c40e43f388f211cc3c443d5877233d21e7c36104cd0f2e1a487f481d30de41bd849301d10e9623c84750f050e7e249839d8b72106218ac583225106a62c0912882030e740808793035220bc5e0831482030e7c407818502010e7e4348b3f073b21b423e885a8717049c0b6438786f60ddc05b83fe862b0bb4177881f101e09be14f826e85e323ac346858321a106a626284bf096e132455e81a910da41fc241884a835319240d442c181f60dc215dc0b702d909ce19a816c84df17ec19782c084ab16a42e942418c8208c60af8ed4845f39b41fa8d4e84570694161421b8a8e18da09bc35b16e9028e09b821b0a8a028a112c37b06ee43fa0dfc1f9037d086e24484c5097e0de41bd8417035e03742dc81fb8cfe128a09bc37906ee0f5c051c1370146062441340a3826e0de41bd8489035e105c2cd80c50146057c0bf80cf0f4e210c19f8b52814704dc3bf81370145071e300863e837b391c6f982271a7506d61a88f3e83531214436419f890e128a09bc377036a08940cf81bd03e606a471381f9038e07ec10d81371cf106a61bb819f044a06d40de81f9038e07cc1bc83af007638b4032909502ca18bc74f8e9d03523d920cfc379036a0ddc7308225033e38ac0f9822a833f0de41bb8e61045e380411281b51d120eec74781fb1c8a03d40cf83ef1a8d08be1bc83771cc208940da81f904573a3c1dd8e88844b06d41d6801b0026022a10dce49075e39020e3c37906ee3da405341c5843e354a0dec1bd1cce0ec474c41bd876a0ebc73741b9826204d43d841b586f20ddc0da8cf71a060ebc68441b586f20ddc0da83b7077a39820dac37906ee399c1d98e88835f122438141a99d9a43920cfc0f501de351c3598d70831f0efc5d5416781d6106209bc06506ee) (ReplayFast.packedGroup 6 0x188c4f780578c862644184830f05ba25b4231846908a60df44c4405186120c3c00280fb00720b74000852503fe0c0432082bf00a225b43698bfb059a2eba028c9ef000900e6000852503fe0c04187816b057a014401c805912ba1b447038056807305ac234805100020c3c18082bd062611b432284630c82180427582391f2e00f402a84031df224e44a0893f127a22041c0811b16cd001601c80fb000904be1688b8e80af0c3c0008301057e0c3c18482df17d6068c64c4005800a00b402b86351595015e002802d0c6a00045e28005007200b402b81f1025e07343148c990c52325c187830905be000418082bf17d60ac41678a04839b0014317802c825f1a940028039005a144c317805703e2191c32286290a8619a47a68433192e32643a68bea80af173431a8057131a1a941de82f71869015e31a8c708073001401680390c6a015a07fc0131e1a14da02bc645005a03fc31780010c8e0c4c1808057025e138c11c8c1300022f1403a893903370ac464b412f8c8a191c02b862901fe0c24187812f0326130416f854d0d264092097c6450c8e015c0898d5f1ff1015e0098f0d00ad03fe0008301061e18bc15f40cd80022eec1588c2080b3000402c8bd105662d7202cc2b11e790156000805517762bec1138c1a8073004c002802d0002191c32280f500b218d406681930a2a07cc266816b09ca139c2718bc5186a2dcc64b8101085e00e2066c02d00b218d4184830f019a18a416f40cd802601a43238645019a03fc045853b0a86060c78d40ff83063e0a066c62900d2191c32284630c82190c23480cd001e00447c1814f089e044c29e81810d2903360098069011614ec2a385430d2a13340c08f0e80b300b431a802d0c5203bc231846908a60f4404c40578a76406a004c00117a60abc5c24005805a0004180830f00ae04bc0028009057a03d40008bc9182e0c4c236830108c619042348b0f046e3be410f89bf090a224a004c005025e000402c81ff00d60bd460b8013007e00045e4818d062611b407780f5168a025c5878c75000e023c0138033043e327c07f810303362e9436186c700b61ac4004850506e60fac66b8c38800b04bc000805903fe0bd45e48c17056209046528c39000a03bc07a8b45161e31d40e68007095a13ac64f400580022f2407a8b0f000a31d202cc12f00022f240668c3903aa01644ae82af16ee00fc72c808a80b3033461c81d5025e0004180830f057e0af401f808b00d60162066c00106020c3c1208d69019909060008bc905620abc65290fb16ed07560ea837f039907560978001179201b412081d5055e40845bb424180da0004180830f20420af20eac12f03aa1bbc5f78309061e329c16f81a283ab0c2418786cb191a110c001412f80022f24180830f159e081c12082bf194a0ac44ae81d5019b305c0008bc900ca24e4110821f049901665f784b70c46329a02bc001179200b407d8acf005e01645f78057019a04bc1ca8ca71eca1b3c77e90e5048232920eac1d518710e567038e0c819b03ec02c8bef0002080c184830f096e329c0668e07174a0b7487140cd805a03ec02c8bef0002080c25b8ca70c8e11b423186431ff2171428b80cc80b32b3c70680590d96110c64642418c62323202ccacf00b20004180830f048214bc87d82bf1e110906081852e80b32b3c62c8059187209040ad8b77072a3f1c587439580022f2463a83438e761bfc886412783de414c093424d961e1ccc64f41e58002135c2698bd083bf2b2c1e08c70839b1ce4296412f8bd231d456783b718b1049e126876e8147305c60783b5181501d61108c9080cf028c63c40558002019c02a8bcc80cf088410f8b1280cb00041898301046e1ccc012405584462bca028c0431f2d00b60168ae300ca32a4028805518da381c033405580022f5c26b802f07723de43948c9b1dfa049a028c00117ae019465484d700aa01440168ae3198a13f4097807518da0ee47bc815902b61c9c5d98b871e6a040c80e9150825f01946628637195200045eb802d15c6300c1018fdb096e1b3c1df8efd189a00dc87d8b8680cb326c032862d19890196009805500a200045eb802d15c600bc323830f08d218cc66190e50d861c847ed8c03032614547e181e480ab01540328c6d00eb14840168ae302b22ecc71a8c9a80cb004c02a8193005a00045eb864706261914180830f00ea32a428a84cd00ca139427384e31eea07c46618343196e30a411c82b1044226d203ac02d15c601d40334127839a068203ac4ff00022f5c26b802d15c60ee4028802f1ef2056c394872719362e1c77e8f35020606848a882ab0866052c22e817f02490156164800117ae00b4571802f06120c3c60182df05ba381c093405180022f5c0168ae3005e0c2418780510592015403a8c0305ba01dc093cc6d1e2e1b3c77e90e51986326c31281cd18c632a203ac05100022f5c0168ae3005e191c32281d300f2077c636866900ca24dc654406580022f5c0168301061e13942738f7519860d0c158895c80ab0c2418782df00ea0b82028c02d15c6014403a806680a30144662806518da015464d4065980614340288cc500022f5c0168ae3005e19143218c9b0c4e330c87286c30e421c2c3a58bb300de11145aa8621049e145c65f4051980601440008bd7005a2b8c01782cf1eca1b3c77e90e51986))) (q (q (ReplayFast.packedGroup 6 0x1c92009c02506a2082c1918edd1da203840d98012846b08d466e815b1b1508d60ab8159199d06ce1a88323036e038411a82c304161c8c27580eb034709940d1825e80273b1c0d9804700250386012856d06a23b4410583231dae08dc0d883ad04ae038460843ad8646082c11b8351004a430427787231dba07bc37d8071087106de105802506460d440db8ad920fa0c5a189c07300f2097a0dbc351004a01145708fb0804b0d441918371030a12dc1878001057e191c189864118e618c43178623036e009404e8236836f0c3c00082bd057e191c1898641036e0eb402a8c6b1f8e03d4075812321da081c00b8c10875b000c1d6824318263d4464644b7861e000457c44ad891a0e842cc448f830e115652284731479114622c8f1080af015c338444f803a005c15a44458c2617cc215848f0cd910d684d911d07263bd2217c1330ad510ae2d985af00710d0e1de8342882f0b441668e22880737041678dba872b0cbc2fd8c4e82d712ec14f84bd096205aa1c9c3331c2210ac77385770071015e28b8ee70aa6015a1c1c6150d410dfe287904686fb154c28c803886e71a441d240bd871a02f41ff4347869a1aec3ae8c470cca03142cd870c8597124c1f385af0835079e02481e7058f0e5c048c4f10cb9004e0098090856b004c7a942b380262a9a138c0131571096e0098f5884af004c584424d80262ad2125c01315650906009865a8473004c60c421d80263052109c013183907be00985b083d3004c2d141e580262ff20f0c01313a1077e009839283ab004c57241cd8026084a0e4c013058d06fe00986a682a7004c0a941a380262d8a0d0c0130495067600982b48337004c2b9416b8026275209ec0130c3104be009813c8257004c8934127802617fa08dc0130ae1033600985f68147004c7df409980263f0a032c0131ecd015e009812a8073004c26640278026009a018c1e9215900b602081be80130b3c097400580022f4c1588cc080070024001862b0059000e02b8039000a000c079806501de140400085e9082200c41e080a7190a135c6114031800214940ff830f061200c2032cbe7078203bc55b4057800a000c0048525005a00041898309061e18ac31882df00ae07fc12f8099014600041878301057e01944ac82ef12d5028e000830f06020afc3208bb717f60ac4250811a81330c4c184825f000214940ff830f06020afc16f869312ea02645db8bfb0562259204cc001061e0c0415f806580020b3c6128bd319822d4415882451295015e23684630c82190c03a85c5083500e600180050a4a000401c8ed3040500e6004802d0072190423b898e807312844c5400381320014292800100ca081c01c800303c6146c02b400381320014292800100ca081c01c802d0012000c236846306120c3c01b8071082d0266016800500121904001846d08c6190c03a85c50829019601680050012000c13840398072095c03240758942172a01cc039001200b4002800304b601960028057801200b40018ff880730014292800106260c2410387df000a073c004802d000635f404c400383261494000831306020c24320830f0a4212b43658e350882000c1708ded0c6200e42d68257040e03d430882370b2a13dc028c043072100e629086cb061e0c2471a800308820b846f68313061219043218457100209f41408694806f423417081e0805f040c7a1400980a200e40048005000211b41808463061e11a45e284d700ae31547bc87291dfa00dc5b990fb057e325c0cd90e512ba067401780331596170c0f7873300ea304a02bc00500022f1402880390012064c29283010c82190c18784ad0d9613b42788c91057e325c0cd8a1712ba2854326863b0c36180c7038ded140a2e8434d8b29068e0b2c48289b5043a198a028c0390012064c0028c3500ae12b489e8001178a00ec26b871f1dfa0684028819a80af00045e2803b09ae19143208c5511323de4155819b0e521c7c300805189d6324483c8c70807300144f78005001200e42f38001061e0c0415f81930c822f140cd8b27095a13b464881df024e304c03282210c9626fa01ccc9713de064c29284f1095a0e0a004c0050012077c00285250002002410183010c820c3c01c82bf0da6325a01cc0050a4a00040048203005a0c24187862305be25b4028869300710146002852500020024101898c80730bb44bc400981f60004002852503fe0c041878039001201a40b582bd0116010c4f7897905de2572004c0390002001429281ff005a0c04184830f05ba00244b6805712f2188c15f82e912b90026004802d00721a44184830f05ba0004002852503fe00b4180864113de2fac032850100a2188c15f81e50a521c9c39080a3019a066c08dc96708ee258a066c001059a2e2a051c001061e0c0415f8959127625ac0e4826d019901464f7852500020c04187863b21f60af464c82cf12b22f141578b7280730024349802c80130014292800101f607fc028898d00860c24187803905ba000429281ff08c611a400480a31f221142051c30f00860c2416e86450c861884033c4b120050026292863b08d2118c229804300ca149400086470602190418790fb036e0af4086839102360024051806700ea3e32004c643127625244a189390c0e002208dc06d075613040578fb280a300b400280fb0072000429281ff00a2) (ReplayFast.packedGroup 6 0x95c04e417384d606540c88325046e121405c81b282cb05dc13581651fba0ccc198814902e61dea0b2c177032a0644135816504ce0be411b81b501ea3c343e9426784d615740148195032e09d40da826684eb190429f426784d606440ca8261013a0cac177829c836b160c1358191032a09840da825785621f5a0dac58304e905960bb8165036a20d424280b50ef506d62c1883082cb05dc0ca819104d608dc1998331106a12143bd414382ca05dc0c98195032209ac0a1832504ce06d20a1c191032a09840a1877b04ae121441a4257859a062a0b9c47f105105960bb826b032206541308337032206541308365032e3c34044800302e6059412b833302910cde17781730f790c9e1af831684cf03ac11b426186620f2a0bbc1770f6d097e0c9819504c2097c2cd8266814b189c336409d898e12e40ca8191046e02747ee40338066029479743138b063f7216ec19503220b72166ca070599054e0c9819502a50bd60b08641096d0b762c6823e857b0a243e9429d900a05260a4827505390ad61358366855f189c161429d88fe217a13ac485029109960c1814a82ef09ac00f41498f321e540a484770f1d052634881b303061d9c19f814902ee1e720a4c1830ece0cfc18e84b900220eb41a3845b0dea400c1b38ef7017205220d9c4810f0105de77683870c0610ba0b9c32b04c90526135801f0ed9051631782f481e3311c61b90b080b3093c1248e1e80ab0c4c1b4402f86be064c0ca8896803f3c3417a8005032600440ca80230322151c00f862f005e016407a80ef04be0be41ae8054805f0bd42a38005005e20841768830805f0bd400f86290a8e18bc786802f08de03d400281930022008c0cb819105be051417c8055a0020b341c5818a805f064c171802f1041007e17a854b0a8e3c340028193032a06440778055003e016412f84ab2002059200fc2f51e1a151c2a5805501de001426384b90326065c00f85910b26447432c834505f20b340b282dd03160b7c30d90a902ee166200fc2f51e1a151c2a58055000a004400c80230322007c078814902ca0ad47f2416584ea06ca0a4c2f50c5a3c340778547098e13040c9819705be1184171835b1f0a0e72078c2f51e1a151c2a5805501de03d4002863901e205943f240f185ea152c25c8011200618e417a854b0a8e131c2608195032e101472983fd08d60b0432b911d02e6062c59d84ab169e42a41ce405581de03d400284c70972064c0088195032e18cc31280f100aa09942fd82f90b22400c12f82df080a01640a483fd1ca505263f182ed0fc1015600c8087000a064c0cb82cd03160154320814905f20b7c0b9c2af04ea05ca0a4c195032e0c5c1ac82691041015626380050972164419b87ef0032021c0ca819700aa09d418b8359036503c607780f5000a064c0ca80190046065c0c3817b01e20be4196825f05be01640a4802f0367200c0b9c2ef102903c6078800510220bbc41840f1898e12e42fd85912242219423a884c80b31ffc3f7826d106100be20b8402800b00bc00282f9036500be0028353005e1e841a9834f05d61e8a017c02f000a0d54409834f05d62092017c00500b20d44017405980b200141a780f1059a06140b9878f08fe215a0b9c005067212fc239829d101103c640d847f030a1de202cc0050672064c3b086bd02e6031419c866506d60022017c7f1069e0d4417587f28013166c2528249048e3592002c2bd01e20c041b88693000a0bd43e94005898e12e432085910006064c00881970c5e18a42a582df0f6e01543de87bf00b200140178008857b03c418081b38022008c0cb819121320af2078c195032e03c419483170052157484040f1836603c41b68327097f1dc423f87ec86db06cc1b680f087fb21bc2b1884c81e3065400c819701e20c5a1b6c36d0366131407a8191097e0ff46a084bf8322089c1118df8836706cc78684be83670dc40ca819706da06cc18b44c580523b7425f832705ea151c3ca82f50a8e121443744bf8fae0c9c25dc4850ed912de1a983291db911be0c980190046065c0a58bf1029d11860c981971f4910e6240884c875b12241734387a2021e2a173c691094505160c9819706b2051430d82e686d31e1408a8808859b0b340c3818908fe1ddc177877a8627045c08c8776861b0c341898da5077a366a189c3b3076e3672186cccd19960ebc66742cd90120624177882885831a1c80942b18a8e0bd2157c80304d20ca413a42698046099400c82690292060413ac2eb05da2012134c0230022099409081b3032606540cb826904ea0c5c19c82eb05da20141a8835306aa1fc43d0881302623c8c6c186c1059e0da43b18d85048e199a13acb61059a2d62134c2eb04ca0abc3bb41b380220064011816102be099409081b3029209a413a87a10eee04c45ab82af822e202213ac023003205840d981490326064413a82af17120b345da427596be0b345ab4269804600640b081b3029200440af826502420c1c0c88779100604545ad8b5705de0ac40ac881517022dc45558631058106ce1838161032600640118197036509960088023032e06445c8425784ea0e1a0dbc15f0c820cd476e41b385ba3afc16f415386ae09a2070c56f01c219cc2308ee705fa156a070c2f91dcd00960e78f0a80270d44191820b036e004c186846508de41f415e81530626)) (q (ReplayFast.packedGroup 6 0x6fe1ab827d21d506de244875e833707ac1aa419789d6155400c40df89a617c2002c00501bd015e0028056832b001419b4193800a0df20c8c005085505f6002839282e3001421a416b800a11120b2c00502d5017e002805e815f00140574113800a044a0a9c00504cd0526002825a828b001410b4143800a092a09ec005048104e60028238825f0014109412b800a07ba093c00503d1048600281e4823700140f040f1800a077a066c00503a9031e00281c8817f00140df40a3800a066a04cc00502790156002812e80730014095402f800a049a014c0050235009e00280cc80470014051401f800a026200cc005007100460028026801315148014005805e002400c8005003e00440ca8023032202fc0148ed7046e0484199829d00aa00640c88ec91b31015600281950032007c0148ed7005e02fc0c8823706660a740088023024200240a280550292365c41a85ed105100a600c8029000902fe00280190326064405f8138805f0064002801f032a064413040298326064405f40098032001400f8219005100160a980090f8200140ca864105de1ef41978a6f0795002600282f50fae12140be876c800b00640a980090f8200140a187d28013054c3cf8019032e0d9401787d9001200a413682190f761f4c12f8357204a1a141ca40098f3e00bc3ec815302ca0cfc00c819306ce1bd435d875d188e03c433280c50f76002434287d2805f054c0b2879f067e00640c9802f06ce1bd435d8675018e38943df8ec505aa276472e86130f9900be00c802904da1eec01787d282cb00640ca819106320c6c3db82610ed9031e1ad80c682a7054c0c38ecb0f9d054e1d687d7030a12ea09cc019032a06448028004818f381430a8b3b02c9006626384b9018e006407d80f901e604e414481b702a63bdc2c94153832210140a9884d080a06441c58171039a0fc41f68d44839b35fc6928d591d0a01741a141b7897200441cb81390972031c079827f01f6004480181cd098e13041cf85988067023c01941539a9e029c6bb8e6d1d56023c2708227045e00ca09cc0c70fa500661b780f9056a0af41f080c71f6604e43e0827f02a604e43e082b51f663bdc07d80c701e613042638259060e0f8400c824e82730ad477b8fb307c203ec06384c70982006409c81b7060e0964079824f849e40a40e6c3c51e9d06de09c827f057a0ad47d983e1018e054e07986410ca63b742328161036e131c260841b0b7219e40c54139857a0ad47d98653059a1904063826b098212e40c981950996065c14c87b701ba0e1c18c87d906820d9c37a8139039a1bc40b0879e827303741c387d906820ad415e82cd0f6e0c6413583670dea1d7426384c104b20d741ab8153214a1efc09c87cc859b02e416642bd818e0af416982b5018e131c25c859105e60e7413f83ad82921f021cec2d3018e0a6415a84b9098e031c2c880fb01f212e400884052006152c7a742d3818e0a443e942b586de0ad4063843910dd0ad606382d3056a03ec1ce8369036e0eb43e0829906ae0f2e17687be875b064c0c88b6c873b031c42684830f290b4e15a819503220ccc80a42b5898e12e415e8592849f131c26084190b320964231849309121cb476e417183260e72063c171018e0a540bd876d01f2120c65a87c682e3031c14a82970f8205ec0a440c7852a03cc063824f0dea05c43ec867703a21f5c24087c6849f0a5414b87c1051e1edc18c82870f760cf415a4171852a0a1c3dd828f0f6e082414b87c1067a0c643cf86eb0eba1aec0c982d302e21efa063c2950f3e0a5c3e082870f760cf414787b701e609ac0c9819101f603e460086f50d761d741d683cb0fb2311c063824f19de37c47188d39044e1be471e85c91c710f2e3cf8af106b61efc4ec91010f990eb61d684b9032600440c88e3f1c3a3ab46ad8d811a4e42c402e83430fb23a1c0e88396875b166c2d490b10fb10e7671e8e311a72089c1f887e88717029c69a83f11c35054e1f08153139a1e8c3d786071fbd0e1e0c9819506be2ef20e8c5a9163905c63ae86bb03a205c21c1c6bb0eba312c0e8ceb30cc503960e880e504c50dee2ea85530bad067e348819e81c71a1c32a40df81c6037c01382391d150dc62a3828105b3081402081fe85af0b6416b831686db0a9486b402d805a102c274819107a2144c1e6854d158a099a16ec07905b90dae30782a705c10da619a865c829f003c005814e86ab010485f435398ee101219cc2ef12bd0cde11c869a8627408c2398ecb062616044d1431388e611e444482f3816e3eca074c0e91a7908761ab821c80630004018418f8776063a12bc35704ad0b7600090ae813b0a3c04e42cd86660b72070c67701c10b162dd8ee08563003c2274293891e230213ac67f070500b6274802c84a30bcc128427186623b0a10ecc2f0439084e1ab821283cb12340f242699e060b12133c1e104e1095e13f86d6836b004462b41b3852636fa02bc32906aa015a0bbc2a70bc9015e33d805706f505ce2468c4282cb064c772414386660c4a04ec0b9165500a60bb84c70982064c0ca8197032209ac0a18165064a3f7411b855d005205cc04e858304ea16e41a7836b036603ac13580091b02091471f41b3864a09ac0ca81910fe60984134409d864a09ac0ca8191046e02d404e4173832a065c3218355062d02760b9826b064a) (ReplayFast.packedGroup 6 0x12dc252897e897709b44aa44b7894a12be1778962894b02941b8c68506e1122e06d9082814b02944758a66884f03742468426856b0d7406c8161092a1a6c1f084b7056909463ae86df0dd60944330447588fe120c53d430b817a0aea174c2eb1461029625280a509162a040ca893109762a7c0528475091d02962458a81095e0ba41858931071a0292174c4af148a0ba447e8a24895f122c540830b126212e41858cb312610c2e4f089ff0616122c54084bb153e27fc19e864107c2300437a86bb188e0de406284af152912ee245813d1501109e1f090a508e2109c095438da016036c24a8ff5032616620cac0d90b3a125434d83e10836050409d8599015e40341f48ef7071a065225cc35901b6125484183e10836050409d8599015e064c7d944b788e211242cc42b5892a05841f080db210611c415a8fae804b17ec14f8099004912be246836905eb1234852859903260ea417a44ab892603742db42f5815e3eca05ec0b707c202f417a41498b0e0522252c2ed148908a610484290dba08a2247c2ef1449122e23d8a8c88eb0a7c2fd822f18bd0c2e13689e085470c0c0d1c30b0546068a10dc685043511be3288ac0814b28941748a44807319d421f80a50b5e00e2106c20d1fc111b60e6841a88d73c0c70785d682d71dbc0628b8c814b447424980a502d50cc633f845720250c9e0af8331064d0976148825c88cb04d4099890e84a3180c1284401880222bc08c88d88803045408b8a1886b719f414f835b0c2a1d441c4845d02c9087614385ad04390dc62a382950baa175c1bd857b013218dc2f981a1190d086e19785fb08d60a7c2bd856f1582026410d4281813218da05dc2ef14450036006800b017610020e7c0dd04fe073c8894197816a0a240d28ed7095e08340a1807f03a63eb2002c281039e0dc400284ab032e3272231c3f1198d0e76320832b02c20d6414f8a6f160208342fd8afd18a6026409c90ec86ef0a0c75d41e381ae020604080fc82cb18f417082df0a8e14cc0f1413f852e1a341949086823f186c1ab815f065a059414f8ac5218e0e742da8019027e04bc5fa811f00220afc10882b6850b1a241a241fb8d260a141a8910503f60e92073c0e706ed06ae0d58206874b0a1c1d24461811203f2227c3571ebd0e962d683a508711116176848e88730a1c06e8c32804b009462f443581ba324a1e3c47312550dde2d68c3286830a0c1a881e705fa441215cc11b0ba509a622c861b06ed091613481851ec5016612280591ace091c6b042459c9e38bc1228d7483273ef40c942b785720ada133c69104cd0b7619f834083d70f1c0f5417182aa0b72012c357004905961ab8164805b07e40164039807205c2217c32d028603ac0b6442d81a60042134cfd514fe11cc23a82690d0a0d141778a1884d311cc23a8a7c81472b1413480a285430a84058812288571a142e94429867a09b46004417822e282a205c0d302850f361e6863a880718d40ff4401828609ca1fecded1de6169c20c41939ee2064a1fbc041007e12bc5b443d78aa6143c2dd85b887ab138c63d43d3884e094a1b6c13f06d90f3e2a98120879b0f5c1ee804322210f2e2589084878b15544e643ad834a2b3476b41c79fe2071a1cfc23d09de08da1cec1d9028e40221cac46d173a000a1c9c28b178d09a61c784f104d10d061a0833b12290e2e19b8aa28477443c11d43878cfa0f3a1beca4d08fe23121bac6bb0eba311c58890b086df010c7e5436982c630121b0c4e7072d0c9e321820b064d0d560a3813f00210d0e5668236866f162c2bc8018864b17ec76c42f587fe104c20042b780020ada16acd0b031e0f5472f423f8a72150400c420f841e08fa0a9c4270bc9028e05181530a7a4062169c1a51dae08ec3288acc859b169c2ea42bd8a1e098a093c3e10bbe049a15ac10b0cdd0a762fd89d2853312d4792428d8c72328431f421984324032125c24b200505e60bc869e84fb3ecc13bcebd1ded099e22d8bce83d30c940f4425f8006103a12dc5f50bfa046a127c4731515004e13b8012847319f411c40f1892603c2125c00f085903c6338860b01e109062a28f4c84733bb42d4860b087e028c0a9853d0b9d08be14f8bbe844f0eac10cc017085907ee17e908683d30a340f3c693210d072e19983f7071e3c0c278865682f305e423c81e6833f185c3068018832f084409c4179833e216423f81e681c3168407040bd82be0f8424684ad017a11c406980d70852004202ac49100aa05e20b5c4930c82057c33a813d223a426c21f81cb0be617e40cb819102d611c4336842d0c4a005c083827301d603d41ef902883cf07a423b81e903ce11cc43041e783d207ec0f38473016e32d442e41e983f608640cf8867033e2cfc40682ef03d108660cf886b033e11f442c421781f2174432885d484270d8430f8b3283f7067c3c884730f0d079e23984751089015e249805683970cd40f38273009a072c1cb84ed06d107ae03690111f5507a60c2882c833f067c0c481870efa11fc41541d5955611c20cfc18703d207540cf81ea83ab075442a847f03aa1e320f5c1eb0f2d07be1c8838f001640420f5c47f10b907a60c181870f5611fc3b441e58d0e078622d901283ab415435f86a303a9077e24581fa83ab0dd40998436833f115c0cf41cd80e63d32074cd4d01d1072602183d31f35)))) (q (q (q (ReplayFast.packedGroup 6 0x82c05c823d0af20e7c76b80970932004c1928695019a2bd4138808102860a3422e80d5158a067c130863703ba0af2066c2ab0056009424c801301a1009601282448103025c04a80b70286035404040ad8b5a10e2012c477015a009424c80cd08e60ba454982d90291033606680ad004a0aac01582e9029208bc18940d182a2062a066c151019a009459f8352819b054414d40ad804a0aac07b802a804b0094122409987c608fa012c477015a033404a811d01a22b74196815f004a0524155802b06ae0a7c2da812f04520afc108801103b215fc09b8f0b025a180c04c8f7f035a26ba0a4c4731ede0bb451f40d1804a05441a940cd830a02b6012847711e211fc5484025848a0524155802b065e17ec32e8575004a0a1447e864101a2025408e80ad019a11141318f230d8211cc3b18a590e362982066cadd158a006422280cd04c711cc51740cd826211cc53080cd177102b60a8830b088a02b2066c59b07c20e9c24680cd083d0346142815120f502b62288916812f084406883e5015a025a0d1c0d50345052625884b3029108a614f844f00020afa0a8c245055600ac585815083a70f041db8e8e837318cc161415182f605441a28f368357020c0d54195854209ca0a8c2ab005630fc155802b0302126434a86410181043e13c820b0656450a060c195056902ce0a88cde805700ac142806f830a3cda015c02b016606940b0806e812b0cb415d406f848a02540878ecb00de030479b410f86a602561748244805700ac04a810e8333152c103410f9ede3cdc23b847305da26940cb8a3e812b0e54015c0b3034a0584015835300df0d242a786bb0dea11cc23b8f6f08522772015c1610932062c015826f034a06641a481b90166058424c82450a9e10fc23986bb060a1bd4037826b14ba30044ed406f84de043c09983490a9e1afc35c815d00f6402c19785fb053e0afc277857501320ac41a2846f02be1904219806f05c6074c1c6814280df3dcc16b806f195e081422e83d71ac500ae0d28199069206e4059854f08e61aec36086f50ec600ac135809505da30044e2409584c62982015c1b9016606940cc83490a9e04cc35f86b9201609142ba816106c610cc0a6834502be0cbc15d80b7021e00ac0ae863500f603f404a82b7040e0c4a0ccc1b90bf6402c2ae832f016606940b0831508d20a7c15f8199123608a4480446982c21114228c90d0e2e247a0dcc161037110fe1a48433026615ac30190ed20a23c2a015c3490266153c69686bf0d7615ac35c86a30e3a057421b849b00560edc7e84395897e0912059c0b3072a06141ce43c782360e2a1cec24520fe3cda1cac18506d10e360578fe08717174c2ea85330051093e2d485d481670914059838b049d074633e81d0849f0ba412741d187c207442d484931dda10fc06b84150c1609041c6424f88ee093a1c6c0290b9d09de17980b704ed0e2e059816120f60cde18582f30c8a0e542be811a853711e423988788167069419b8a63048a02cc23b8a9a81670cf419785fb064a197432c89df04da082418c84290dea1bdc37586db053602ca19bc24502c241ec19b864106150d4e23b83c6866f2b1419682bb05e60c2c1a9833708d2000c30b845086170cb4185436988f211cc472435b891a434a1a9c0bd05e6190c6dc8394862b246c136890085eb11e423988a685e341fc12241a585e206941228479114606a423b89ea85e306944f442d38c820cd4185421b966e086a0d2c2d3048a0ba40d242d98cfa38141ad42d388e627ea0d2c47703490a860ad81591b210a760ff82d9038109ce672815719a9098e38d8a328457166c6fb4161848a08ac09e826304560584139849701b63022139c17b116d098e115816101b607442428a2a8457091423c816104c605ec45d822b11661c5c45480090971098e0bd8477117108ae320849101b60f842cc836907520bd40578cb482c30584115832f0cea12a41224161845605841c6824482c30cbc1228be102c2036c24a812684c30e2c00c422b88f205ec23b88e683af0a540d68be8839711dc2398a1e8183161406041a588e627f204ec0b90b0a0d4c04e40a5834a029453382ef144a029614a80a480e301c420c41a5852e23aa081cd791a1102d603b814a814b12bc4bf400d814a12fc006406582063d72006c00d0302019405281cb001a0e744b94065814a00340bd81cb034a0a242fd8acd00c900360e583450d120032032ced704560a843ba400d84c600344b940278a2e0062006c0a503960a740c58289034a02d4139800d2136447408e82610aee009c032807f03ad0a7614e818a83af075c7d6429d814a072c14480b505a5098e05281cb053a2cdc4d341cb814a0bc40e5412b81ba04ac13141cb814a123c2c1828f0d0a0c547908125039613045068a5314b6293c63f83811b45130624780a5062a0bbc45a847f1435123e2478a6681ff006407f8a40897f02e426d42e98b02402a052c0a50d0a0d141744167850e16b40b340b3865e2c8a004c5810d0a19542f98d01196a41dc08d80b30012173a070c295178d031e34285810caa17cc58a82f91a02038406385a5003112de24684a586d202ba23ac48d06e90ba605282e920fe12dc25284751169129617580a505d241fc2528a37096e120c45f44b7830a0ba625284b705de129417444b79fda2832252c0a5027e) (ReplayFast.packedGroup 6 0xa541ae85ad224606ac02a422b82f6060416a80db0b3a0c2c18b800d03020c1c37a84850726113c74b822b04e10c5e006825886170bb41c14307885211120b4c16907d2050a16ac17b050b00340b5848505090a3e1c3830a851311f4240836884f311f41af425985da0e22119c48314a108b624484570205064e50383388323281c0bb409785120a3c16a8187111e0a3c04b814589060842078c3b51a25014e029870f1631025e16a80f301f20a3c14482791eae1c3477b80970c2208b411985790326064417b83e109120514183867f01e1051628c80d504a605142ef85e3062e096431b42d5851e0a2411e427795ba09da0c7c1af1f2d008623c82d5031e0082220c44107861f7224acddb1baa0ebc6e444939996333c1dd8cd28923121445e448f88ca04c449140c1818225ea23cc2d508f20ef41d78d0488f333e41db8e62841f0ccc2bb820e842308440c388df08fe29f208cc177023223921f1c00d07c511de01183d484773c0c11d42b788ee0a340c382b688ef11fc4ed428d913611dc44a828d08f2281c177889288f311f4450447783120a3220dc3e109123d5c0c9841a88e7376c0ab8dac80f701ec21083b7077a3992237c89f1a46237a234c133026a244a228c549052a0812227c481073d111615d82ed05ad10fe17d8b9482ef05dc45b847f143900260048c7e8877002425d40a580120292006c009001910e6004892c884f002447544238012355a20fc0090d2d105e00489728813002448143e5801228021f1c00915390e9e0048a82873f0024476439d80122a1a1cac00913e50e4e00488be871b0024504438b801228c21c4c009148d0e0e0048a4886ef00245394369801229ea1b3c009124d0d7e0048a5a86b70024547435380122a5a1a4c00915310d160048924864f002448843258012241a18ac00912310c4e004893086230024534430b8012299a17ac00913750bc60048a1a85d3002450642dd8012289a16cc00914510b5e00489c685a700244f142bd801223fa15dc00913910ade00489e0856b00244b142ab80122552150c00912890a6e004897e852300244d4428d80122272142c00911910a0e00488ee84e7002446a427180122372137c0091169098e00488e284c300244d5425d80122682122c009111908fe0048996847b00244d342298012108a108c009150108360048a8c83bb002449941cb801229da0e2c00914d506a60048934834b002455041a38012280a0bec00913c905de0048187144905be6d683b11b4905ae0048a69030e233423f8a5e82c31a74026827c82a3138c69841038d0e128a06ac6450c8e0062060c2ed12dd02ee204843a813b05ac37a409781723eca038c10300e23a641de8e6e80e30f047f7406f801223ea02bcded00e23bca01cc60f02ed00ae244847080271a1c0be4009802611e4004802b0389002623c805700de00e404e80bb001200ac0608717048a0a0c1a8864101aa1a2412e8d01012d03560c0887a8183060443a40bb848a0024320802b05de030443b406f80563cdc004806f06a20ca41418de88073015c23c802b00720bac461405780ae02760158f3680df00ac0b7405780120ddc02b802b8056004c0e58245035200ac00981dc80570bbc0c284771ed603540d48244801300240c0800902c200ac02bc47908e6068a015c17b001311dc004802b00de11e443982ef10ee015c43e406f801200ac122806f121606a4484406f848a061403782d305de2472037c06f05de245a037c09d05de246a004c009034a0bbc23982f5030a27da004c47708f201bc05d88e70012091205dc36900df01bc106802b042202ec1228151168e12341ba86f508520bbc4df40bb813a091405b802b196a02ea108c09d048a02dc0c28211048a05447b54211996a2992106c02b030a035417781dd88e6287206ac47314b901be0158185007201bc17781dc80df00e42398a6080af0bc443f403980720354122403980de00ac01c805708ee28aa02bc13d048900e623c82ef048a00e402b813d119a11f4463403985de015c01c8f6e80df12ac122405780ae01ba034c069029505463208cb507c2054425b417381ba05ca0e8c2fb20c906660058ef281a3031c20b40cd8b5a059c06e9048818f045408c88c6813b11dc0e880c7033203340098245121611e445c8185141e415435d86f50cfa034404e81a5085226fa0e8c47703a107762398a2083a30664009824503a206140ee81a9141d07760e88199019a004c12281a9121628b4099905517721afc35d859b0d461bd421b8b47073226fc214841901ba06920e8c199002611e40e2c4731161033612280cd033311dc0cc41a385de231a063c0c7048906661228199035206141778f6e833311e412282ef073a23342c0868501c2221204ec585072602720b5c6bb0eba0e0c623816b2161043e058810e82a3035c1ad4039827a00e20a4c1a513cd00ae155802a815702ac106413781d2029a097c12f1a7e088c699412f9c2a0714729412d8522066208ec56314d903de2a28df481ab44040e840d18cfa0a1c2d583890c160e2a066cb0b02c1025e06e842706b60c4460840818b5619f42e9402585ba0d9a009c0250026190c155802b06be2b8412280cd064e0cac10582790172025c087823d073e068c0084013848a009419582ab0056082c3dc8025048a0aac01582790656)) (q (ReplayFast.packedGroup 6 0xc6411b817b03ba03cc19f8f450dea1aec2a78353095a09da11fc00d04fe0a4211bc00d046e11fc1cf423d88fa08da11dcfa7058508de12e8295039d08960068483073d088614b81ce83530d240d48f01034508762df8f6c804f1774013402f877e00ba10dc3bd005d085e1dd802e841f0ee4017420b876e00ba0f2c3b5005d07861d9802e83970ec401741bf875e00ba0dec39b005d06d61e0802e83630cac1a14053876e014a0d3c29508c1064604b847682e3446411d40d18112114202ec05d01a105462dd815082ab0d2c128414f81aa0aca096c0890259045617782ed12b1041e1989101039d02be21d82a0809f443c0104031809e13d41cb8001009e05548878031022a13d47d580fd078601e40b880af07f6053c083840d1fd5041e083810b0165045600084f5009e0554887811507863eac03c840f01a6004408380b2822b00040278155022a06420c9c5d1039d06460278079085905be224844b04a5053e2e8870d039d02ce0a780b2822b042c207410f804210442ea40bb810601fc008408b801e005c04540919ef63422038c5210a2a008201bc07107be00ba009c00d012e045401b81a70106004c29d8206806f02ec25f800d066600dc0f28090817700342448ea90c66040a058ca07001900de04b8115016200dc07e84bf001a002c04381870042043c0d880bb087e083c1d181b4821f04940258687045a078400d40378666045408784bf012e00340588183001612240c48187008200fc02183f7046e10fc1828ea9045a040c31381af006e0b8c0c940bb86661904048802f0016003c0108071081e02ec72a410f8162025c0878edb04162c344484115801a1224081800d08b600342448333022a045c11284a2822b00342448103001a12840178115030e38645038125023206fa0b2c48314ad01ee03d802e829f055c0ac8cd0822f1a1c006401b805e006c7a6830c822b12fc08a8589072d045619984bf058d03c6005800f04c9039e08a8117137103662418878815306f40548d2f04423522054c21f0446380a050c3d3005101563458b14800b060c02a80050d3502161ee80f1005d00160c1808508ba02840c181cf02f60014585823e810b060c0e780cd010a02862f0814f02f6060c0e7828701b22c2c2d680a901ce030c23040858306073c2a2828702ca0214050889082cb060c0e7813b043900861ed8021005d04fe1c0802f827e00bc0b7837c827f062409f40c1890a08f2017c0c1002a00bc0b2416f830e04fa0b2c13f030e096423f8a74818300bc53c80c1027d00be017813f801a072c23e837681830bbc00a8190805f12140c382568037124c00d8d9d0782368200dc3bf077a36b200ac649027e08f434290130c9204fc11e845b045a281c0b78685002a006c32c80910c6600bc324813f047a281c383402f8c9208f42ea8295052e060c0a681870182085c0b240158c9204fc11e845b045a060c0a68a0702de1a1419a8329024a00542e785d50b023c0c14a80f903250056324813f047a281c19a81250652116c1168183029a3864342853d0a8e18cc6db838f005e00540c9c0c102cb012c0b280e311ea04d447c40e3826604c44b8402f8c9204fc11e862d05f618cc29980e3005e179422f846702de08b4120841482cb10946c5413f82ca00342c0821b0b060dc409f818704e6064c4bd4273890611ec444427183060032137c96905de260a0b2c26f02de1a14143800d01c63b9c0b285ce84df10ac0b7c16f00190596319862505f60be40b241b385360bbc15a4009801209c4137416f8d0a404c0b785bb0c66038a0b7c45b045a386434282731b6e4224071868f0b7e06cc0b7825908b6281c24182ba8367403403680150ea505be140845b0d0a09cc6db80e31e0608b40108183031e116c34282731b6e038c7818a07211204940d9816f02ae0ba2140c5ad05010ba61748da9075e3682174c3b505d106ce0d982f085031a1413980e30af615bc1408db70b7e281c8448e1905fa0a746be851b1de6005407e42fd8d0a09cc071857b0ade0a042df8a071c322d9414e42f19bb637141d88dd085d30eec6cd42bb94960bbc50842738be617e408d425984e6096412b88d704e6281c17788ac8507443c6b442598312231212bc47d11a5091618e8321057508f6106800d030a0e7c00682dc841b003412c816a83a70bbc0bb41cf87c611f410640f19e0e074c0788d02837f368c6d783bb1b6906ce24a83bb076a370a0c0c48f08ca28d20a9c1890302054c0c282e8830306041a881bf03660bf412b41b383660c4a0dfc1cf030a054c65584850505054e0068153052206040ee8cab0c2a06920a9c3410312054c0df823c82a716b4122414b82a60aa40a542458312109a015c3e1005508fe1228483047d0ba6242824485bb11fc1ad42d59c1e3df2068c5070d55031e06880c7115504660bb8115023102461c78f03012101ee03d842119fe0ebc683428f9ba60564681416f88e605bc6ce81571b8905be1d883bb02de055c6e8427b85d20bac1c54271822e0bc2115c2ef05b901560c082d501b6167402a821385de0bb41c64055830209c402a821304560a3a138c38700ab036c0c082d50b3a0154115c2ed08a9015606d8055012e167413d822b0a8e2ba44e7806b07f908ae06d859d0302105a02ac22b01b616740c082d505da105c1ca84550a8e) (ReplayFast.packedGroup 6 0x141c2cf40979cce34240f08e88809b00d40448c66806b02940c3804d006a026404b8a88813300d402682951116013401a829508fe267a04bc47f11d1013602680a52026025c34880a4812f049c04b809902d608fc24288ca812f02940c380968133013405284870205025e04b80a5045a11fc2428a90812f025c07f811f009a0294135887d1e8a1bd404c821109020b0411e4099820e0d1c479407598de06d4645405399a60794666404d88ae0292020cddb0436372201ac041006a0a5408f809704d608fc0aa805508fe05544384041847e00d414a8127002a05740b54035814a00d40c3811c806b03ec052803508b6025c06380b1009a16540a081330866047c11f8139029a06bc79483910082008403b801b02b633ec09b8d1c808318b431981b9008242ea01ac0fb014a01d406380b1009a05040998433023e03e404c81af006a014c1b08084806b10cc08f80c7028204cc058804d014a03e40c38099012e165403b8f73023a00d468a411d809a031c0588097028a11ba04cc0970b2a34b46ec8de307e2084203ac0f9009a10cc0a08133018e0264042811f00ea06bc831809701621654079c101042102660f780370a2640cc6e38dd90436337a03acdd31bb2082c66f405388b60f62026c0a5018e061c08e80b1028204cc08f809701e603ec07c804d00a63ecc10e870c80a7116c20283ff006e0a6404c404d87d610cc77b910f009a06bc794823a809b10cc88780751f36002c0268f4d046a06e46e98cdf1aba06f40294075816204ec6ec80751bbd04ee058813b1bc201d46f3413b836a337c03a8ce4823b031c0588097056a10cc08f80a504ea053433f81410266025c06380b10b2a04ec08e8dea827303ec6718ddd027206d410581ef1c1e375209dc097018e02c42ca823f0866047c0528275029a050409981431bc6116c09d414388de11fc17690a3147d04ee7e681399b9603ec6ee821b19c5031e0a0812704d6031c0a3813b028608fc09c8165014a025c1438594827303e47d9813882cb049c0528275035a0bac2484139847e09ac0a08127018e051c09d8138828702940c381428277415418e813a828709fc09380c7028e050c0aec4851109050e177847d12c104e60a288ca818f059432f8171047e02940a08127012e031c0d9845b03a609fc0a1834d02660de435e86bf0e2a1ae4351815d086e0784218847f051a22ac09c88a483a7049c12b41b3858202920a1c127118e050c1194165847e05c40d68127036609bc467827f028605920d9c2eb024e029413a88bd08fe28ba0d6c127115611fc5054171847e050404b826b02ab415407f813a828f074c0b541418282047c11f887c8283047c0a04143850e02920a0c47f00a904ee35d822082730ab418f4137842e00bc686402595da009208fc1830149047609380971396047410840ff86360c6414640098802383c1c784f51e06446408f813b009604e400480e7026e0a5408c4009801206d425080fe8277047c02891191e06100400484a10179039e073828c8273025c0b8411f8232012c14a846a81ff354475783f11d3102f668484631a2902be73c8ea10436346a051c3ef09c2087c0194041853e07dc0f8900105bd00467208e49043633c2000c011014a061408f861b158a0034083832d053e0afc7bb8c530562000409d80bd0eaa010409c819b00e2028c0a083a90ede050c02f81ad01fe08547f040418d2a18e431b84591c1100460e780a5030a17f408f8ac5065a0a7c12d911f0242034c0a1836d211e00445bc8b25008205043b79009088633ac057829a828304e430d8ac5066e0294246800d0282096c2fe8b991d82165c15c90671ff90506196829f05060afc62982b10276066c5e580208277186c80486b7028e0d5402f8fe082730cdc1d0861b08b215141e640db88fa0e72002c0050315008e13480050046094c16981dd034a036c246813907ca10a424186f506ea0e9a06dc0db027308bc14840db87ca10a437a86bb04c50016011826904a60c6c1ac8005090a0b4c0d283e5044a09b42148209074e1bd46fb859b02a9008e0c5835903660294055848b01b6050409d813900460fdc07e41b386b20294055848b01b6050409d802301fa02ec0d94269839e323c0c5426387ca3c041a94253839e0054131839e821f151c14b81e706020bfc17d869303d200541a782690c36123407082e105be3ba431e86370baa0dec0d08f19087a165c2cc825301de043a131c47d04c50ad607c80f31f66184416585908567116c173428781e603e420d8fb28427084c13d40938986024c391428182620152139c96b05d6256a132cba32025096617b837f20ed06668878f9b033207f2027c205040e1b2c027425792fa11fc44242419bf60902128d09d090e094c78142418d960b8a11fc1870149049e0c480a4804f18fc31e80270ba903661d5802080ab24a406c8055124103661b3818701b101561b38489047e01543458db7196a0bfc0758126847f0d9c11f818710f108fe242892a847b120c47842218dea3d12052c23d047e0294006823d074e08840bd822484430904006823d07ca094411081dd08521bd435d905506a6041c0d281cf052a027604e842884a3025c0e78295054109060e78297052a0a6a110c221039d08de28c90328443088414a8416814b025c006823d05a60294135822102d6))) (q (q (ReplayFast.packedGroup 6 0xf4208dc10d01de025c04981cc822f00d472882171c81043604e80bb9d6239e410b8ea08127027405f80928157331c67484a71a25020e09f890e804b373c0df8dde8027337466c821719c10016012800509c6171c0418e0b0b26004c2c740258236008c093802509d6027408f40258046046c09684ed006e0274258806d075613bc08b85950156009401a8023006e03d421f803900de01b422684470c3606c409280f9021a02ea096c09d025904de7a485970aaa40a2096c11b0046047c093cf03006d047e03680ef00c20eac08f80130b26130c1e7411f8b1e34c41e2411b8106008c001851309c6171c3178385022e16542c781510aaa11b408d80ef1399046e23689cd0752033c2388449016603ac01a8039075a0492002c02301ee0dbc002411581de0352087c04d031d041e7e38daa81cb03bc0724097812e041c67b81bf1a05041e04b820b04363982013c4eb004d040e05f85c7012500c61028031040d03fe009832f184d03ee7228e49037e390207bc0f71cce39840f28e6e81ef03dc74481cb1d3103de0df82171d1d03c605381bf1c010006160800081db094400040e584ca0002070c0f1000100ae015800081bf03b400040db84ce000206cc1df0001035e0db800081ab3d5c00040d386e60002068d0890001033638680008183404c00040bf890e000205cc457000102de2448000815b116c000409d8d22000204ac17f0001024e25180008107127c000406180c2004c1e54081893a000203fc001006a0f8406e870d1eaa143c1e482590c6618d422b83ab07a21b2c0058705112207f47cd865901722f7483b406f8312000202fc05f00de343c10b8d1e80df00bc10d8ea480bf39f467e81b51cd5015e0008489056616ec83b90e11f6501360c180008073061c00040298002116c001402589c613ac31d402389420002006c0010c5a116c06c4005800212840424001839e0004002800d0472008c23e825c800b003400280ff004a0004083829b00de0aac150809d04c100360c28253000200342428290800b013401a8005010207ec01280570a7a16b406e908b005200e40904057806a00146fa404d800a00d407b80cc805300d42e9862f0325001600080ad02a6425c011804d000a059c0ec81db06ae1574000810700ae193c240847d0bce0da405f8029054e052c1b54057820e1d5c0378035160901360a9829b000301fc21a804d06ca03fc011805f000216141444001810601341b280ff0046041c177800108fa0154026836501fe008c09c80050a8e2f6437b87590dea1d7402b8fdf0bb61994281847d090201fc1648035026618243a387490e861bb406f82291c950006041804d06ca03fc011848504a60bbc03f80fb012604cc00080da810701341b280ff00460014177808301f61214240847d04a602541b44093820e0af4136840881070d94011810717b2121437a848104a61aec6258145012a0d1203fc04d06ca01fa026c04d0106061406082528107013403fc547004a19f4081404d801a01fc1298093016e020c02f8547006a07a4349829d0baa0fd40d0804d17d902de049807f00be151c083800d096a02dc142834f03d2043c1b58127035e070409640b78d260a12049c09300fe041c191818a812701fc1298035001a079c041c48502d501fe0c2800d04f205aa02fc0e10d2619f40118481090a11f412982f306d1015e01a864f0aba015a002c261004a017c0d18107001a01fc0d486bb0dea047c2148005032e05f203fc025001a047c000800480bf10d40e740578cca166c0c94025882e00940068695028e015c0ce821280af051c0af800d004a1a542a38107006a020c109832d00be0d8c02b85d10b4e075c5f4811b0eaa024c6ca81a7158a041c21c814d08ba37646f08d2d2276371a02bc035035600342de8f491c76035402b859701a208141f3855700fe40a4069824c80bf0cb42a38107006a003406e85ad1bea03948458c8302d22cbc0b6812105463ccc02f4083828e003401286950a8e0bcc05b85bd1dee0254362804d01ae020c01a8403040e37b480f40d782e60332041c6c5006a035c0418ebc81af08046f68084812b02dc01a8277012a11840f1840a804b041c06b802503162d1c0e74025820e062c08380d7039e0e941b18025006a0bcc05b857d04f60f1c13b8d9508c1009606b82ed0046091409b8107064e0e0c16b8115072a09b421480250dea11d421c4115874a073a06bc1cf01ae003401a83a50a8e03842ea82cd1906046c0eb821281af041c109818b033a073a011c00d022a0034083816b041a06940ee802300020d4c0a181330d7e2ee4351859b086e0e6420c80d301ae10ba0a3c107031504de08381368273051c19f833d067604e42ec9097064d051e0838422828b0bbc0838324828741541bc81c4828329741af801514be061c24288c6827704bc08081ba80eb01d4564402786f6009a09cc107081104de20f84230629049e22e81c6823f0bbc16c411d95fa053a083c17b04a61214083411584560c42083c17b04a609c416e40ff847203fc01a867d1dda2bc4081825506060be42a38625158103fe3a080ff030a084a07fc68301fd040e01a824e81ff2d0c0c540fb829209b417a40f9822a09ca063c7eb127d029674d8e71037e3a4204cce7b04623a8a02ece291c8635bc74380990e7e017204cc551048e) (ReplayFast.packedGroup 6 0x2b405c80070012002e7a683d10c6a00e47e281948013002405680231bbe085c6f34009815a02e400386cb000636f400480131bf609046e682cf1b9e027451e847f0525002631a8dce800f000c0568007001218d401280090c6a18b43198003015a00e400c803500f6007c092800b1f8a408401f80c903f2151c29d801d02c604141549001023a165406182b71d0a35141118e42803f055c6d14019809a02e400c8039001218d43168633000e02b400f81d10cb200ac09f847f11b500ae47084851515007e0c0813f050228ea00cc0ad026604d400c804d0106015200cc133001218b4003800305c6013431a80ad00aa04fc03d81f311ed002600180ad0012000c0568040801702c40688124800f000c056802300f602e402680ad01de043c0348163021604240408003015a002c00380408017020400180ad000e0026011803c800f007c2ac8418800702b4001800700a2383c7e6869d003200b400480950085001e0118003015a002c08a8006801702b4001800b006a3e6c02481c90c5a020401180d71f66382c06e850f00ae0dfc2dc8ad50331002e06a8003809602e405681ef009e002c75e80030055013e05c80ad03de0eac80684bd09620334125825e809702e405681ef0096403406780cc809702b4025800b1d9e3e6c0118636809702e405681ef0d9607ac887806f0c5a381c220820300163af413e8fc1055e012c01586b501f1012e187830903d9011e11a8ccb042e334a022c01305c6017c07182d111e900960128dd6808702e40d780ad1f36010a016c02d0031010e8878023001e080c0d7814d05b63e9c31b402d82b6006411a815719c2079466d4019805a00646d4820b1b5900660168019036a3692007c01b1f3e003c0118006801f110c819823703de12c40669003001e1d3a00dc0430042110c8198077009a3dcc05a80e100360424011803500720b3402580ff135a12144474043809a02e40c740418046010c0df82171d2900f606f803d1d4d00be05a814d054a41d2009c013008200bc0da8dc4800f011c003804504163482023cea71d1a083c688404583ca001a021c0df1cca079473f403380da00ca01ec1cb1d1900ee01a804e806700d41e8900d0ba900ae7d9802b0092400c25a84b1044d00b60298cce8033083c0f28cce800f3a540da8d06800b0014003804300a203d413e4005800e00d400280fd0006012488c90031f36035406684b500ea00ac10c83f9016e0ea42524005800e001404284e7071e0014075808501ae00647d94005806a00b467880eb000e104468b80050d96073401d4005805a03ac0038033000a3ecc00380eb005a00cc0028acb1592104c0b78cd102ae337a002cacb1592084405e800501d900ce208802d01d6001c01a82d5017e00d46788d1715962b2400380330ba20284290803b99da443c12380aa8067040c7d9402d80660134003802d036a00ec01e9033035e019a01ec0eb006a01cc0438007089200f427381130056383a01ec0eb006a01cc0438c8d081d00ee075800702c202ca016c0eb000e058401640338072001c019820b012201940164033800e00e4147815b00ca369a00cc0d9006a22441eb4007800e024c00c80f501de34a46b68d7307de3bdc1084019800e00646b68d730436332200cc09301d63bdc00c80ae800f0304003809301ea3bdc00cc00501e5001e0628019000e3424016c15b1b5500660498035006e00e407e80451f8e006405f812317ca058c22980c7013e191c0cf4019806e025c28980390031004616280cc800f02cc0498037012e144c062803501fa00440038e0720661124016821b015100b60628035007203f40e18ac91596334468c802b0232142c61d809b0a9a02340fe8fad008e030a00ccfc50755001e0628035000e0064716802d01fa34240ad8107012100b601c852100f2024c01a819b005a07cc035854d070a022c01e803f032230ec09780e71b5500b60cd86cb18de31c40168dd9089200ac07a80a7006a399c2708d4b00c600cc0808005017500b60538e6709c200ec0c6805b01ea01f46a58f2f011e1b0c3648179204e032a00cc007018a029410b821b003200b471981170336384c05180f51aa100b600380c5014a086c00c80390a26024c016803501ca07cc035854d070a00f403840e5806a38846f780a301ea34da038c3d5080a04ea00cc093006a00dc07e8ced00e22b2c56480390d9602dc06384491f8e334408c8ac5187604842ac8018818f02cc0228123020a04945f2801d0056114c0618ca10c4a1dd2052c007018a00d471380a501fa33dc054c15902b6371c7e38d9e814b148436580351c82024c0cd8dfd014a39bc0548ded01ea3bdc6a18211094e04041248005023e39cc7028f70815300d47208e6f033637f412184a7022102960cd8039012600d40f9806b0a9a0e1404580c9007a0f542028101025e44c46cf4007812600d407b809701f603a40548e271c1214540f9806b1bfa0e1401e80a5000e0392054c0e9012e00d407b8093037e38ac704851503e601ac2a68385007a0f5420280a9018d03a604b803501ee024c7338e2d1c1214540f9806b01e215341c2803d01d20f5420280c681cb352c6a181bf1a8d01ae035841c8127024c07a811b01c9024e0868039012e144c0498f4d20663f1405940e5821a039404b411b806a043408d80fd0126)) (q (ReplayFast.packedGroup 4 0x23c2002c47f000a01bc0a0400585de00340bb8003016212144d6400380060014044854b006a0022000c0030001003600180070009002e0018004801300dc0188084800f00d404e8f210a8a000c01380da8007001c00180ad0172002483b800d00ae002c09e807f07ad002e00480070006002a006c3e1016e11b406b400ba0ee3bdc1f980eb0021002605680b90006002401d801b00260084365815702b2011c01c804d1f8a1f7400a400981ea000c77b80078016001c01c800c800f02b405c80070d96003c1718017001201342348a43026224ba00bc04d002d00360078009000e000c05680b905ca14740068fc502b2055c0234017813a002c014800f001202b405c800700060064172851d075605640ab801720de02dc01a80390baa3f1420381d480331b2c019801580760112005c0ad0172001c005800f800e02b405c8237001e0c2481d8175005d003e05680071e323bfc71a84b11f0a003c05c8237025201dc207801d003e027400a801901a5007e0568007017208dc78c8e350d9612c401a812b00b227ec23d8210803b007405680071f0a003c05c86cb006a07fc01180ad000e3e1400780b9046e07d40698e3500c21b2c00180f50422007c04c83ed00b9007e10b805d1d09007605680071f0a003c05c803a8033173c14581368013) (ReplayFast.packedGroup 1 0x500de00040b58485000a01bc01c8003110900160058007000a00e4472800500720bbc0bb80b108fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29215 : (runProg 6 (evenMask 217) (s29215,get4 s29215 0) p29215).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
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
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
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
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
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
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h46 h56 h64 h72 h76 h80 h103 h104 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29215 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4408 u56 56),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1038,Z5579,Z1038,Z1038⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z6446 u64 64),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R Z2997 u106 106),(R Z7532 u44 44),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u72 Z174 72),(R Z5073 u20 20),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1234,(R Z5807 u56 56),Z1234,Z1234⟩,⟨(R u46 (R u45 Z2337 45) 46),(R Z6620 u104 104),(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,⟨(R u124 Z3297 124),Z7760,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u1 Z408 1),(R Z5218 u56 56),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1488 93),Z6066,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2579 49),(R Z6848 u104 104),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3635⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5369 u20 20) u56 56),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1723,Z6222,Z1723,Z1723⟩,⟨Z2774,(R Z7169 u64 64),Z2774,Z2774⟩,Z4154⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4498 u56 56),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1108,(R Z5637 u106 106),Z1108,Z1108⟩,⟨(R (R (R Z2053 u8 8) u39 39) u56 56),Z6484,(R (R (R Z2053 u8 8) u39 39) u56 56),(R (R (R Z2053 u8 8) u39 39) u56 56)⟩,⟨Z3051,(R Z7571 u44 44),Z3051,Z3051⟩⟩,⟨⟨(R Z268 u8 8),Z5100,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1286 93),Z5868,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u80 Z2480 80),Z6658,(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3328,(R (R (R Z7802 u44 44) u64 64) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z506 u76 76),(R Z5278 u106 106),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1509 29),(R Z6100 u64 64),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2617 113),(R Z6873 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3765⟩,⟨⟨(R Z907 u20 20),(R (R Z5398 u20 20) u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u103 Z1796 103),(R Z6268 u44 44),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2815,Z7251,Z2815,Z2815⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4576 u56 56),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1147,Z5693,Z1147,Z1147⟩,⟨Z2223,Z6556,Z2223,Z2223⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7645 u44 44),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z293,(R Z5134 u56 56),Z293,Z293⟩,⟨(R Z1356 u92 92),Z5994,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2514 113),Z6704,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3465⟩,⟨⟨Z555,(R (R Z5320 u20 20) u106 106),Z555,Z555⟩,⟨(R u29 Z1557 29),(R Z6144 u44 44),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u124 Z2668 124),(R Z6981 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3830⟩,⟨⟨Z934,Z5442,Z934,Z934⟩,⟨Z1837,Z6368,Z1837,Z1837⟩,⟨Z2871,Z7341,Z2871,Z2871⟩,(R Z4270 u20 20)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4667 u106 106),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1196,(R Z5737 u106 106),Z1196,Z1196⟩,⟨(R u109 Z2319 109),Z6588,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7734 u44 44),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),(R Z5172 u106 106),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R Z1409 u92 92),(R Z6026 u64 64),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2532 49),Z6773,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3540⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5345 u20 20) u106 106),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),Z6184,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2743,(R Z7099 u104 104),Z2743,Z2743⟩,Z3882⟩,⟨⟨Z983,(R Z5499 u56 56),Z983,Z983⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6414,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R u113 Z2933 113),(R Z7377 u44 44),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4442 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),Z5593,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2016 103),Z6458,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z3023 u60 60),(R Z7541 u104 104),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u72 Z186 72),(R (R Z5081 u20 20) u106 106),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u72 Z1239 72),(R (R Z5839 u56 56) u106 106),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6628 u64 64) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u124 Z3303 124),(R (R Z7769 u44 44) u104 104),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5243 u56 56),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1492 93),(R Z6074 u44 44),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2589 49),(R (R Z6856 u44 44) u104 104),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3645⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5376 u20 20),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1736,Z6238,Z1736,Z1736⟩,⟨Z2778,Z7179,Z2778,Z2778⟩,(R Z4164 u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4526 u106 106),Z35,Z35⟩,⟨Z1117,Z5646,Z1117,Z1117⟩,⟨(R u109 Z2122 109),(R Z6492 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z3083 124),(R Z7596 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u72 Z275 72),Z5115,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨(R u93 Z1299 93),Z5960,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u49 Z2494 49),(R Z6672 u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3353,(R Z7810 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5294 u56 56) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u93 Z1530 93),Z6114,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R Z6894 u44 44),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,Z3794⟩,⟨⟨Z922,(R Z5410 u20 20),Z922,Z922⟩,⟨(R u103 Z1809 103),Z6276,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u103 Z2821 103),Z7259,(R u103 Z2821 103),(R u103 Z2821 103)⟩,Z4220⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4600,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1158,Z5701,Z1158,Z1158⟩,⟨Z2230,Z6564,Z2230,Z2230⟩,⟨Z3158,(R (R Z7660 u44 44) u104 104),Z3158,Z3158⟩⟩,⟨⟨(R Z321 u8 8),Z5143,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1360,(R Z6002 u44 44),Z1360,Z1360⟩,⟨(R u113 Z2518 113),(R Z6741 u44 44),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3495⟩,⟨⟨(R Z559 u76 76),(R Z5326 u20 20),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1567 29),Z6152,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2673,Z7004,Z2673,Z2673⟩,Z3853⟩,⟨⟨(R Z958 u20 20),Z5459,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1852,Z6380,Z1852,Z1852⟩,⟨Z2879,Z7356,Z2879,Z2879⟩,(R Z4280 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4696 u56 56),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1200,Z5745,Z1200,Z1200⟩,⟨(R u109 Z2323 109),Z6596,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3242,(R Z7742 u104 104),Z3242,Z3242⟩⟩,⟨⟨(R u72 Z380 72),(R Z5179 u56 56),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u28 Z1414 28),Z6034,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u113 Z2552 113),(R Z6799 u44 44),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3585⟩,⟨⟨(R u80 Z708 80),(R Z5351 u20 20),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u80 Z1640 80),Z6198,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2757 u56 56),(R Z7111 u44 44),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z4123⟩,⟨⟨Z1016,(R Z5517 u56 56),Z1016,Z1016⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6422 u44 44),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2952,Z7390,Z2952,Z2952⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4454 u56 56),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),Z5608,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2022 103),(R Z6466 u44 44),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3030 124),(R (R Z7545 u64 64) u104 104),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u65 Z221 65),Z5088,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u72 Z1244 72),(R (R Z5848 u56 56) u106 106),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 Z2421 109),(R Z6636 u44 44),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u124 Z3307 124),(R Z7777 u44 44),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u12 Z460 12),Z5253,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1496 93),Z6082,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2603 113),(R (R Z6862 u64 64) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3691⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5381 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1760 u106 106),Z6246,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2782,(R Z7187 u64 64),Z2782,Z2782⟩,Z4171⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4538 u56 56),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1134,Z5658,Z1134,Z1134⟩,⟨(R (R Z2160 u41 41) u44 44),(R Z6540 u104 104),(R (R Z2160 u41 41) u44 44),(R (R Z2160 u41 41) u44 44)⟩,⟨(R u124 Z3090 124),(R (R Z7611 u64 64) u104 104),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u72 Z285 72),(R Z5120 u106 106),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u28 Z1322 28),Z5968,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u113 Z2506 113),Z6680,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3375,(R (R Z7822 u44 44) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u12 Z518 12),(R Z5303 u56 56),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1534 93),Z6124,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R (R Z2654 u20 20) u56 56) u60 60),(R Z6951 u104 104),(R (R (R Z2654 u20 20) u56 56) u60 60),(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,Z3800⟩,⟨⟨Z926,Z5418,Z926,Z926⟩,⟨Z1821,Z6288,Z1821,Z1821⟩,⟨(R u103 Z2829 103),(R Z7273 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z4232⟩⟩,⟨⟨⟨Z88,Z4616,Z88,Z88⟩,⟨Z1170,(R Z5718 u106 106),Z1170,Z1170⟩,⟨Z2237,(R Z6572 u104 104),Z2237,Z2237⟩,⟨Z3195,(R Z7667 u44 44),Z3195,Z3195⟩⟩,⟨⟨(R u72 Z329 72),Z5148,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨(R u28 Z1370 28),Z6010,(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u49 Z2523 49),(R Z6757 u44 44),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3501⟩,⟨⟨(R Z563 u76 76),(R Z5331 u20 20),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1581 93),Z6164,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2682 49),(R Z7016 u44 44),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3861⟩,⟨⟨Z968,(R Z5469 u56 56),Z968,Z968⟩,⟨Z1859,Z6392,Z1859,Z1859⟩,⟨(R Z2889 u104 104),(R Z7362 u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩,(R (R Z4297 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5057 u20 20),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1226 u8 8) u20 20) u56 56),(R Z5757 u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56),(R (R (R Z1226 u8 8) u20 20) u56 56)⟩,⟨(R (R u109 Z2328 109) u110 110),(R (R Z6604 u44 44) u104 104),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨Z3260,(R Z7749 u44 44),Z3260,Z3260⟩⟩,⟨⟨(R u72 Z385 72),(R Z5188 u56 56),(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R (R u28 (R Z1435 u20 20) 28) u60 60),Z6046,(R (R u28 (R Z1435 u20 20) 28) u60 60),(R (R u28 (R Z1435 u20 20) 28) u60 60)⟩,⟨(R u113 Z2556 113),(R Z6822 u44 44),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3596⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5357 u20 20),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R Z1654 u92 92),(R Z6206 u44 44),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2763,(R Z7138 u44 44),Z2763,Z2763⟩,Z4130⟩,⟨⟨Z1022,Z5526,Z1022,Z1022⟩,⟨Z1940,Z6430,Z1940,Z1940⟩,⟨(R Z2970 u60 60),(R Z7500 u64 64),(R Z2970 u60 60),(R Z2970 u60 60)⟩,Z4370⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4476,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1095,(R Z5618 u106 106),Z1095,Z1095⟩,⟨(R (R u103 Z2026 103) u104 104),Z6474,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨(R u124 Z3034 124),Z7559,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z247,Z5093,Z247,Z247⟩,⟨Z1249,Z5856,Z1249,Z1249⟩,⟨Z2435,(R Z6648 u44 44),Z2435,Z2435⟩,⟨Z3318,(R (R Z7797 u44 44) u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u12 Z475 12),Z5263,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1502 29),Z6090,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2613 113),(R Z6867 u44 44),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3722⟩,⟨⟨Z883,(R (R Z5386 u20 20) u56 56),Z883,Z883⟩,⟨Z1765,Z6258,Z1765,Z1765⟩,⟨Z2786,(R Z7237 u64 64),Z2786,Z2786⟩,Z4182⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4556,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1143,(R Z5676 u56 56),Z1143,Z1143⟩,⟨(R (R (R Z2212 u41 41) u44 44) u47 47),Z6548,(R (R (R Z2212 u41 41) u44 44) u47 47),(R (R (R Z2212 u41 41) u44 44) u47 47)⟩,⟨(R u124 (R Z3101 u92 92) 124),(R Z7622 u64 64),(R u124 (R Z3101 u92 92) 124),(R u124 (R Z3101 u92 92) 124)⟩⟩,⟨⟨(R u72 Z289 72),Z5125,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1350,Z5982,Z1350,Z1350⟩,⟨(R u113 Z2510 113),Z6690,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3434,Z7835,Z3434,Z3434⟩⟩,⟨⟨Z531,(R Z5314 u20 20),Z531,Z531⟩,⟨Z1553,Z6136,Z1553,Z1553⟩,⟨(R u124 Z2662 124),(R Z6970 u64 64),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3818⟩,⟨⟨Z930,(R Z5436 u106 106),Z930,Z930⟩,⟨Z1828,Z6354,Z1828,Z1828⟩,⟨Z2835,(R Z7312 u104 104),Z2835,Z2835⟩,(R Z4256 u20 20)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4655 u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1183,(R Z5732 u106 106),Z1183,Z1183⟩,⟨(R u124 Z2276 124),Z6580,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3207 u110 110),Z7680,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u72 Z334 72),(R Z5158 u106 106),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1403,Z6018,Z1403,Z1403⟩,⟨(R u49 Z2528 49),Z6769,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3527⟩,⟨⟨(R u28 (R u12 Z573 12) 28),(R Z5340 u20 20),(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R u93 Z1591 93),Z6172,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2719 113),(R Z7030 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3874⟩,⟨⟨Z979,Z5479,Z979,Z979⟩,⟨(R Z1866 u104 104),Z6402,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2893,(R (R Z7370 u44 44) u104 104),Z2893,Z2893⟩,(R Z4310 u20 20)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5066 u106 106),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u72 Z1230 72),(R Z5784 u56 56),(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨(R u46 (R u45 Z2333 45) 46),(R Z6612 u104 104),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,⟨Z3293,(R (R Z7753 u44 44) u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),(R Z5202 u20 20),(R u80 (R u72 Z393 72) 80),(R u80 (R u72 Z393 72) 80)⟩,⟨(R u93 Z1484 93),Z6054,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2575,Z6842,Z2575,Z2575⟩,Z3617⟩,⟨⟨Z776,(R Z5363 u20 20),Z776,Z776⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6214,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2770,(R Z7154 u44 44),Z2770,Z2770⟩,Z4142⟩,⟨⟨Z1031,Z5542,Z1031,Z1031⟩,⟨Z1957,Z6438,Z1957,Z1957⟩,⟨(R u124 Z2983 124),(R Z7511 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩,Z4384⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4422,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1039 u92 92),Z5580,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R Z1975 u110 110),(R Z6448 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2999,Z7534,Z2999,Z2999⟩⟩,⟨⟨(R u72 Z179 72),(R Z5075 u20 20),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u72 Z1235 72),Z5809,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z6622 u104 104),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,⟨Z3299,Z7761,Z3299,Z3299⟩⟩,⟨⟨(R u65 Z434 65),Z5230,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1489 93),Z6068,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2586 49),(R Z6849 u44 44),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3639⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5372 u20 20),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1733,Z6224,Z1733,Z1733⟩,⟨Z2775,Z7175,Z2775,Z2775⟩,Z4156⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4500 u56 56),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1111,Z5641,Z1111,Z1111⟩,⟨(R (R (R Z2054 u8 8) u39 39) u56 56),Z6486,(R (R (R Z2054 u8 8) u39 39) u56 56),(R (R (R Z2054 u8 8) u39 39) u56 56)⟩,⟨(R u124 Z3079 124),Z7576,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z269 u8 8),Z5102,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1287 93),Z5954,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2482 u104 104) u110 110),Z6660,(R (R Z2482 u104 104) u110 110),(R (R Z2482 u104 104) u110 110)⟩,⟨Z3333,(R Z7803 u104 104),Z3333,Z3333⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z5279,(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u93 Z1527 93),Z6102,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2626,Z6876,Z2626,Z2626⟩,Z3767⟩,⟨⟨Z908,(R (R (R Z5399 u20 20) u56 56) u106 106),Z908,Z908⟩,⟨(R u103 Z1797 103),Z6270,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u103 Z2816 103),(R Z7256 u64 64),(R u103 Z2816 103),(R u103 Z2816 103)⟩,Z4206⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4588,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1148,(R Z5694 u56 56),Z1148,Z1148⟩,⟨Z2224,Z6558,Z2224,Z2224⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7651 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z298,Z5137,Z298,Z298⟩,⟨(R Z1357 u92 92),Z5996,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2515 113),(R Z6708 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3488⟩,⟨⟨Z556,(R Z5321 u20 20),Z556,Z556⟩,⟨(R u29 Z1564 29),Z6146,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u124 Z2669 124),(R Z6994 u44 44),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3843⟩,⟨⟨Z936,Z5443,Z936,Z936⟩,⟨Z1846,(R Z6374 u44 44),Z1846,Z1846⟩,⟨Z2873,Z7353,Z2873,Z2873⟩,(R Z4276 u20 20)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4668 u106 106),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1197,(R Z5739 u56 56),Z1197,Z1197⟩,⟨(R u109 Z2320 109),Z6590,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z7735,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z343,(R Z5173 u106 106),Z343,Z343⟩,⟨(R Z1410 u92 92),(R Z6028 u64 64),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u113 Z2549 113),Z6774,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3545⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5347 u20 20),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1604,Z6186,Z1604,Z1604⟩,⟨Z2754,(R Z7100 u44 44),Z2754,Z2754⟩,Z3885⟩,⟨⟨Z985,Z5501,Z985,Z985⟩,⟨(R u109 Z1905 109),Z6416,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2939 113),(R Z7378 u44 44),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4326⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4448,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),(R Z5601 u106 106),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2019 103),Z6460,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z3026 124),(R Z7542 u104 104),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z191 u76 76),(R Z5082 u20 20),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1240,(R Z5841 u106 106),Z1240,Z1240⟩,⟨(R u109 Z2411 109),(R Z6630 u44 44),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3304,(R Z7770 u104 104),Z3304,Z3304⟩⟩,⟨⟨(R u65 Z447 65),Z5245,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1493 93),(R Z6076 u44 44),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2590 49),(R Z6857 u104 104),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3649⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z5377 u20 20),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1737,Z6240,Z1737,Z1737⟩,⟨Z2779,(R Z7180 u104 104),Z2779,Z2779⟩,Z4166⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4527 u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,(R Z5648 u56 56),Z1119,Z1119⟩,⟨(R u109 Z2128 109),Z6534,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u124 Z3084 124),(R Z7598 u44 44),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u72 Z276 72),Z5116,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1307,Z5962,Z1307,Z1307⟩,⟨(R u49 Z2497 49),Z6674,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3357,(R (R Z7811 u64 64) u104 104),Z3357,Z3357⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z5296 u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u93 Z1531 93),Z6118,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R (R Z2651 u20 20) u56 56),Z6901,(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩,Z3795⟩,⟨⟨Z923,(R Z5411 u20 20),Z923,Z923⟩,⟨Z1815,Z6278,Z1815,Z1815⟩,⟨Z2822,(R (R Z7265 u44 44) u104 104),Z2822,Z2822⟩,(R Z4227 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4604,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1160,Z5708,Z1160,Z1160⟩,⟨Z2233,(R Z6566 u64 64),Z2233,Z2233⟩,⟨(R u46 Z3175 46),(R Z7661 u104 104),(R u46 Z3175 46),(R u46 Z3175 46)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R Z5144 u56 56),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨(R u28 Z1363 28),(R Z6004 u44 44),(R u28 Z1363 28),(R u28 Z1363 28)⟩,⟨(R u113 Z2519 113),Z6754,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3496⟩,⟨⟨(R Z560 u76 76),(R Z5327 u20 20),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1568 29),Z6154,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u124 Z2674 124),(R (R Z7009 u44 44) u104 104),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3854⟩,⟨⟨(R Z959 u20 20),(R Z5460 u56 56),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1853,Z6382,Z1853,Z1853⟩,⟨Z2881,Z7357,Z2881,Z2881⟩,(R (R Z4288 u20 20) u106 106)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4703,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,Z5746,Z1201,Z1201⟩,⟨(R u109 Z2324 109),(R Z6598 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3246,(R Z7746 u104 104),Z3246,Z3246⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5183 u56 56),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u28 (R u12 Z1416 12) 28),Z6036,(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u113 Z2553 113),Z6809,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3589⟩,⟨⟨Z714,(R Z5352 u20 20),Z714,Z714⟩,⟨(R u80 Z1642 80),Z6200,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R Z2758 u56 56),(R Z7117 u64 64),(R Z2758 u56 56),(R Z2758 u56 56)⟩,Z4124⟩,⟨⟨Z1018,Z5519,Z1018,Z1018⟩,⟨Z1924,(R Z6424 u44 44),Z1924,Z1924⟩,⟨Z2953,(R Z7391 u64 64),Z2953,Z2953⟩,Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4466,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),(R Z5613 u56 56),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2023 103),(R Z6468 u44 44),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u124 Z3031 124),(R Z7546 u44 44),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u65 Z226 65),Z5089,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1245,(R Z5852 u106 106),Z1245,Z1245⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6638 u44 44),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u124 Z3308 124),(R (R Z7781 u44 44) u64 64),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩,⟨⟨Z466,(R Z5254 u56 56),Z466,Z466⟩,⟨(R u93 Z1497 93),Z6084,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2604 113),(R Z6863 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3694⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5383 u20 20) u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1761,Z6248,Z1761,Z1761⟩,⟨Z2783,(R Z7207 u104 104),Z2783,Z2783⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4540 u56 56),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1136,(R Z5659 u56 56),Z1136,Z1136⟩,⟨Z2189,(R Z6542 u44 44),Z2189,Z2189⟩,⟨(R u124 Z3092 124),(R Z7612 u44 44),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u72 Z286 72),Z5121,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u28 Z1323 28),Z5974,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u113 Z2507 113),Z6682,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3378,(R Z7825 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u12 Z519 12),Z5305,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1535 93),Z6130,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u124 Z2659 124),(R Z6952 u44 44),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3811⟩,⟨⟨Z927,Z5422,Z927,Z927⟩,⟨Z1822,(R Z6292 u64 64),Z1822,Z1822⟩,⟨(R u103 Z2830 103),(R (R Z7277 u44 44) u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z4248⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1172,Z5720,Z1172,Z1172⟩,⟨Z2238,(R Z6574 u44 44),Z2238,Z2238⟩,⟨Z3199,(R Z7668 u44 44),Z3199,Z3199⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z5150 u106 106),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1376,Z6012,Z1376,Z1376⟩,⟨(R u49 Z2524 49),Z6758,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3503⟩,⟨⟨Z564,(R Z5334 u20 20),Z564,Z564⟩,⟨(R u93 Z1582 93),(R Z6166 u64 64),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2708 113),(R Z7017 u44 44),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3866⟩,⟨⟨Z970,Z5472,Z970,Z970⟩,⟨Z1860,Z6396,Z1860,Z1860⟩,⟨(R Z2890 u104 104),(R Z7363 u44 44),(R Z2890 u104 104),(R Z2890 u104 104)⟩,(R (R Z4298 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5060,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1227 u8 8) u20 20) u56 56),(R Z5769 u106 106),(R (R (R Z1227 u8 8) u20 20) u56 56),(R (R (R Z1227 u8 8) u20 20) u56 56)⟩,⟨(R u46 (R u45 Z2330 45) 46),(R Z6606 u104 104),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,⟨Z3261,(R Z7750 u44 44),Z3261,Z3261⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),(R Z5189 u56 56),(R u80 (R u72 Z387 72) 80),(R u80 (R u72 Z387 72) 80)⟩,⟨(R u29 Z1473 29),Z6048,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2557 113),Z6839,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3613⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),(R Z5358 u20 20),(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6208 u44 44),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2764,(R (R Z7145 u44 44) u104 104),Z2764,Z2764⟩,Z4134⟩,⟨⟨Z1025,Z5527,Z1025,Z1025⟩,⟨(R u46 Z1941 46),Z6432,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨(R u124 Z2973 124),Z7503,(R u124 Z2973 124),(R u124 Z2973 124)⟩,Z4374⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4486 u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1101,(R Z5633 u106 106),Z1101,Z1101⟩,⟨(R (R u103 Z2027 103) u104 104),Z6476,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u124 Z3035 124),(R Z7560 u64 64),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z255,(R Z5095 u106 106),Z255,Z255⟩,⟨Z1254,(R Z5858 u56 56),Z1254,Z1254⟩,⟨(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R Z6652 u44 44) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u44 44) u47 47) u64 64)⟩,⟨Z3319,(R (R Z7798 u44 44) u104 104),Z3319,Z3319⟩⟩,⟨⟨Z478,(R Z5264 u56 56),Z478,Z478⟩,⟨(R u29 Z1503 29),Z6092,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2614 113),(R (R Z6868 u44 44) u64 64),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3756⟩,⟨⟨(R Z904 u20 20),(R Z5388 u20 20),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1773,Z6260,Z1773,Z1773⟩,⟨Z2787,Z7248,Z2787,Z2787⟩,Z4184⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4564 u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1144,(R Z5687 u106 106),Z1144,Z1144⟩,⟨Z2217,Z6550,Z2217,Z2217⟩,⟨(R u124 (R Z3102 u92 92) 124),Z7625,(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z290,Z5126,Z290,Z290⟩,⟨Z1353,Z5984,Z1353,Z1353⟩,⟨(R u113 Z2511 113),Z6692,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3460,Z7844,Z3460,Z3460⟩⟩,⟨⟨Z550,(R Z5315 u20 20),Z550,Z550⟩,⟨(R u29 Z1554 29),(R Z6138 u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u124 Z2663 124),Z6973,(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3821⟩,⟨⟨Z931,Z5438,Z931,Z931⟩,⟨Z1830,Z6356,Z1830,Z1830⟩,⟨Z2867,Z7320,Z2867,Z2867⟩,(R Z4258 u20 20)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4656 u106 106),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1184,(R Z5733 u106 106),Z1184,Z1184⟩,⟨(R u124 Z2285 124),Z6582,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z3208 u110 110),(R Z7684 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z5159,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨Z1406,Z6020,Z1406,Z1406⟩,⟨(R u49 Z2529 49),Z6770,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3528⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z5341 u20 20),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R u93 Z1592 93),Z6178,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2731,(R Z7033 u64 64),Z2731,Z2731⟩,Z3875⟩,⟨⟨Z980,(R (R Z5490 u56 56) u106 106),Z980,Z980⟩,⟨(R Z1867 u104 104),Z6404,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u49 Z2895 49),(R Z7371 u104 104),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4314⟩⟩,⟨⟨⟨Z141,Z5067,Z141,Z141⟩,⟨Z1231,(R Z5797 u106 106),Z1231,Z1231⟩,⟨(R u46 (R u45 Z2334 45) 46),(R Z6614 u104 104),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,⟨Z3294,Z7754,Z3294,Z3294⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),(R Z5203 u20 20),(R u80 (R u72 Z396 72) 80),(R u80 (R u72 Z396 72) 80)⟩,⟨(R u93 Z1485 93),Z6056,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2576 49),Z6843,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3620⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z5364 u20 20),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6216,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2771,(R (R Z7157 u44 44) u64 64),Z2771,Z2771⟩,Z4146⟩,⟨⟨Z1034,(R (R Z5568 u56 56) u106 106),Z1034,Z1034⟩,⟨Z1969,Z6440,Z1969,Z1969⟩,⟨(R u124 Z2985 124),(R Z7523 u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩,Z4386⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4426,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1040 u92 92),Z5588,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R (R Z1976 u104 104) u110 110),Z6454,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3015,(R (R Z7539 u44 44) u104 104),Z3015,Z3015⟩⟩,⟨⟨(R u72 Z180 72),(R Z5077 u20 20),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1236,(R Z5812 u56 56),Z1236,Z1236⟩,⟨(R u46 (R u45 Z2339 45) 46),(R Z6624 u104 104),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,⟨(R u124 Z3301 124),(R Z7762 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u65 Z440 65),Z5237,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1490 93),(R Z6070 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2587 49),Z6850,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3641⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z5373 u20 20),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1734,Z6228,Z1734,Z1734⟩,⟨Z2776,Z7176,Z2776,Z2776⟩,(R Z4162 u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4510,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1112,(R Z5643 u56 56),Z1112,Z1112⟩,⟨(R (R Z2056 u8 8) u56 56),Z6488,(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u124 Z3080 124),(R Z7577 u64 64),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z270 u8 8),Z5104,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1292 93),Z5956,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u49 Z2490 49),Z6664,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3351,(R Z7806 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5280,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u93 Z1528 93),Z6106,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2628,(R Z6877 u64 64),Z2628,Z2628⟩,Z3774⟩,⟨⟨Z920,(R (R Z5401 u20 20) u106 106),Z920,Z920⟩,⟨Z1799,Z6272,Z1799,Z1799⟩,⟨Z2818,(R Z7257 u104 104),Z2818,Z2818⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4595 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1154,(R Z5698 u56 56),Z1154,Z1154⟩,⟨Z2225,Z6560,Z2225,Z2225⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7653 u44 44),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z300,Z5138,Z300,Z300⟩,⟨Z1358,(R Z5998 u104 104),Z1358,Z1358⟩,⟨(R u113 Z2516 113),(R Z6712 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3489⟩,⟨⟨Z557,(R Z5322 u20 20),Z557,Z557⟩,⟨(R u29 Z1565 29),Z6148,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u124 Z2671 124),(R Z7000 u64 64),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3850⟩,⟨⟨Z953,(R Z5447 u106 106),Z953,Z953⟩,⟨Z1847,(R Z6376 u44 44),Z1847,Z1847⟩,⟨Z2875,(R Z7354 u104 104),Z2875,Z2875⟩,(R Z4277 u20 20)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4694 u56 56),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1198,Z5741,Z1198,Z1198⟩,⟨(R u109 Z2321 109),Z6592,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7740 u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z5174 u56 56) u106 106),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R Z1411 u92 92),Z6030,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u113 Z2550 113),(R Z6778 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3546⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5348 u20 20) u56 56),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1606,Z6194,Z1606,Z1606⟩,⟨(R Z2755 u56 56),(R Z7106 u64 64),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3886⟩,⟨⟨Z986,Z5502,Z986,Z986⟩,⟨(R u109 Z1906 109),(R Z6418 u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2942,(R (R Z7382 u44 44) u64 64),Z2942,Z2942⟩,Z4330⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4451,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z5603,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2020 103),(R Z6462 u104 104),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u124 Z3028 124),(R Z7543 u104 104),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z194,(R Z5083 u20 20),Z194,Z194⟩,⟨Z1242,(R (R Z5843 u56 56) u106 106),Z1242,Z1242⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z6632 u44 44),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3305,(R (R Z7775 u64 64) u104 104),Z3305,Z3305⟩⟩,⟨⟨Z455,Z5247,Z455,Z455⟩,⟨(R u93 Z1494 93),Z6078,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2591 49),(R Z6858 u104 104),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3651⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5378 u20 20) u56 56),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1751,Z6242,Z1751,Z1751⟩,⟨Z2780,(R Z7181 u44 44),Z2780,Z2780⟩,Z4167⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4535,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1125,Z5652,Z1125,Z1125⟩,⟨(R Z2133 u106 106),Z6536,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u124 Z3086 124),(R (R Z7605 u44 44) u104 104),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u72 Z277 72),Z5117,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 Z1311 28),Z5964,(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u49 Z2499 49),Z6676,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3359,(R (R Z7814 u64 64) u104 104),Z3359,Z3359⟩⟩,⟨⟨Z512,Z5298,Z512,Z512⟩,⟨(R u93 Z1532 93),Z6120,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z6925 u44 44),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,Z3797⟩,⟨⟨Z924,(R (R Z5413 u20 20) u56 56),Z924,Z924⟩,⟨Z1818,Z6280,Z1818,Z1818⟩,⟨(R u103 Z2823 103),(R Z7266 u104 104),(R u103 Z2823 103),(R u103 Z2823 103)⟩,(R Z4228 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4606 u56 56),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1165,(R Z5710 u106 106),Z1165,Z1165⟩,⟨Z2235,(R Z6568 u64 64),Z2235,Z2235⟩,⟨Z3176,(R Z7662 u104 104),Z3176,Z3176⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z5146,(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u28 Z1368 28),Z6006,(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u113 Z2521 113),Z6755,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3498⟩,⟨⟨(R Z561 u76 76),(R Z5328 u20 20),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u29 Z1569 29),Z6156,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2677,(R Z7011 u104 104),Z2677,Z2677⟩,Z3855⟩,⟨⟨(R Z960 u20 20),Z5464,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1854,Z6384,Z1854,Z1854⟩,⟨Z2884,Z7360,Z2884,Z2884⟩,(R Z4290 u20 20)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4704,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1203,(R Z5748 u56 56),Z1203,Z1203⟩,⟨(R u109 Z2325 109),(R Z6600 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3258,(R (R Z7747 u64 64) u104 104),Z3258,Z3258⟩⟩,⟨⟨(R u72 Z382 72),Z5185,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u28 (R u12 Z1419 12) 28),Z6038,(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u113 Z2554 113),(R Z6811 u44 44),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3591⟩,⟨⟨(R Z722 u110 110),(R Z5353 u20 20),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u80 Z1648 80),(R Z6202 u104 104),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R Z2760 u56 56),(R Z7130 u44 44),(R Z2760 u56 56),(R Z2760 u56 56)⟩,(R Z4126 u20 20)⟩,⟨⟨Z1019,Z5522,Z1019,Z1019⟩,⟨Z1936,Z6426,Z1936,Z1936⟩,⟨Z2965,(R Z7493 u104 104),Z2965,Z2965⟩,(R Z4342 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4470,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),Z5615,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6470,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨(R u124 Z3032 124),(R Z7547 u44 44),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u65 Z232 65),Z5091,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u72 Z1246 72),(R Z5853 u56 56),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6640 u44 44),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3314,(R Z7786 u64 64),Z3314,Z3314⟩⟩,⟨⟨(R u12 Z471 12),Z5257,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1498 93),Z6086,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2605 113),(R Z6864 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3708⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5384 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1762 u106 106),Z6254,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2784,(R Z7231 u44 44),Z2784,Z2784⟩,(R Z4174 u56 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4546,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1140,Z5674,Z1140,Z1140⟩,⟨Z2209,(R Z6544 u44 44),Z2209,Z2209⟩,⟨(R u124 Z3095 124),(R Z7614 u44 44),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u72 Z287 72),Z5122,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1327,Z5978,Z1327,Z1327⟩,⟨(R u113 Z2508 113),Z6684,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3382,(R (R Z7829 u44 44) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z522 12),Z5306,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u93 Z1536 93),Z6132,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2660,(R Z6958 u64 64),Z2660,Z2660⟩,Z3813⟩,⟨⟨Z928,Z5433,Z928,Z928⟩,⟨Z1824,Z6350,Z1824,Z1824⟩,⟨(R u103 Z2832 103),(R Z7282 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,(R Z4253 u20 20)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4651 u106 106),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1180,Z5723,Z1180,Z1180⟩,⟨Z2241,(R Z6576 u44 44),Z2241,Z2241⟩,⟨(R Z3205 u110 110),(R Z7669 u44 44),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u72 Z332 72),Z5152,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1380,Z6014,Z1380,Z1380⟩,⟨(R u49 Z2525 49),(R Z6763 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3505⟩,⟨⟨(R u12 Z567 12),(R Z5335 u20 20),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1583 93),(R Z6168 u64 64),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2713 113),Z7022,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3868⟩,⟨⟨Z971,(R Z5474 u106 106),Z971,Z971⟩,⟨Z1864,(R Z6398 u64 64),Z1864,Z1864⟩,⟨(R Z2891 u104 104),Z7364,(R Z2891 u104 104),(R Z2891 u104 104)⟩,(R (R Z4300 u20 20) u56 56)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5061,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1228,(R Z5772 u106 106),Z1228,Z1228⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z6608 u104 104),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,⟨(R u124 Z3291 124),(R Z7751 u44 44),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5196 u20 20),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u29 Z1477 29),Z6050,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2558 113),(R Z6840 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3614⟩,⟨⟨(R u80 Z755 80),(R (R Z5359 u20 20) u56 56),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6210,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2768,(R Z7148 u104 104),Z2768,Z2768⟩,Z4136⟩,⟨⟨Z1027,(R Z5528 u56 56),Z1027,Z1027⟩,⟨Z1943,Z6434,Z1943,Z1943⟩,⟨(R u124 Z2976 124),(R Z7504 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩,Z4376⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4492,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1102,(R (R Z5634 u56 56) u106 106),Z1102,Z1102⟩,⟨(R (R u103 Z2028 103) u104 104),Z6478,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z3038,(R Z7563 u64 64),Z3038,Z3038⟩⟩,⟨⟨Z256,Z5097,Z256,Z256⟩,⟨(R u29 Z1255 29),(R Z5864 u56 56),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u80 Z2468 80),Z6654,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨Z3320,(R (R Z7800 u44 44) u104 104),Z3320,Z3320⟩⟩,⟨⟨Z491,Z5266,Z491,Z491⟩,⟨(R u29 Z1504 29),Z6094,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2615 113),Z6869,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3758⟩,⟨⟨(R Z905 u20 20),(R Z5389 u20 20),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R Z1788 u39 39),(R Z6262 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2805,(R Z7249 u104 104),Z2805,Z2805⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4568,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1145,(R (R Z5689 u56 56) u106 106),Z1145,Z1145⟩,⟨Z2219,Z6552,Z2219,Z2219⟩,⟨(R u124 (R Z3103 u92 92) 124),(R Z7626 u64 64),(R u124 (R Z3103 u92 92) 124),(R u124 (R Z3103 u92 92) 124)⟩⟩,⟨⟨Z291,Z5127,Z291,Z291⟩,⟨(R Z1354 u92 92),Z5990,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2512 113),Z6696,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3462,Z7846,Z3462,Z3462⟩⟩,⟨⟨Z551,(R Z5317 u20 20),Z551,Z551⟩,⟨(R u29 Z1555 29),(R Z6140 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u124 Z2665 124),(R Z6974 u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3823⟩,⟨⟨Z932,(R Z5439 u56 56),Z932,Z932⟩,⟨Z1831,Z6362,Z1831,Z1831⟩,⟨Z2868,Z7322,Z2868,Z2868⟩,(R Z4262 u20 20)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4659 u56 56) u106 106),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1193,(R (R Z5734 u56 56) u106 106),Z1193,Z1193⟩,⟨(R (R Z2290 u76 76) u106 106),Z6584,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R Z3209 u110 110),(R Z7687 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z5160,(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R Z1407 u92 92),Z6022,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2530 49),(R Z6771 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3531⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z5342 u20 20),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u93 Z1593 93),Z6180,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2734,(R Z7061 u44 44),Z2734,Z2734⟩,Z3880⟩,⟨⟨Z981,(R Z5492 u106 106),Z981,Z981⟩,⟨(R Z1869 u104 104),Z6410,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2921 113),(R Z7372 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4316⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R Z5069 u56 56),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨Z1232,(R (R Z5798 u56 56) u106 106),Z1232,Z1232⟩,⟨(R u46 (R u45 Z2335 45) 46),(R Z6616 u104 104),(R u46 (R u45 Z2335 45) 46),(R u46 (R u45 Z2335 45) 46)⟩,⟨(R u124 Z3295 124),Z7757,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z5212,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨(R u93 Z1486 93),Z6062,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2577 49),Z6846,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3632⟩,⟨⟨(R u80 Z806 80),(R (R Z5366 u20 20) u106 106),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6218,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2772,Z7165,Z2772,Z2772⟩,Z4147⟩,⟨⟨(R Z1036 u92 92),(R Z5570 u106 106),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6442,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u124 Z2987 124),(R Z7524 u44 44),(R u124 Z2987 124),(R u124 Z2987 124)⟩,Z4388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4430,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1041 u92 92),(R Z5591 u106 106),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u103 Z2015 103),Z6456,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z3018,(R Z7540 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z183,(R Z5079 u20 20),Z183,Z183⟩,⟨(R u72 Z1237 72),(R Z5838 u106 106),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 Z2409 109),(R (R Z6626 u64 64) u104 104),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u124 Z3302 124),(R Z7765 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u65 Z441 65),Z5242,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1491 93),(R Z6072 u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2588 49),(R Z6855 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3642⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5375 u20 20) u106 106),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1735,(R Z6232 u64 64),Z1735,Z1735⟩,⟨Z2777,Z7178,Z2777,Z2777⟩,(R Z4163 u106 106)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4516,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z5645,Z1114,Z1114⟩,⟨(R u109 Z2121 109),(R Z6490 u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z3081 124),(R Z7590 u44 44),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z271 u8 8),(R Z5108 u106 106),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R u93 Z1293 93),Z5958,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u49 Z2491 49),Z6668,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3352,(R (R Z7807 u64 64) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z5293 u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u93 Z1529 93),Z6108,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6880 u64 64),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3793⟩,⟨⟨Z921,(R (R Z5408 u20 20) u56 56),Z921,Z921⟩,⟨(R u103 Z1808 103),Z6274,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2819 103),(R Z7258 u44 44),(R u103 Z2819 103),(R u103 Z2819 103)⟩,Z4216⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4596 u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1155,Z5700,Z1155,Z1155⟩,⟨Z2229,Z6562,Z2229,Z2229⟩,⟨(R u109 (R u93 Z3151 93) 109),Z7655,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z317,(R Z5141 u106 106),Z317,Z317⟩,⟨(R Z1359 u92 92),(R Z6000 u104 104),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2517 113),(R Z6724 u44 44),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3491⟩,⟨⟨Z558,(R (R Z5323 u20 20) u56 56),Z558,Z558⟩,⟨(R u29 Z1566 29),Z6150,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u124 Z2672 124),(R Z7002 u44 44),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3852⟩,⟨⟨(R Z957 u20 20),Z5449,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1848,Z6378,Z1848,Z1848⟩,⟨Z2877,(R Z7355 u44 44),Z2877,Z2877⟩,(R Z4278 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4695 u56 56),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1199,(R Z5743 u56 56),Z1199,Z1199⟩,⟨(R u109 Z2322 109),Z6594,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7741 u44 44) u104 104),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u103 Z346 103),(R Z5176 u106 106),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1412,Z6032,Z1412,Z1412⟩,⟨(R u113 Z2551 113),(R Z6798 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3547⟩,⟨⟨Z671,(R Z5350 u20 20),Z671,Z671⟩,⟨(R (R Z1630 u16 16) u64 64),Z6196,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R Z2756 u56 56),(R Z7110 u104 104),(R Z2756 u56 56),(R Z2756 u56 56)⟩,Z4122⟩,⟨⟨Z988,Z5516,Z988,Z988⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6420 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2946,(R Z7387 u64 64),Z2946,Z2946⟩,Z4332⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4452,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z5606,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2021 103),(R Z6464 u104 104),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 Z3029 124),(R Z7544 u104 104),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z5084 u20 20) u56 56),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u72 Z1243 72),(R Z5845 u106 106),(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u109 Z2420 109),(R Z6634 u44 44),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3306,(R Z7776 u44 44),Z3306,Z3306⟩⟩,⟨⟨Z459,Z5249,Z459,Z459⟩,⟨(R u93 Z1495 93),Z6080,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2602 113),(R Z6861 u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3689⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5380 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1759 u106 106),Z6244,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2781,Z7182,Z2781,Z2781⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4536,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1133,(R Z5656 u106 106),Z1133,Z1133⟩,⟨Z2156,(R Z6538 u104 104),Z2156,Z2156⟩,⟨(R u124 Z3089 124),(R Z7608 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u72 Z284 72),Z5118,(R u72 Z284 72),(R u72 Z284 72)⟩,⟨(R u28 Z1321 28),Z5966,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u49 Z2505 49),Z6678,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3373,(R Z7818 u44 44),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z513 12),(R Z5299 u56 56),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1533 93),Z6122,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R (R Z2653 u20 20) u56 56) u60 60),Z6950,(R (R (R Z2653 u20 20) u56 56) u60 60),(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,Z3799⟩,⟨⟨Z925,(R Z5417 u20 20),Z925,Z925⟩,⟨Z1819,Z6284,Z1819,Z1819⟩,⟨(R u103 Z2827 103),(R (R Z7271 u64 64) u104 104),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z4230⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4608 u56 56),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1167,Z5712,Z1167,Z1167⟩,⟨Z2236,(R Z6570 u104 104),Z2236,Z2236⟩,⟨(R (R Z3180 u61 61) u64 64),(R Z7663 u104 104),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u72 Z328 72),Z5147,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u28 Z1369 28),Z6008,(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨Z2522,(R Z6756 u104 104),Z2522,Z2522⟩,Z3500⟩,⟨⟨(R Z562 u76 76),(R Z5330 u20 20),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1580 93),Z6162,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2681,(R (R Z7015 u64 64) u104 104),Z2681,Z2681⟩,Z3857⟩,⟨⟨Z967,(R Z5466 u106 106),Z967,Z967⟩,⟨Z1858,Z6386,Z1858,Z1858⟩,⟨(R Z2887 u104 104),(R Z7361 u64 64),(R Z2887 u104 104),(R Z2887 u104 104)⟩,(R Z4294 u20 20)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4714 u56 56),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1224 u8 8) u20 20) u56 56),(R Z5754 u106 106),(R (R (R Z1224 u8 8) u20 20) u56 56),(R (R (R Z1224 u8 8) u20 20) u56 56)⟩,⟨(R u109 Z2326 109),(R (R Z6602 u44 44) u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3259,(R Z7748 u44 44),Z3259,Z3259⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z5186,(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u28 (R u12 Z1425 12) 28),Z6040,(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u113 Z2555 113),(R Z6817 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3594⟩,⟨⟨Z724,(R Z5354 u20 20),Z724,Z724⟩,⟨(R u80 Z1652 80),(R Z6204 u104 104),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2762,(R Z7136 u64 64),Z2762,Z2762⟩,(R Z4128 u20 20)⟩,⟨⟨Z1021,Z5523,Z1021,Z1021⟩,⟨Z1937,Z6428,Z1937,Z1937⟩,⟨(R Z2968 u60 60),(R Z7494 u44 44),(R Z2968 u60 60),(R Z2968 u60 60)⟩,(R Z4354 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4474,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1091,Z5616,Z1091,Z1091⟩,⟨(R (R u103 Z2025 103) u104 104),Z6472,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u124 Z3033 124),(R (R Z7551 u44 44) u64 64),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z244,Z5092,Z244,Z244⟩,⟨(R u72 Z1247 72),Z5855,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u109 Z2424 109),(R Z6644 u44 44),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3317,Z7789,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z472 12),Z5262,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1499 93),Z6088,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2612 113),(R Z6865 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3719⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5385 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1763 u106 106),Z6256,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2785,Z7235,Z2785,Z2785⟩,(R Z4175 u56 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4553,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1142,Z5675,Z1142,Z1142⟩,⟨(R (R (R Z2211 u41 41) u44 44) u47 47),Z6546,(R (R (R Z2211 u41 41) u44 44) u47 47),(R (R (R Z2211 u41 41) u44 44) u47 47)⟩,⟨(R u124 (R Z3100 u92 92) 124),(R (R Z7617 u44 44) u64 64),(R u124 (R Z3100 u92 92) 124),(R u124 (R Z3100 u92 92) 124)⟩⟩,⟨⟨(R u72 Z288 72),(R Z5123 u56 56),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1341,Z5980,Z1341,Z1341⟩,⟨(R u113 Z2509 113),(R Z6688 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3385,(R (R Z7831 u44 44) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z524,(R Z5313 u20 20),Z524,Z524⟩,⟨Z1552,Z6134,Z1552,Z1552⟩,⟨Z2661,(R Z6964 u44 44),Z2661,Z2661⟩,Z3816⟩,⟨⟨Z929,Z5434,Z929,Z929⟩,⟨Z1825,Z6352,Z1825,Z1825⟩,⟨(R u103 Z2833 103),Z7285,(R u103 Z2833 103),(R u103 Z2833 103)⟩,(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4654 u106 106),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,Z5724,Z1181,Z1181⟩,⟨(R u124 Z2274 124),Z6578,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3206,(R (R Z7672 u44 44) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z5155,(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1400,Z6016,Z1400,Z1400⟩,⟨(R u49 Z2526 49),Z6766,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3506⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R Z5339 u20 20),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨(R u93 Z1590 93),Z6170,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2714 113),Z7029,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3873⟩,⟨⟨Z972,(R Z5477 u56 56),Z972,Z972⟩,⟨(R Z1865 u104 104),(R Z6400 u64 64),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2892 u104 104),(R Z7369 u64 64),(R Z2892 u104 104),(R Z2892 u104 104)⟩,(R Z4306 u20 20)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5062,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1229,Z5781,Z1229,Z1229⟩,⟨(R u46 (R u45 Z2332 45) 46),(R Z6610 u104 104),(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,⟨Z3292,(R Z7752 u44 44),Z3292,Z3292⟩⟩,⟨⟨(R u72 Z391 72),(R Z5199 u20 20),(R u72 Z391 72),(R u72 Z391 72)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6052,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨Z2574,(R Z6841 u44 44),Z2574,Z2574⟩,Z3615⟩,⟨⟨(R u80 Z757 80),(R Z5361 u20 20),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6212,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2769,(R (R Z7151 u64 64) u104 104),Z2769,Z2769⟩,Z4138⟩,⟨⟨Z1028,(R Z5535 u106 106),Z1028,Z1028⟩,⟨Z1956,Z6436,Z1956,Z1956⟩,⟨Z2979,(R Z7505 u44 44),Z2979,Z2979⟩,Z4382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4496,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1107,(R Z5636 u106 106),Z1107,Z1107⟩,⟨(R u103 Z2029 103),Z6480,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3044,(R Z7570 u104 104),Z3044,Z3044⟩⟩,⟨⟨Z267,(R Z5098 u56 56),Z267,Z267⟩,⟨(R u93 Z1281 93),(R Z5865 u56 56),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u80 Z2471 80),Z6656,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3325,(R (R Z7801 u44 44) u104 104),Z3325,Z3325⟩⟩,⟨⟨Z502,Z5267,Z502,Z502⟩,⟨(R u29 Z1505 29),Z6096,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2616 113),Z6872,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3763⟩,⟨⟨(R Z906 u20 20),(R (R Z5397 u20 20) u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1789,(R Z6264 u104 104),Z1789,Z1789⟩,⟨(R (R Z2810 u39 39) u56 56),(R Z7250 u44 44),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩,(R Z4190 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4574 u56 56),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1146,(R Z5691 u106 106),Z1146,Z1146⟩,⟨Z2220,Z6554,Z2220,Z2220⟩,⟨(R u124 (R Z3104 u92 92) 124),(R Z7629 u64 64),(R u124 (R Z3104 u92 92) 124),(R u124 (R Z3104 u92 92) 124)⟩⟩,⟨⟨Z292,Z5133,Z292,Z292⟩,⟨(R Z1355 u92 92),Z5992,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2513 113),(R Z6700 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3463,(R Z7848 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z554,(R Z5318 u20 20),Z554,Z554⟩,⟨(R u29 Z1556 29),(R Z6142 u44 44),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2667,(R Z6975 u44 44),Z2667,Z2667⟩,Z3825⟩,⟨⟨Z933,Z5441,Z933,Z933⟩,⟨Z1834,Z6366,Z1834,Z1834⟩,⟨Z2870,Z7323,Z2870,Z2870⟩,(R Z4266 u20 20)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4666 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1195,(R Z5736 u106 106),Z1195,Z1195⟩,⟨(R u109 Z2318 109),Z6586,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,(R Z7733 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z340,(R Z5161 u56 56),Z340,Z340⟩,⟨(R Z1408 u92 92),Z6024,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2531 49),(R Z6772 u44 44),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3536⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z5343 u20 20),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),Z6182,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2742,(R Z7087 u104 104),Z2742,Z2742⟩,Z3881⟩,⟨⟨Z982,(R Z5495 u56 56),Z982,Z982⟩,⟨(R Z1870 u104 104),Z6412,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u113 Z2927 113),(R (R Z7376 u64 64) u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4319⟩⟩,⟨⟨⟨(R u72 Z173 72),Z5071,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u72 Z1233 72),(R Z5800 u106 106),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z6618 u104 104),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,⟨(R u124 Z3296 124),(R Z7758 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z406,Z5217,Z406,Z406⟩,⟨(R u93 Z1487 93),Z6064,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2578 49),(R Z6847 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3633⟩,⟨⟨(R u80 Z807 80),(R Z5368 u20 20),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1712,Z6220,Z1712,Z1712⟩,⟨Z2773,(R Z7166 u64 64),Z2773,Z2773⟩,Z4152⟩,⟨⟨(R Z1037 u92 92),(R Z5577 u56 56),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6444,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2990,(R Z7531 u104 104),Z2990,Z2990⟩,(R Z4406 u56 56)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29215 ok29215)
