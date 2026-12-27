import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s31785 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 1351843) (lf 6641602564839673528336) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 105565196386356) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1892455) (lf 1130517868967493702) (lf 1892455) (lf 1892455))) (node (node (lf 9740205138888510980100) (lf 3408255) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 130304812884133) (lf 954858788715397166) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747527) (lf 1130493675550572552) (lf 7449747527) (lf 7449747527)) (node (lf 7852679219) (lf 114358336749576) (lf 7852679219) (lf 7852679219))) (node (node (lf 783705509597364358) (lf 1134993975838007326) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16443154581) (lf 7379562406379015110684) (lf 16443154581) (lf 16443154581)) (node (lf 135804116066455) (lf 1130531059349127182) (lf 135804116066455) (lf 135804116066455)) (node (lf 2105577) (lf 9076689875064563744782) (lf 2105577) (lf 2105577))) (node (node (lf 47832446984211) (lf 1135017070347386952) (lf 47832446984211) (lf 47832446984211)) (node (lf 8389107765) (lf 954873077803057192) (lf 8389107765) (lf 8389107765)) (node (lf 17114603743) (lf 15973179502) (lf 17114603743) (lf 17114603743)) (node (lf 3244301) (lf 135255768875116) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 7822284257551779889168) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 48933166948361) (lf 117659958689846) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 1044949473161969744) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803498022609030) (lf 900799095143686160) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 131403384971431) (lf 963875883574804544) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206729) (lf 1098963530357309448) (lf 15101206729) (lf 15101206729)) (node (lf 13724904574675183108148) (lf 891787498916200456) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 114908697059469) (lf 900814488306475052) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282290327) (lf 9372080982320913285148) (lf 12282290327) (lf 12282290327)) (node (lf 761931) (lf 891797948303196180) (lf 761931) (lf 761931)) (node (lf 9445872513900345131196) (lf 114359276273686) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 100615985488007) (lf 1144031961552699459) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362592303) (lf 7822230229749414133804) (lf 4362592303) (lf 4362592303)) (node (lf 123709958095056) (lf 1130512369127571492) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490079) (lf 1153049059096592422) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 13221568645) (lf 13221568645)) (node (lf 22542605918217) (lf 810733705034629148) (lf 22542605918217) (lf 22542605918217)) (node (lf 1044949476249747652) (lf 123158187999296) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 7449976939) (lf 17180590107) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743115) (lf 109961363914819) (lf 95117487743115) (lf 95117487743115)) (node (lf 3154452497) (lf 1144052854018785404) (lf 3154452497) (lf 3154452497)) (node (lf 48933972254741) (lf 1130511268005314572) (lf 48933972254741) (lf 48933972254741)) (node (lf 134705544077493) (lf 135249326424076) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14161436819) (lf 963869282075697204) (lf 14161436819) (lf 14161436819)) (node (lf 105565331554456) (lf 7896071241543333707806) (lf 105565331554456) (lf 105565331554456)) (node (lf 2056395) (lf 1130511268676403222) (lf 2056395) (lf 2056395)) (node (lf 141304359002337) (lf 127554489745446) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1286299) (lf 819738704729260048) (lf 1286299) (lf 1286299)) (node (lf 17114325167) (lf 9298113870836938735660) (lf 17114325167) (lf 17114325167)) (node (lf 1876163) (lf 1130512369261789222) (lf 1876163) (lf 1876163)) (lf 3244337))) (node (node (node (lf 2617434119) (lf 3162487) (lf 2617434119) (lf 2617434119)) (node (lf 15772000427) (lf 105563317338152) (lf 15772000427) (lf 15772000427)) (node (lf 15906513093) (lf 139652339056726) (lf 15906513093) (lf 15906513093)) (node (lf 16980484269) (lf 76974940848136) (lf 16980484269) (lf 16980484269))) (node (node (lf 25840603766799) (lf 10469531676) (lf 25840603766799) (lf 25840603766799)) (node (lf 1482805) (lf 9371720694350722990108) (lf 1482805) (lf 1482805)) (node (lf 1098995421161226388) (lf 698139315632504846) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17114783927) (lf 9530179598) (lf 17114783927) (lf 17114783927))) (node (node (lf 99516339658901) (lf 900825483422752832) (lf 99516339658901) (lf 99516339658901)) (node (lf 1564827) (lf 11543085096) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 16845684774) (lf 14832803997) (lf 14832803997)) (node (lf 3293443) (lf 17181491270) (lf 3293443) (lf 3293443))) (node (node (lf 10551816850382935736334) (lf 9297861653864642740240) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 97926681115941660810297348) (lf 9298023799943902789678) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852630117) (lf 1130512371275055172) (lf 7852630117) (lf 7852630117)) (lf 3440961)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391829) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 7084333429808762830864) (lf 1351717) (lf 1351717)) (node (lf 57729259987013) (lf 117659824472116) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 1130531063107223622) (lf 7047274535) (lf 7047274535))) (node (node (lf 9740205152083120300036) (lf 3539327) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1062944631225090188) (lf 900818891721736244) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449698319) (lf 1130511267736879112) (lf 7449698319) (lf 7449698319)) (node (lf 16577880275) (lf 135249057988616) (lf 16577880275) (lf 16577880275))) (node (node (lf 1187857) (lf 107213926793256) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 9298023790048298139676) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 1130534357884059662) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040507) (lf 1107963581578280974) (lf 1040507) (lf 1040507))) (node (node (lf 87421443301523) (lf 1008922871206674499) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953559213) (lf 1144024264971190312) (lf 12953559213) (lf 12953559213)) (node (lf 17114587295) (lf 16846323828) (lf 17114587295) (lf 17114587295)) (node (lf 3277077) (lf 17181818990) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1409359877) (lf 3490139) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 109960827043856) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874249) (lf 138550679928886) (lf 57729796874249) (lf 57729796874249)) (node (lf 15503777959) (lf 1130534362313244752) (lf 15503777959) (lf 15503777959))) (node (node (lf 9597722763) (lf 10939924496) (lf 9597722763) (lf 9597722763)) (node (lf 131403384938639) (lf 954873082366558280) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329702032) (lf 140747891343368) (lf 123159329702032) (lf 123159329702032)) (node (lf 16443662517) (lf 8560226073697495678984) (lf 16443662517) (lf 16443662517))) (node (node (lf 936828446616682632) (lf 11544059948) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135801968320663) (lf 7379472335485979164702) (lf 135801968320663) (lf 135801968320663)) (node (lf 1827037) (lf 137998642118676) (lf 1827037) (lf 1827037)) (node (lf 2089087) (lf 9076734915458884042774) (lf 2089087) (lf 2089087))) (node (node (lf 7895918115861830975622) (lf 15033983072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4228309023) (lf 9371756731943835041836) (lf 4228309023) (lf 4228309023)) (node (lf 140752589652176) (lf 1130531060825522212) (lf 140752589652176) (lf 140752589652176)) (node (lf 3227941) (lf 1153035866970128452) (lf 3227941) (lf 3227941)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 57727112241161) (lf 963856092365504540) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044949476249731208) (lf 7896161336625625464904) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 1130533264412213352) (lf 15906726091) (lf 15906726091))) (node (node (lf 86321394720901) (lf 1597592) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362444817) (lf 7822131141761518780444) (lf 4362444817) (lf 4362444817)) (node (lf 102762089264516544363790356) (lf 85221547114508) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 69826975260727) (lf 936825694213242892) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 29139004465157) (lf 12080021539) (lf 29139004465157) (lf 29139004465157)) (node (lf 516147) (lf 9371846796239801221150) (lf 516147) (lf 516147)) (node (lf 6510321749) (lf 85222218203158) (lf 6510321749) (lf 6510321749)) (node (lf 141304358772929) (lf 114362363281476) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1286173) (lf 10201726992) (lf 1286173) (lf 1286173)) (node (lf 140750441922748) (lf 123156845821996) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892547) (lf 137999850078246) (lf 1892547) (lf 1892547)) (lf 3424565))) (node (node (node (lf 10134560903) (lf 3342711) (lf 10134560903) (lf 10134560903)) (node (lf 1417261) (lf 123155503644712) (lf 1417261) (lf 1417261)) (node (lf 15906611397) (lf 137997836312584) (lf 15906611397) (lf 15906611397)) (node (lf 8523735143) (lf 78074452492296) (lf 8523735143) (lf 8523735143))) (node (node (lf 2080497671) (lf 1144021518205829148) (lf 2080497671) (lf 2080497671)) (node (lf 11363464594523139899412) (lf 7895990175650529263644) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 65426915254343) (lf 738675560569667598) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204310323415) (lf 17181032462) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 99516339626117) (lf 1008911876090257472) (lf 99516339626117) (lf 99516339626117)) (node (lf 2056371) (lf 900815587817930792) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 13288128539) (lf 1826911) (lf 1826911)) (node (lf 3416479) (lf 135253889826896) (lf 3416479) (lf 3416479))) (node (node (lf 86441664369572064459407374) (lf 7822131135164449013776) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 15369674949) (lf 7896161322331974303790) (lf 15369674949) (lf 15369674949)) (node (lf 7852564517) (lf 138001863344196) (lf 7852564517) (lf 7852564517)) (lf 3178821)))) (node (node (node (node (lf 1335429) (lf 3408215) (lf 1335429) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 7084360451406527102992) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 7822284278442500816950) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798663) (lf 1130534361642156102) (lf 7986798663) (lf 7986798663))) (node (node (lf 84122371432581) (lf 711647910458277904) (lf 84122371432581) (lf 84122371432581)) (node (lf 1433647) (lf 864791194214334518) (lf 1433647) (lf 1433647)) (node (lf 12322920481182422974478) (lf 1130517864806744072) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 2007157) (lf 8560036922513145774088) (lf 2007157) (lf 2007157))) (node (node (lf 44531361898505) (lf 117653516083240) (lf 44531361898505) (lf 44531361898505)) (node (lf 11437260579116744491030) (lf 9298113862040845713436) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106603593) (lf 10403086356) (lf 48934106603593) (lf 48934106603593)) (node (lf 2056435) (lf 9932832788) (lf 2056435) (lf 2056435))) (node (node (lf 100615985504407) (lf 1135023662652096579) (lf 100615985504407) (lf 100615985504407)) (node (lf 12685058205) (lf 16912449576) (lf 12685058205) (lf 12685058205)) (node (lf 12986944728738600517712) (lf 16846340214) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3391773) (lf 9002758795676143108132) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2483134469) (lf 3408225) (lf 2483134469) (lf 2483134469)) (node (lf 100617059360903) (lf 117657408552976) (lf 100617059360903) (lf 100617059360903)) (node (lf 110514274869385) (lf 109964048269376) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621353597059760168) (lf 138004279394392) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 13624270987) (lf 1143993478645571600) (lf 13624270987) (lf 13624270987)) (node (lf 1071952929991475342) (lf 14228324436) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309199059) (lf 698140415009931276) (lf 16309199059) (lf 16309199059)) (node (lf 16980549861) (lf 1153049057083326472) (lf 16980549861) (lf 16980549861))) (node (node (lf 114358941221000) (lf 864786790463569966) (lf 114358941221000) (lf 114358941221000)) (node (lf 1499317) (lf 95668115193886) (lf 1499317) (lf 1499317)) (node (lf 1810587) (lf 1071941933398343700) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 11006574628) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 7896026205551422750854) (lf 17046683715) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8523341855) (lf 7822284272944942678060) (lf 8523341855) (lf 8523341855)) (node (lf 942183) (lf 1130534359360454692) (lf 942183) (lf 942183)) (node (lf 3211559) (lf 8560226107782356140102) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 7046766601) (lf 783713206781984798) (lf 7046766601) (lf 7046766601)) (node (lf 1925323) (lf 138551887888456) (lf 1925323) (lf 1925323)) (node (lf 1941613) (lf 1108013062084804712) (lf 1941613) (lf 1941613))) (node (node (lf 10537279629) (lf 89620666974236) (lf 10537279629) (lf 10537279629)) (node (lf 1466419) (lf 783712100156768284) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400518164) (lf 1062934733606715404) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 13798732086116386390070) (lf 7674521152677973508110) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 83418980840616371454885892) (lf 900819985864613942) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124558540946620442) (lf 123155906297886) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241820701) (lf 1130533258909286422) (lf 6241820701) (lf 6241820701)) (node (lf 17248821441) (lf 134153572876356) (lf 17248821441) (lf 17248821441))) (node (node (lf 10478164998020038606860) (lf 6346382602065745772560) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 680003) (lf 7822239238048180518958) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1130533259983028262) (lf 1925283) (lf 1925283)) (lf 3359035))) (node (node (node (lf 11208351879) (lf 3375485) (lf 11208351879) (lf 11208351879)) (node (lf 4094009381) (lf 819749700382408748) (lf 4094009381) (lf 4094009381)) (node (lf 1062970472298791108) (lf 698136016694919176) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 139654017663206) (lf 7305550239107557474312) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 96216999387275) (lf 819741998096760862) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170917) (lf 98966515908636) (lf 12148170917) (lf 12148170917)) (node (lf 65427317907527) (lf 882790748645785614) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577896681) (lf 8560036925811680657422) (lf 16577896681) (lf 16577896681))) (node (node (lf 6641530511650192507012) (lf 1135012667535679552) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 9224227824150015983770) (lf 864790088797028392) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510338079) (lf 16846028880) (lf 6510338079) (lf 6510338079)) (node (lf 3547567) (lf 16375513176) (lf 3547567) (lf 3547567))) (node (node (lf 999886538786652302) (lf 774698303698042896) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5839069255) (lf 9371909855430677545006) (lf 5839069255) (lf 5839069255)) (node (lf 15638241445) (lf 1130533261996294212) (lf 15638241445) (lf 15638241445)) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3211609) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 100065222246416) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852101) (lf 109963377180726) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577798375) (lf 1130538759688732742) (lf 16577798375) (lf 16577798375))) (node (node (lf 684626317392527492) (lf 783715955024183312) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468943) (lf 1135007171857055798) (lf 7449468943) (lf 7449468943)) (node (lf 6510223433) (lf 1130531058946473992) (lf 6510223433) (lf 6510223433)) (node (lf 68727329169461) (lf 882780299661443080) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5435957261) (lf 783720904101576748) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503480342) (lf 9371909845535072895004) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1549287205854937160) (lf 747682760227078164) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 14020088513050138345532) (lf 135249863294996) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118209782161559) (lf 14362001475) (lf 118209782161559) (lf 118209782161559)) (node (lf 16980091037) (lf 95669054717996) (lf 16980091037) (lf 16980091037)) (node (lf 1585320401323098192) (lf 1130494776941264932) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3359007) (lf 9003056033251550101540) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3162467) (lf 4630814725) (lf 4630814725)) (node (lf 1035923583015338118) (lf 9372080975723843518480) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128107132035269) (lf 116561118134336) (lf 128107132035269) (lf 128107132035269)) (node (lf 1621353596925313064) (lf 138004682096728) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 24740957888523) (lf 98966247596084) (lf 24740957888523) (lf 24740957888523)) (node (lf 3154485289) (lf 1144031963297857622) (lf 3154485289) (lf 3154485289)) (node (lf 8929188018558074372242) (lf 1130493675819008012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443416757) (lf 90169349013516) (lf 16443416757) (lf 16443416757))) (node (node (lf 12013707411) (lf 878301994975412276) (lf 12013707411) (lf 12013707411)) (node (lf 12953493657) (lf 7822239229252087496734) (lf 12953493657) (lf 12953493657)) (node (lf 1826971) (lf 10403102742) (lf 1826971) (lf 1826971)) (node (lf 9445881521099733975230) (lf 135250937036836) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10268876937) (lf 711652313672171536) (lf 10268876937) (lf 10268876937)) (node (lf 12819292335) (lf 109962706092076) (lf 12819292335) (lf 12819292335)) (node (lf 106994141370981130044981282) (lf 140748495478820) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244331) (lf 1153049061244076102) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4764803079) (lf 3482023) (lf 4764803079) (lf 4764803079)) (node (lf 7181017131) (lf 10604445726) (lf 7181017131) (lf 7181017131)) (node (lf 14027415693) (lf 139652204838996) (lf 14027415693) (lf 14027415693)) (node (lf 15906726061) (lf 1130537662727225452) (lf 15906726061) (lf 15906726061))) (node (node (lf 11610988677) (lf 954848888547205148) (lf 11610988677) (lf 11610988677)) (node (lf 16308936883) (lf 6641602571436743295004) (lf 16308936883) (lf 16308936883)) (node (lf 134704470204565) (lf 1098963530625744908) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114783987) (lf 91268994875406) (lf 17114783987) (lf 17114783987))) (node (node (lf 99516339626131) (lf 13087719478) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548443) (lf 819749693805658152) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 1130538756467507222) (lf 16980386013) (lf 16980386013)) (node (lf 3195139) (lf 13288276038) (lf 3195139) (lf 3195139))) (node (node (lf 990895282651873428) (lf 7084252365015470014480) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1728707) (lf 7379562416274619760686) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 1130538757541249062) (lf 7315726437) (lf 7315726437)) (lf 3522875))) (node (node (node (lf 13356032135) (lf 3506557) (lf 13356032135) (lf 13356032135)) (node (lf 59926403915789) (lf 11543969836) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970471896088716) (lf 1130485978969063432) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 139654017630382) (lf 90169080578056) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 96217938911371) (lf 963857187447791646) (lf 96217938911371) (lf 96217938911371)) (node (lf 12685058213) (lf 7822239228152575868956) (lf 12685058213) (lf 12685058213)) (node (lf 103367511432038939215151126) (lf 1130517865209397262) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023657) (lf 8560172033800502018062) (lf 2023657) (lf 2023657))) (node (node (lf 7822230220957683957892) (lf 13423108168) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362575901) (lf 12214255656) (lf 4362575901) (lf 4362575901)) (node (lf 1040479) (lf 2056280) (lf 1040479) (lf 1040479)) (node (lf 3293449) (lf 134155988795496) (lf 3293449) (lf 3293449))) (node (node (lf 303139) (lf 900799095143464976) (lf 303139) (lf 303139)) (node (lf 1035945575462789314) (lf 100067638165556) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443547845) (lf 1130537660042870852) (lf 16443547845) (lf 16443547845)) (lf 3260743))))) (node (node (node (node (node (lf 548869) (lf 3277139) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 7084324422609508073488) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 9371810779537410097204) (lf 1646665) (lf 1646665)) (node (lf 7449944167) (lf 108862053744710) (lf 7449944167) (lf 7449944167))) (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130303739076749) (lf 11678187566) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436399631) (lf 747682759421771784) (lf 5436399631) (lf 5436399631)) (node (lf 7986896979) (lf 9127526408) (lf 7986896979) (lf 7986896979))) (node (node (lf 783713206245908618) (lf 1144001175226966046) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702322458773) (lf 7822284264148849655836) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 1062934733740933134) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140753999134952) (lf 936826793724870670) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 30238650327047) (lf 1144024264971190339) (lf 30238650327047) (lf 30238650327047)) (node (lf 4094009373) (lf 963880277192015912) (lf 4094009373) (lf 4094009373)) (node (lf 15101321375) (lf 16846274670) (lf 15101321375) (lf 15101321375)) (node (lf 3162383) (lf 17181802604) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 105562780467216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 9298122883533751631926) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1130531063778312272) (lf 16040911015) (lf 16040911015))) (node (node (lf 900803498022609028) (lf 900827137522073616) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 131403384971407) (lf 12886147136) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027399313) (lf 1130537656016338952) (lf 14027399313) (lf 14027399313)) (node (lf 13724936101521842143284) (lf 8560181037701221892104) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 114908697059465) (lf 954857684640227372) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577388711) (lf 900806791724859422) (lf 16577388711) (lf 16577388711)) (node (lf 761883) (lf 1130512368053829652) (lf 761883) (lf 761883)) (node (lf 9445872513900345000124) (lf 10067050518) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 118208171532423) (lf 1144031966183538774) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362592287) (lf 7896017206044386557996) (lf 4362592287) (lf 4362592287)) (node (lf 140752589668572) (lf 90170356072484) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522847) (lf 891820484265033796) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241189) (lf 819740904289386524) (lf 57727112241189) (lf 57727112241189)) (node (lf 936859236700815496) (lf 138551351017536) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7315742795) (lf 17181139032) (lf 7315742795) (lf 7315742795))) (node (node (lf 9731940491) (lf 116558433779779) (lf 9731940491) (lf 9731940491)) (node (lf 4362461201) (lf 711654505716105244) (lf 4362461201) (lf 4362461201)) (node (lf 64327403610133) (lf 891797947766325260) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298262528114529304756) (lf 17181016076) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7748434236364146507923) (lf 963877534721294388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 516157) (lf 105563719991326) (lf 516157) (lf 516157)) (node (lf 1663131) (lf 891797948437413910) (lf 1663131) (lf 1663131)) (node (lf 141304359002305) (lf 135251071254566) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 1302683) (lf 864774701003046928) (lf 1302683) (lf 1302683)) (node (lf 17114325151) (lf 9371900847131911159852) (lf 17114325151) (lf 17114325151)) (node (lf 1876131) (lf 936839992360697894) (lf 1876131) (lf 1876131)) (lf 3309873))) (node (node (node (lf 4764917767) (lf 3211639) (lf 4764917767) (lf 4764917767)) (node (lf 11745452171) (lf 109961363914792) (lf 11745452171) (lf 11745452171)) (node (lf 14027366541) (lf 138553498501216) (lf 14027366541) (lf 14027366541)) (node (lf 1135037413930598572) (lf 7231754255613330292744) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 2080514063) (lf 13087506460) (lf 2080514063) (lf 2080514063)) (node (lf 29140480991253) (lf 6715398554930970476572) (lf 29140480991253) (lf 29140480991253)) (node (lf 9003002017000365523092) (lf 698140415144149006) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 127552879132686) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108525703317) (lf 954868679756480547) (lf 117108525703317) (lf 117108525703317)) (node (lf 2056383) (lf 1144008871808172072) (lf 2056383) (lf 2056383)) (node (lf 2072797) (lf 13153894427) (lf 2072797) (lf 2072797)) (node (lf 3318163) (lf 13959364688) (lf 3318163) (lf 3318163))) (node (node (lf 10551960965571011592206) (lf 9371648630159615164432) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 14295834821) (lf 9371810776238875213870) (lf 14295834821) (lf 14295834821)) (node (lf 7315693637) (lf 936856485035114564) (lf 7315693637) (lf 7315693637)) (lf 3506497)))) (node (node (node (node (lf 1106053) (lf 3424597) (lf 1106053) (lf 1106053)) (node (lf 29140078370853) (lf 7379481334988652527632) (lf 29140078370853) (lf 29140078370853)) (node (lf 40136939708425) (lf 123157382692916) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986864231) (lf 1062958374113345606) (lf 7986864231) (lf 7986864231))) (node (node (lf 84122371432583) (lf 1597475) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062952877763674252) (lf 12080840756) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449665551) (lf 891797947497889800) (lf 7449665551) (lf 7449665551)) (node (lf 16577880243) (lf 17180983304) (lf 16577880243) (lf 16577880243))) (node (node (lf 9346855575561) (lf 95668450738216) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258007) (lf 9371810766343270563868) (lf 65424633258007) (lf 65424633258007)) (node (lf 1108007568553853078) (lf 1098963530759962638) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007723) (lf 107762072190996) (lf 1007723) (lf 1007723))) (node (node (lf 100615582834835) (lf 1008922877850550356) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953559197) (lf 14227767336) (lf 12953559197) (lf 12953559197)) (node (lf 1144037465621446814) (lf 16509747227) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3277079) (lf 135256305746036) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483101701) (lf 3539291) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 9371846788543219826704) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745161) (lf 139650191573046) (lf 57730333745161) (lf 57730333745161)) (node (lf 9076870068535266164902) (lf 1130537660848177232) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476770955) (lf 9664225296) (lf 11476770955) (lf 11476770955)) (node (lf 131404458745999) (lf 13423018056) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839167571) (lf 698136016963354636) (lf 5839167571) (lf 5839167571)) (node (lf 139104664576213) (lf 1153035862943596552) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 936828446616682632) (lf 13087637548) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9076653868811560468630) (lf 94568603549726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810643) (lf 1044920335634071572) (lf 1810643) (lf 1810643)) (node (lf 14093884496544902529118) (lf 91270471270436) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 7896026205551489900690) (lf 1135030259721961539) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 8523341879) (lf 7822239236948668891180) (lf 8523341879) (lf 8523341879)) (node (lf 843877) (lf 1062939682415673380) (lf 843877) (lf 843877)) (node (lf 3309861) (lf 1044942872669519940) (lf 3309861) (lf 3309861)))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (node (lf 2751766537) (lf 10470227996) (lf 2751766537) (lf 2751766537)) (node (lf 1663051) (lf 116561655005256) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 1071984265065775208) (lf 16040943819) (lf 16040943819))) (node (node (lf 95117487743109) (lf 138548666662979) (lf 95117487743109) (lf 95117487743109)) (node (lf 4362412049) (lf 86871887822876) (lf 4362412049) (lf 4362412049)) (node (lf 102762974726248130400632852) (lf 137998105247756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975162455) (lf 81373390077966) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 46732801187861) (lf 12080144436) (lf 46732801187861) (lf 46732801187861)) (node (lf 516123) (lf 116558836432926) (lf 516123) (lf 516123)) (node (lf 8389402717) (lf 137998776336406) (lf 8389402717) (lf 8389402717)) (node (lf 17249050849) (lf 13154058308) (lf 17249050849) (lf 17249050849))) (node (node (lf 51129237020685) (lf 1134990678645768208) (lf 51129237020685) (lf 51129237020685)) (node (lf 565315) (lf 138550008840236) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 1044926383417786406) (lf 1892515) (lf 1892515)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 3020251173) (lf 1245224) (lf 3020251173) (lf 3020251173)) (node (lf 14832672909) (lf 138004682096667) (lf 14832672909) (lf 14832672909)) (node (lf 8523735087) (lf 6051171642093026263048) (lf 8523735087) (lf 8523735087))) (node (node (lf 3154370575) (lf 86865915215902) (lf 3154370575) (lf 3154370575)) (node (lf 11363716799950764785700) (lf 95667980976156) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 48934106488855) (lf 1130493675953225742) (lf 48934106488855) (lf 48934106488855)) (node (lf 140204310192311) (lf 6125057700878335901710) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 117108525670533) (lf 12885426211) (lf 117108525670533) (lf 117108525670533)) (node (lf 1400987) (lf 954858784151683112) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 13288824902) (lf 6510338135) (lf 6510338135)) (node (lf 3449251) (lf 17181573200) (lf 3449251) (lf 3449251))) (node (node (lf 105014031999119) (lf 86871082516496) (lf 105014031999119) (lf 105014031999119)) (node (lf 14295801989) (lf 116559910174766) (lf 14295801989) (lf 14295801989)) (node (lf 6778560549) (lf 1044942876092203076) (lf 6778560549) (lf 6778560549)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3424599) (lf 1597573) (lf 1597573)) (node (lf 88255274414891845003001860) (lf 98965710602256) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 57730333745223) (lf 105565330604086) (lf 57730333745223) (lf 57730333745223)) (node (lf 7986798631) (lf 1098987171132375110) (lf 7986798631) (lf 7986798631))) (node (node (lf 110510650499205) (lf 878288798419763216) (lf 110510650499205) (lf 110510650499205)) (node (lf 3154468903) (lf 954863186761908278) (lf 3154468903) (lf 3154468903)) (node (lf 12322920488879407054862) (lf 85221278679048) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 68727329415253) (lf 9002758780282980319240) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5435957263) (lf 1335336) (lf 5435957263) (lf 5435957263)) (node (lf 11437512784544503578662) (lf 9371900838335818137628) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348809) (lf 16845537300) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056427) (lf 127553281785876) (lf 2056427) (lf 2056427))) (node (node (lf 118208171548823) (lf 1135023667417153620) (lf 118208171548823) (lf 118208171548823)) (node (lf 16980091061) (lf 17046683688) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348696) (lf 2097275) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3440925) (lf 1153012775078117412) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4630618117) (lf 3490145) (lf 4630618117) (lf 4630618117)) (node (lf 127005338427527) (lf 123154966773776) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035271) (lf 9298059838636526469184) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 138004547862616) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 7453250302387237781643) (lf 85772108062748) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1071961176664260750) (lf 1135023664531472468) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916691) (lf 10403020812) (lf 14295916691) (lf 14295916691)) (node (lf 16980549845) (lf 78074720927756) (lf 16980549845) (lf 16980549845))) (node (node (lf 1204243) (lf 900815593925050414) (lf 1204243) (lf 1204243)) (node (lf 12953510041) (lf 7084360459103108497438) (lf 12953510041) (lf 12953510041)) (node (lf 1827027) (lf 1130534358286712852) (lf 1827027) (lf 1827027)) (node (lf 141304358953199) (lf 127554355527716) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 84122774184073) (lf 17047249022) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 105564659515436) (lf 12953575599) (lf 12953575599)) (node (lf 843843) (lf 1130537657895387172) (lf 843843) (lf 843843)) (node (lf 3227943) (lf 1153035867104346182) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1006706695) (lf 3260781) (lf 1006706695) (lf 1006706695)) (node (lf 1400875) (lf 819742003801014302) (lf 1400875) (lf 1400875)) (node (lf 1663115) (lf 139651399532616) (lf 1663115) (lf 1663115)) (node (lf 1639370194860933164) (lf 1130538761970434152) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 11611021453) (lf 878301993364799516) (lf 11611021453) (lf 11611021453)) (node (lf 3691421747) (lf 864776894657396764) (lf 3691421747) (lf 3691421747)) (node (lf 134704470319301) (lf 1130533258238197772) (lf 134704470319301) (lf 134704470319301)) (node (lf 13798732086116386258998) (lf 675618015336906766) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 86321931657363) (lf 954870335600754742) (lf 86321931657363) (lf 86321931657363)) (node (lf 1564861) (lf 138549069316126) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 1071941933532561430) (lf 8389369885) (lf 8389369885)) (node (lf 1157564759124213952) (lf 135253084520516) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 103914386137229) (lf 6420169578360718196752) (lf 103914386137229) (lf 103914386137229)) (node (lf 1614019) (lf 7896026214343152943150) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1071947981182058534) (lf 1990851) (lf 1990851)) (lf 3391803))) (node (node (node (lf 13355835527) (lf 3391869) (lf 13355835527) (lf 13355835527)) (node (lf 3020201997) (lf 864785696656195628) (lf 3020201997) (lf 3020201997)) (node (lf 990906280788394124) (lf 1130481580922486792) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1144045712696983726) (lf 639585919782993928) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 87420906365063) (lf 864777994370547742) (lf 87420906365063) (lf 87420906365063)) (node (lf 12148170901) (lf 9297969746852769595420) (lf 12148170901) (lf 12148170901)) (node (lf 65426780905495) (lf 891797947900542990) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023669) (lf 7305793436785970806798) (lf 2023669) (lf 2023669))) (node (node (lf 7822122132367603810436) (lf 1144019866924638272) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1548349) (lf 900818886352863272) (lf 1548349) (lf 1548349)) (node (lf 778327) (lf 720923) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 16509747288) (lf 3178761) (lf 3178761))) (node (node (lf 999903581552459926) (lf 783705503087001616) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 98531217821732469624815622) (lf 123156980039726) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443613413) (lf 1071964473856475204) (lf 16443613413) (lf 16443613413)) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3277145) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 9297978747454954586128) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 57729796874309) (lf 116560447045686) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 140754334302278) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379382255801213173892) (lf 878297594512916496) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 61026049777679) (lf 1144014371111813174) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436416017) (lf 1130533257969762312) (lf 5436416017) (lf 5436416017)) (node (lf 13724936101522781798484) (lf 8560172030501967134728) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5435957257) (lf 783720897659125804) (lf 5435957257) (lf 5435957257)) (node (lf 93696104730988573316399126) (lf 123155772080156) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1549291054346960968) (lf 1130494775867523092) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 114852565098911132447113276) (lf 17181081620) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 100615985488019) (lf 14362894422) (lf 100615985488019) (lf 100615985488019)) (node (lf 9298023808193998979228) (lf 9371729710346070769708) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 141302345490641) (lf 882795697320525860) (lf 141302345490641) (lf 141302345490641)) (node (lf 3408159) (lf 1153049058962374692) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9463472261) (lf 3195235) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981061849222) (lf 85772107841564) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455598217) (lf 9298113881832055013440) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257865) (lf 138005084799064) (lf 15638257865) (lf 15638257865))) (node (node (lf 24740957921293) (lf 100065759223862) (lf 24740957921293) (lf 24740957921293)) (node (lf 4362461229) (lf 15033630816) (lf 4362461229) (lf 4362461229)) (node (lf 1744981) (lf 747682759690207244) (lf 1744981) (lf 1744981)) (node (lf 139104664461525) (lf 114358605185036) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14161191059) (lf 864790088998453300) (lf 14161191059) (lf 14161191059)) (node (lf 1581237) (lf 100066161770526) (lf 1581237) (lf 1581237)) (node (lf 1728715) (lf 738675561106538518) (lf 1728715) (lf 1728715)) (node (lf 9445881521099197104318) (lf 17181212708) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 84122707067016) (lf 83572547715088) (lf 84122707067016) (lf 84122707067016)) (node (lf 12819292319) (lf 9371846803936382615596) (lf 12819292319) (lf 12819292319)) (node (lf 1892581) (lf 882796796832153638) (lf 1892581) (lf 1892581)) (node (lf 3457327) (lf 1044949469739286608) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1543626759) (lf 3195253) (lf 1543626759) (lf 1543626759)) (node (lf 90068884478223274941366282) (lf 1134993977717522462) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906463941) (lf 9372081013107238862932) (lf 15906463941) (lf 15906463941)) (node (lf 16980484325) (lf 1130537662861443182) (lf 16980484325) (lf 16980484325))) (node (node (lf 11611119757) (lf 954870333855924252) (lf 11611119757) (lf 11611119757)) (node (lf 12282388627) (lf 6715389547731715719196) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364932) (lf 1130537656284774412) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16577880279) (lf 107761669537806) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670547) (lf 1135007169977540662) (lf 117108525670547) (lf 117108525670547)) (node (lf 2056381) (lf 864785690750451752) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 11007123492) (lf 15101304989) (lf 15101304989)) (node (lf 3219847) (lf 127556637229126) (lf 3219847) (lf 3219847))) (node (node (lf 990895282651873420) (lf 7379400270195359711248) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1613893) (lf 7822284274044454305838) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 140748629696550) (lf 7852597349) (lf 7852597349)) (lf 3350935))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 95119232770189) (lf 1135001674298916908) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062970472298741900) (lf 10402988040) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 1144045712696983726) (lf 91268592222216) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938911367) (lf 1008893184392585246) (lf 96217938911367) (lf 96217938911367)) (node (lf 12685058197) (lf 100066027552796) (lf 12685058197) (lf 12685058197)) (node (lf 103367511432038389123694614) (lf 85221681332238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17248985321) (lf 7674737325460087685134) (lf 17248985321) (lf 17248985321))) (node (node (lf 7822230220957885309060) (lf 13422362691) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8389140541) (lf 954868679756480552) (lf 8389140541) (lf 8389140541)) (node (lf 778271) (lf 15570526312) (lf 778271) (lf 778271)) (node (lf 3326217) (lf 135255500439656) (lf 3326217) (lf 3326217))) (node (node (lf 319523) (lf 9664004112) (lf 319523) (lf 319523)) (node (lf 963880284776317062) (lf 9297978767246163886132) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16443547813) (lf 1107993270875504708) (lf 16443547813) (lf 16443547813)) (lf 3293511))))) (node (node (node (node (node (lf 548871) (lf 3342675) (lf 548871) (lf 548871)) (node (lf 1400995) (lf 94567664025616) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 109963242962996) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986815079) (lf 138001997561926) (lf 7986815079) (lf 7986815079))) (node (node (lf 9740205152082650513412) (lf 3473791) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 846771849111306380) (lf 1144009973065302062) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747471) (lf 1130494775062216712) (lf 7449747471) (lf 7449747471)) (node (lf 16577896691) (lf 127552476479496) (lf 16577896691) (lf 16577896691))) (node (node (lf 783713206245908614) (lf 1144021518340046878) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 9002857884217955877012) (lf 7896071240443822080028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 999917328870719638) (lf 1130533258372415502) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2056315) (lf 8560226076996030562318) (lf 2056315) (lf 2056315))) (node (node (lf 47832447049751) (lf 963886874261880899) (lf 47832447049751) (lf 47832447049751)) (node (lf 8389107757) (lf 13422362664) (lf 8389107757) (lf 8389107757)) (node (lf 17114587351) (lf 16375832692) (lf 17114587351) (lf 17114587351)) (node (lf 3457297) (lf 134156391448686) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3440987) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 9298023783451228373008) (lf 1368103) (lf 1368103)) (node (lf 57730333810761) (lf 9371909859828724056118) (lf 57730333810761) (lf 57730333810761)) (node (lf 16577781959) (lf 1130533262801600592) (lf 16577781959) (lf 16577781959))) (node (node (lf 1006739467) (lf 954842291477438480) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 1135012669415194688) (lf 105015105872015) (lf 105015105872015)) (node (lf 15101206673) (lf 1107970729612066824) (lf 15101206673) (lf 15101206673)) (node (lf 16980549875) (lf 1153030365385375752) (lf 16980549875) (lf 16980549875))) (node (node (lf 114908697043081) (lf 963864884029186092) (lf 114908697043081) (lf 114908697043081)) (node (lf 16577388695) (lf 954849988058611742) (lf 16577388695) (lf 16577388695)) (node (lf 680011) (lf 936833944576983060) (lf 680011) (lf 680011)) (node (lf 9445872513899808129212) (lf 130851950936086) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 118209782210711) (lf 15033720928) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523358271) (lf 98967589650476) (lf 8523358271) (lf 8523358271)) (node (lf 1153045214564942032) (lf 137999715860516) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3178789) (lf 8560181070686570725444) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 2751782921) (lf 864776900563173404) (lf 2751782921) (lf 2751782921)) (node (lf 1044945627757707400) (lf 139650862661696) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 109412288176133265261412394) (lf 17180876888) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10537246859) (lf 117657945423939) (lf 10537246859) (lf 10537246859)) (node (lf 4362444841) (lf 6641539521041959993372) (lf 4362444841) (lf 4362444841)) (node (lf 64327135043605) (lf 1130512367516958732) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023543) (lf 7305793435686459179020) (lf 2023543) (lf 2023543))) (node (node (lf 1220629) (lf 1008905279020490804) (lf 1220629) (lf 1220629)) (node (lf 499739) (lf 9371810767442782191646) (lf 499739) (lf 499739)) (node (lf 9224371956932425629850) (lf 1130512368188047382) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17249067233) (lf 17181229094) (lf 17249067233) (lf 17249067233))) (node (node (lf 1269907) (lf 900803498022076432) (lf 1269907) (lf 1269907)) (node (lf 1581121) (lf 117659287601196) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 1130517866820010022) (lf 1925351) (lf 1925351)) (lf 3375413))) (node (node (node (lf 4765048839) (lf 3252619) (lf 4765048839) (lf 4765048839)) (node (lf 15772016811) (lf 116558433779752) (lf 15772016811) (lf 15772016811)) (node (lf 15906611409) (lf 139653010145376) (lf 15906611409) (lf 15906611409)) (node (lf 1957999) (lf 7305541231908302716936) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 1135014318951071772) (lf 3154255887) (lf 3154255887)) (node (lf 64324987412501) (lf 7084333436405832597532) (lf 64324987412501) (lf 64324987412501)) (node (lf 1098999269653250196) (lf 10403037198) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16577650871) (lf 130851414065166) (lf 16577650871) (lf 16577650871))) (node (node (lf 117108257235077) (lf 954868679756505152) (lf 117108257235077) (lf 117108257235077)) (node (lf 1466539) (lf 810743593928343592) (lf 1466539) (lf 1466539)) (node (lf 1810589) (lf 13154607172) (lf 1810589) (lf 1810589)) (node (lf 3326211) (lf 127557308317776) (lf 3326211) (lf 3326211))) (node (node (lf 10551960982613777399830) (lf 6641539514444890226704) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13490495621) (lf 109962840309806) (lf 13490495621) (lf 13490495621)) (node (lf 7315693605) (lf 1130517868833275972) (lf 7315693605) (lf 7315693605)) (lf 3522881)))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 1138821) (lf 1138821)) (node (lf 29140078338053) (lf 95667175669776) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933703852103) (lf 138550545711156) (lf 48933703852103) (lf 48933703852103)) (node (lf 7449927751) (lf 1130533262130511942) (lf 7449927751) (lf 7449927751))) (node (node (lf 110510650499207) (lf 83572547936272) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709974640019669132) (lf 1135006072345428020) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407054918) (lf 1130512367248523272) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16309182643) (lf 9002749773083725561864) (lf 16309182643) (lf 16309182643))) (node (node (lf 1140973581) (lf 107214061027368) (lf 1140973581) (lf 1140973581)) (node (lf 34638307581975) (lf 109961632350236) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 1107970730014720014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2072827) (lf 108861583835156) (lf 2072827) (lf 2072827))) (node (node (lf 118207768879251) (lf 14227767363) (lf 118207768879251) (lf 118207768879251)) (node (lf 16980123837) (lf 14362001448) (lf 16980123837) (lf 16980123837)) (node (lf 1843297) (lf 16510050422) (lf 1843297) (lf 1843297)) (node (lf 3326231) (lf 17181868148) (lf 3326231) (lf 3326231)))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 116557896908816) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614661) (lf 9372080996614564446262) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 1130538760359821392) (lf 1908841) (lf 1908841))) (node (node (lf 13624254603) (lf 13087408144) (lf 13624254603) (lf 13624254603)) (node (lf 855780147877691534) (lf 1144024266716463176) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102158438002440724053245970) (lf 698139315498287116) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576181) (lf 1044909887320686600) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114358941237388) (lf 1135001672419401772) (lf 114358941237388) (lf 114358941237388)) (node (lf 12953510069) (lf 9371720695450234617886) (lf 12953510069) (lf 12953510069)) (node (lf 1810635) (lf 1130531059751780372) (lf 1810635) (lf 1810635)) (node (lf 14093884496544902398014) (lf 108862657576996) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7896026202252887867526) (lf 16912449603) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4228243487) (lf 7896026213243641315372) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 1130533259848810532) (lf 942181) (lf 942181)) (node (lf 3326245) (lf 1153049061109858372) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 13221798021) (lf 13221798021)) (node (lf 7046766629) (lf 1134992878205894684) (lf 7046766629) (lf 7046766629)) (node (lf 876619) (lf 117661166649416) (lf 876619) (lf 876619)) (node (lf 16040943787) (lf 1130534363923857512) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731940485) (lf 139648178307139) (lf 9731940485) (lf 9731940485)) (node (lf 1369119578441187344) (lf 9371657643955939688476) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 102762974708232082422267924) (lf 1044920335097200652) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 69826975031351) (lf 82472901722126) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10182981046450943836164) (lf 1135006070465912884) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1007679) (lf 9371900839435329765406) (lf 1007679) (lf 1007679)) (node (lf 6510321693) (lf 1044920335768289302) (lf 6510321693) (lf 6510321693)) (node (lf 17249050817) (lf 127556503011396) (lf 17249050817) (lf 17249050817))) (node (node (lf 10478020865789331144716) (lf 1143997877900525584) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 581699) (lf 139649520484396) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1130531060959739942) (lf 1990891) (lf 1990891)) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3187075) (lf 13355786375) (lf 13355786375)) (node (lf 7315234859) (lf 139648178307112) (lf 7315234859) (lf 7315234859)) (node (lf 15906414733) (lf 698134917183275016) (lf 15906414733) (lf 15906414733)) (node (lf 140203773485231) (lf 6124958618387998687240) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81604190059559036492267526) (lf 774706001822973982) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 11363716799950764785684) (lf 9297942725255005323292) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 65426915254295) (lf 747682759824424974) (lf 65426915254295) (lf 65426915254295)) (node (lf 9372058511608756486326) (lf 8560027918612425900046) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117110136348821) (lf 12885450816) (lf 117110136348821) (lf 117110136348821)) (node (lf 2056363) (lf 963865983540641832) (lf 2056363) (lf 2056363)) (node (lf 794719) (lf 16845946950) (lf 794719) (lf 794719)) (node (lf 3482023) (lf 15570108504) (lf 3482023) (lf 3482023))) (node (node (lf 122606218043535) (lf 9297870661063897497616) (lf 122606218043535) (lf 122606218043535)) (node (lf 8412670170696942895236) (lf 9371900848231422787630) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 1130531062973005892) (lf 15906709733) (lf 15906709733)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3473751) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044026257412) (lf 9371756716550672252944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 48933166964745) (lf 9298023804341949300790) (lf 48933166964745) (lf 48933166964745)) (node (lf 6912794663) (lf 1130537660177088582) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187370117) (lf 89619861667856) (lf 110511187370117) (lf 110511187370117)) (node (lf 3154436111) (lf 963870386016665654) (lf 3154436111) (lf 3154436111)) (node (lf 12322920488879407022094) (lf 137997836812296) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 68727329415221) (lf 1153012773199069192) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1140957193) (lf 1597480) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578646) (lf 117658213859356) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332425) (lf 738675560972320788) (lf 53332287332425) (lf 53332287332425)) (node (lf 2072701) (lf 130851816718356) (lf 2072701) (lf 2072701))) (node (node (lf 100615582834823) (lf 1144030862041055299) (lf 100615582834823) (lf 100615582834823)) (node (lf 12684992669) (lf 7084333445201925619756) (lf 12684992669) (lf 12684992669)) (node (lf 1585320401457348688) (lf 2097403) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3490077) (lf 8560181053094384680996) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483200005) (lf 3514795) (lf 2483200005) (lf 2483200005)) (node (lf 819750800901554310) (lf 138548129792016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455614601) (lf 9371846814931498893376) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282128667113555558440) (lf 130849266401307) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1155085) (lf 86871619690526) (lf 1155085) (lf 1155085)) (node (lf 1071961176664227982) (lf 1144030863786229844) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16309215443) (lf 16845471756) (lf 16309215443) (lf 16309215443)) (node (lf 16980549813) (lf 7305550241306580729868) (lf 16980549813) (lf 16980549813))) (node (node (lf 1543675923) (lf 954858784151855150) (lf 1543675923) (lf 1543675923)) (node (lf 1581239) (lf 7822230222052832739358) (lf 1581239) (lf 1581239)) (node (lf 1827019) (lf 1130537656821645332) (lf 1827019) (lf 1827019)) (node (lf 9445881521099734106334) (lf 129753378816036) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 10268893333) (lf 1144052852273938499) (lf 10268893333) (lf 10268893333)) (node (lf 12953575583) (lf 9298023798844391161900) (lf 12953575583) (lf 12953575583)) (node (lf 843811) (lf 1107975678689460260) (lf 843811) (lf 843811)) (node (lf 3309863) (lf 1044943972181147718) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1543577607) (lf 3309933) (lf 1543577607) (lf 1543577607)) (node (lf 3154485291) (lf 864778000074801182) (lf 3154485291) (lf 3154485291)) (node (lf 14027415749) (lf 117661971955796) (lf 14027415749) (lf 14027415749)) (node (lf 16980484331) (lf 140754334580840) (lf 16980484331) (lf 16980484331))) (node (node (lf 95118293049477) (lf 900805692213452828) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 10469310492) (lf 12282405043) (lf 12282405043)) (node (lf 117112149942421) (lf 1071941932861472780) (lf 117112149942421) (lf 117112149942421)) (node (lf 13798700558169410289718) (lf 9076473702282449567758) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 99516071190675) (lf 12215148598) (lf 99516071190675) (lf 99516071190675)) (node (lf 1548467) (lf 139648580960286) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 1130537656955863062) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 17181474884) (lf 3162371) (lf 3162371))) (node (node (lf 846763051944411276) (lf 6641530507245635469328) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630403) (lf 100067235512366) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 1130534359494672422) (lf 1990819) (lf 1990819)) (lf 3473723))) (node (node (node (lf 11208417415) (lf 3416479) (lf 11208417415) (lf 11208417415)) (node (lf 7315234853) (lf 954857689203769388) (lf 7315234853) (lf 7315234853)) (node (lf 1062963874826322060) (lf 698139315229851656) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 131407344877742) (lf 8559928836122088685576) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 96216999387271) (lf 900806791725080606) (lf 96216999387271) (lf 96216999387271)) (node (lf 16443154611) (lf 7084369465202851627036) (lf 16443154611) (lf 16443154611)) (node (lf 103367511432038939215151174) (lf 1130512367651176462) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17249001705) (lf 7674728318260832927758) (lf 17249001705) (lf 17249001705))) (node (node (lf 7822230220957885309074) (lf 954873085252239432) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362575925) (lf 12080021544) (lf 4362575925) (lf 4362575925)) (node (lf 8523604055) (lf 1269848) (lf 8523604055) (lf 8523604055)) (node (lf 3211529) (lf 2097240) (lf 3211529) (lf 3211529))) (node (node (lf 999903581552459918) (lf 819734300642836496) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 127008023060679) (lf 138550143057966) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906676933) (lf 1130534361507938372) (lf 15906676933) (lf 15906676933)) (lf 3162439)))) (node (node (node (node (lf 1204363) (lf 3293529) (lf 1204363) (lf 1204363)) (node (lf 1026919682631049378) (lf 9371765723749927010320) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120437257) (lf 9298113876334496874550) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 114359611883600) (lf 15638257831) (lf 15638257831))) (node (node (lf 900799099506311300) (lf 810727102260609040) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91277957943849737030778894) (lf 900825488791502912) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510223377) (lf 1071941932593037320) (lf 6510223377) (lf 6510223377)) (node (lf 13724936101522781798452) (lf 1153029265873731592) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10035389073414974177288) (lf 810742495423397932) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12282388647) (lf 138548935098396) (lf 12282388647) (lf 12282388647)) (node (lf 778333) (lf 882790749048438804) (lf 778333) (lf 778333)) (node (lf 141304224719085) (lf 140747421188116) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 118208171532435) (lf 1135024762163740739) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564735) (lf 6715425585324827770924) (lf 1564735) (lf 1564735)) (node (lf 141302345474257) (lf 1130511269615927332) (lf 141302345474257) (lf 141302345474257)) (node (lf 3440927) (lf 8560226090190170095654) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000343173) (lf 3228003) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 774704908015599644) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128106595131529) (lf 9371900858127027437632) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241481) (lf 135250333057112) (lf 15638241481) (lf 15638241481))) (node (node (lf 9887652990688889487364) (lf 107214598766646) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154485265) (lf 16912679036) (lf 3154485265) (lf 3154485265)) (node (lf 64327135158293) (lf 1130494775330652172) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104664461493) (lf 9395961868) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12013723795) (lf 900818886352986164) (lf 12013723795) (lf 12013723795)) (node (lf 1482905) (lf 9371765731446508404766) (lf 1482905) (lf 1482905)) (node (lf 2056403) (lf 747682760361295894) (lf 2056403) (lf 2056403)) (node (lf 9408965512754617893054) (lf 114360350015526) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 237595) (lf 783709907710230544) (lf 237595) (lf 237595)) (node (lf 17114325175) (lf 7896161321232462676012) (lf 17114325175) (lf 17114325175)) (node (lf 1925349) (lf 1130511269750145062) (lf 1925349) (lf 1925349)) (node (lf 3178801) (lf 1153049061915164752) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2617368583) (lf 3277173) (lf 2617368583) (lf 2617368583)) (node (lf 11745468587) (lf 1144001176972279838) (lf 11745468587) (lf 11745468587)) (node (lf 13624713357) (lf 123159664394326) (lf 13624713357) (lf 13624713357)) (node (lf 139104127590573) (lf 1130538762373087342) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 6346382602072256233604) (lf 963877533110681628) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16308953267) (lf 7084324429206577840156) (lf 16308953267) (lf 16308953267)) (node (lf 990909030104334484) (lf 1107970729880502284) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 17114783975) (lf 108861181181966) (lf 17114783975) (lf 17114783975))) (node (node (lf 117110136283283) (lf 1144014369366499382) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564851) (lf 900814488306286632) (lf 1564851) (lf 1564851)) (node (lf 1810645) (lf 16845668388) (lf 1810645) (lf 1810645)) (node (lf 3260675) (lf 130855172161606) (lf 3260675) (lf 3260675))) (node (node (lf 8117414155484147122316) (lf 7822122127965194256400) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953940565910847266882) (lf 7896071250339426730030) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7047258181) (lf 140754334040102) (lf 7047258181) (lf 7047258181)) (lf 3375425))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 40134926016521) (lf 40134926016521)) (node (lf 130303739125925) (lf 1144008873553674284) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436432455) (lf 16845438984) (lf 5436432455) (lf 5436432455)) (node (lf 7986913395) (lf 107761266884616) (lf 7986913395) (lf 7986913395))) (node (node (lf 6420178585566483398790) (lf 10603749406) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12148056213) (lf 9297978754052024352796) (lf 12148056213) (lf 12148056213)) (node (lf 135804116164807) (lf 137998239465486) (lf 135804116164807) (lf 135804116164807)) (node (lf 2105589) (lf 891790797451083790) (lf 2105589) (lf 2105589))) (node (node (lf 1237015) (lf 13423370312) (lf 1237015) (lf 1237015)) (node (lf 4094074925) (lf 12885426216) (lf 4094074925) (lf 4094074925)) (node (lf 8523603999) (lf 16846225512) (lf 8523603999) (lf 8523603999)) (node (lf 3457291) (lf 17181769832) (lf 3457291) (lf 3457291))) (node (node (lf 352291) (lf 1143993478645350416) (lf 352291) (lf 352291)) (node (lf 1035937878814244998) (lf 7379562419573154644020) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15369543845) (lf 1130538759554515012) (lf 15369543845) (lf 15369543845)) (lf 3359055))))) (node (node (node (node (node (lf 548883) (lf 3375445) (lf 548883) (lf 548883)) (node (lf 1466531) (lf 9371720687753653223440) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 116560312827956) (lf 48933166964805) (lf 48933166964805)) (node (lf 7047274567) (lf 1044943975603830854) (lf 7047274567) (lf 7047274567))) (node (node (lf 9740205152083120300038) (lf 3506559) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1062952877763674276) (lf 864790094702706740) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449698375) (lf 882790748243132424) (lf 7449698375) (lf 7449698375)) (node (lf 16443662515) (lf 130851011411976) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206178758790) (lf 94568939094056) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1499191) (lf 105563585773596) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 1071941932995690510) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1024123) (lf 1044913185855569934) (lf 1024123) (lf 1024123))) (node (node (lf 10256777044238822162438) (lf 963886881576763476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 8389107741) (lf 1135017065582231592) (lf 8389107741) (lf 8389107741)) (node (lf 14967038111) (lf 16375570548) (lf 14967038111) (lf 14967038111)) (node (lf 3195157) (lf 135255903092846) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3473755) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 9371810759746200797200) (lf 30239724216359) (lf 30239724216359)) (node (lf 48933703852041) (lf 123157516910646) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781927) (lf 1071971070926241872) (lf 16577781927) (lf 16577781927))) (node (node (lf 80396297311661228071944203) (lf 1008885487811190800) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 131404458746023) (lf 1144019868669952064) (lf 131404458746023) (lf 131404458746023)) (node (lf 123709085524113) (lf 1130538755527983112) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662549) (lf 936823495189987336) (lf 16443662549) (lf 16443662549))) (node (node (lf 79724123619464) (lf 1008900880973979692) (lf 79724123619464) (lf 79724123619464)) (node (lf 135801968418967) (lf 10603528222) (lf 135801968418967) (lf 135801968418967)) (node (lf 104576584825608356753915930) (lf 85222083985428) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9335178535360133824700) (lf 135249997512726) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 6715326495144419672198) (lf 15033172035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228309039) (lf 9297969755648862617644) (lf 4228309039) (lf 4228309039)) (node (lf 140752589668560) (lf 1044925283906158628) (lf 140752589668560) (lf 140752589668560)) (node (lf 3195173) (lf 1153030369411907652) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 13221601413) (lf 13221601413)) (node (lf 7046766631) (lf 900805697582202908) (lf 7046766631) (lf 7046766631)) (node (lf 1044949476249747592) (lf 9372081002112122585152) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16040960235) (lf 17181925464) (lf 16040960235) (lf 16040960235))) (node (node (lf 11610988683) (lf 1245251) (lf 11610988683) (lf 11610988683)) (node (lf 3020234769) (lf 7084261378811794538524) (lf 3020234769) (lf 3020234769)) (node (lf 102762974726248130400632900) (lf 936833944040112140) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826975260759) (lf 8560172032700990390284) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 29139004465171) (lf 1008913530995081268) (lf 29139004465171) (lf 29139004465171)) (node (lf 1007677) (lf 109961766567966) (lf 1007677) (lf 1007677)) (node (lf 1810525) (lf 936833944711200790) (lf 1810525) (lf 1810525)) (node (lf 17249067201) (lf 108864805060676) (lf 17249067201) (lf 17249067201))) (node (node (lf 1269899) (lf 954846693550620688) (lf 1269899) (lf 1269899)) (node (lf 175926223028284) (lf 9298122878036193493036) (lf 175926223028284) (lf 175926223028284)) (node (lf 1990887) (lf 91269867700262) (lf 1990887) (lf 1990887)) (lf 3391797))) (node (node (node (lf 9597689991) (lf 3277175) (lf 9597689991) (lf 9597689991)) (node (lf 8633859947400709554314) (lf 117657945423912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906513037) (lf 139654889193596) (lf 15906513037) (lf 15906513037)) (node (lf 8523735147) (lf 630578720528236552) (lf 8523735147) (lf 8523735147))) (node (node (lf 2080497675) (lf 1144000075715338268) (lf 2080497675) (lf 2080497675)) (node (lf 64324987297813) (lf 7379481341585722294300) (lf 64324987297813) (lf 64324987297813)) (node (lf 1761367) (lf 16845488142) (lf 1761367) (lf 1761367)) (node (lf 140204310421719) (lf 135249460641806) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 117110136316053) (lf 963875879145463872) (lf 117110136316053) (lf 117110136316053)) (node (lf 1466523) (lf 864786790262095912) (lf 1466523) (lf 1466523)) (node (lf 16980353181) (lf 16845930564) (lf 16980353181) (lf 16980353181)) (node (lf 3350935) (lf 130855843250256) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399822) (lf 6715326490739862650896) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 9371846805035894243374) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564549) (lf 107762542116932) (lf 7852564549) (lf 7852564549)) (lf 3547567)))) (node (node (node (node (lf 1204357) (lf 3359063) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 6715425569931664982032) (lf 55528894341157) (lf 55528894341157)) (node (lf 57729796874311) (lf 139650057355316) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 1071965573368102982) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370119) (lf 702640711203520528) (lf 110511187370119) (lf 110511187370119)) (node (lf 1062952877763625100) (lf 1144013271600185396) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322848423588385046542) (lf 936833943771676680) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 9224480056519836713138) (lf 1153011673687425032) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1140973577) (lf 109962102112296) (lf 1140973577) (lf 1140973577)) (node (lf 65424633159703) (lf 116558702215196) (lf 65424633159703) (lf 65424633159703)) (node (lf 53332287348821) (lf 1130538755930636302) (lf 53332287348821) (lf 53332287348821)) (node (lf 2089211) (lf 114359142055956) (lf 2089211) (lf 2089211))) (node (node (lf 87421443301511) (lf 14228676692) (lf 87421443301511) (lf 87421443301511)) (node (lf 12685058221) (lf 15033172008) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 16509788278) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375389) (lf 17181884534) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1409392645) (lf 3375457) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 9371900831738748370960) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 128106595147973) (lf 7822320312737077985344) (lf 128106595147973) (lf 128106595147973)) (node (lf 1621353597059760200) (lf 127553751547992) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11476787339) (lf 1134986279256612880) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260774) (lf 963886878691082324) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430150867) (lf 1130484879725854732) (lf 14430150867) (lf 14430150867)) (node (lf 134706483601589) (lf 9003056017858387312648) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 114358941237384) (lf 1144008871808360492) (lf 114358941237384) (lf 114358941237384)) (node (lf 12282405017) (lf 7379481342685233922078) (lf 12282405017) (lf 12282405017)) (node (lf 2056413) (lf 1130533258775068692) (lf 2056413) (lf 2056413)) (node (lf 14093884496544365527102) (lf 114360215797796) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 7896026205551489900678) (lf 16913031292) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8523341871) (lf 100067101294636) (lf 8523341871) (lf 8523341871)) (node (lf 827459) (lf 1071946881670430756) (lf 827459) (lf 827459)) (node (lf 3162407) (lf 936857580050448454) (lf 3162407) (lf 3162407)))) (node (node (node (lf 7231862348606289805445) (lf 3195245) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727112224777) (lf 1144000077460652060) (lf 57727112224777) (lf 57727112224777)) (node (lf 614411) (lf 123158724870216) (lf 614411) (lf 614411)) (node (lf 9224444023324234301610) (lf 1130537662458789992) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95118293082253) (lf 711654507528044572) (lf 95118293082253) (lf 95118293082253)) (node (lf 1369129474045837328) (lf 774704900767809564) (lf 1369129474045837328) (lf 1369129474045837328)) (node (lf 102762974726246480931749908) (lf 1130531059214909452) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13798732086116386390102) (lf 7305586271203111387150) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 10182981059645083369476) (lf 1144021519816441908) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 417819) (lf 117658348077086) (lf 417819) (lf 417819)) (node (lf 8389369941) (lf 1130531059885998102) (lf 8389369941) (lf 8389369941)) (node (lf 141304224555201) (lf 130855037943876) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 10478164998020038606868) (lf 5829873768000938803216) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 614467) (lf 98967723868206) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1062940781927301158) (lf 1925315) (lf 1925315)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3219847) (lf 10134610055) (lf 10134610055)) (node (lf 24741897609229) (lf 810742501127651372) (lf 24741897609229) (lf 24741897609229)) (node (lf 15906611341) (lf 1130480481410842632) (lf 15906611341) (lf 15906611341)) (node (lf 140203773452463) (lf 7231763262812585050120) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 87420906365067) (lf 810734798842003486) (lf 87420906365067) (lf 87420906365067)) (node (lf 11363716799950764670996) (lf 7822230220953321111580) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 65426781003799) (lf 1130494775464869902) (lf 65426781003799) (lf 65426781003799)) (node (lf 17249001717) (lf 8781388847497343172622) (lf 17249001717) (lf 17249001717))) (node (node (lf 117110136283269) (lf 13087801408) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056347) (lf 11677319208) (lf 2056347) (lf 2056347)) (node (lf 8523620447) (lf 13959913552) (lf 8523620447) (lf 8523620447)) (node (lf 3514795) (lf 15972810840) (lf 3514795) (lf 3514795))) (node (node (lf 855771350710796430) (lf 9371657637358869921808) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1630279) (lf 117659421818926) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 1062957274601717828) (lf 15638241477) (lf 15638241477)) (lf 3260741)))) (node (node (node (node (lf 1204359) (lf 3178841) (lf 1204359) (lf 1204359)) (node (lf 99517413499013) (lf 7822239221555506102288) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729259986953) (lf 9371810780636921724982) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 1107994370387132486) (lf 16040927463) (lf 16040927463))) (node (node (lf 110511187435657) (lf 107212047712272) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449468967) (lf 12215058486) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1044920334828765192) (lf 1712209) (lf 1712209)) (node (lf 68727329300533) (lf 7305793433487435923464) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 44531361882121) (lf 139646432993320) (lf 44531361882121) (lf 44531361882121)) (node (lf 11437512780695877238806) (lf 9298122869240100470812) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1549291054346977364) (lf 1130493676355878932) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 14020088513050675216444) (lf 134150351650836) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 118207768879239) (lf 1144030866671910996) (lf 118207768879239) (lf 118207768879239)) (node (lf 16980091053) (lf 7379481350381815316524) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457315920) (lf 747687708499165220) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522845) (lf 140748494929956) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630683653) (lf 3539297) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652258) (lf 139647641436176) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128106595147913) (lf 7896161332227578953792) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621353597059530792) (lf 130852286480472) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 15944059559947) (lf 98966247473187) (lf 15944059559947) (lf 15944059559947)) (node (lf 8781505959233624260750) (lf 14362542166) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14430134419) (lf 738675560435449868) (lf 14430134419) (lf 14430134419)) (node (lf 16443547861) (lf 639588118806249484) (lf 16443547861) (lf 16443547861))) (node (node (lf 10134659219) (lf 11677491246) (lf 10134659219) (lf 10134659219)) (node (lf 1499289) (lf 98966650126366) (lf 1499289) (lf 1499289)) (node (lf 2056415) (lf 1130538756333289492) (lf 2056415) (lf 2056415)) (node (lf 9445881521099734106302) (lf 130852890460196) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10268893321) (lf 702645114417414160) (lf 10268893321) (lf 10268893321)) (node (lf 17114341567) (lf 9371810775139363586092) (lf 17114341567) (lf 17114341567)) (node (lf 942147) (lf 1130538757407031332) (lf 942147) (lf 942147)) (node (lf 3326247) (lf 140750776631366) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2617319431) (lf 3285391) (lf 2617319431) (lf 2617319431)) (node (lf 3020251147) (lf 954849992622374942) (lf 3020251147) (lf 3020251147)) (node (lf 15906513099) (lf 123159530176596) (lf 15906513099) (lf 15906513099)) (node (lf 139104127639725) (lf 1130534364192292972) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10537246853) (lf 900827138327379996) (lf 10537246853) (lf 10537246853)) (node (lf 12148170899) (lf 6420241642551826022428) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 1130534357749841932) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086115580952630) (lf 90169483231246) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 117108257235091) (lf 12214362166) (lf 117108257235091) (lf 117108257235091)) (node (lf 1548459) (lf 783720896249823272) (lf 1548459) (lf 1548459)) (node (lf 1843421) (lf 1107970730551590934) (lf 1843421) (lf 1843421)) (node (lf 3187075) (lf 114362497499206) (lf 3187075) (lf 3187075))) (node (node (lf 990878240020267148) (lf 6715317483540607893520) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663171) (lf 9371765740242601426990) (lf 1663171) (lf 1663171)) (node (lf 8929278100447367282850) (lf 1130537658029604902) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506491))) (node (node (node (lf 13355901063) (lf 3441021) (lf 13355901063) (lf 13355901063)) (node (lf 7315234829) (lf 963864888458526764) (lf 7315234829) (lf 7315234829)) (node (lf 1062970472298791052) (lf 1130484879457419272) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 139654017663150) (lf 8559955857719852957704) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 96217938927759) (lf 954849988058832926) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702322573461) (lf 7379517370382741323804) (lf 134702322573461) (lf 134702322573461)) (node (lf 103366625961301253300994070) (lf 936833944174329870) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2105591) (lf 882783598196326414) (lf 2105591) (lf 2105591))) (node (node (lf 7822230218758660702340) (lf 963880277192015939) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362575917) (lf 1135006070465789992) (lf 4362575917) (lf 4362575917)) (node (lf 6376054815) (lf 1007704) (lf 6376054815) (lf 6376054815)) (node (lf 3260681) (lf 130857453863016) (lf 3260681) (lf 3260681))) (node (node (lf 8191210140077751713934) (lf 864770297587630096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 118210990497927) (lf 139649654702126) (lf 118210990497927) (lf 118210990497927)) (node (lf 15906676901) (lf 1098986071620747332) (lf 15906676901) (lf 15906676901)) (lf 3211591)))) (node (node (node (node (lf 1597579) (lf 3342681) (lf 1597579) (lf 1597579)) (node (lf 1026915284114751620) (lf 7379562399781945344016) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745221) (lf 9371900852629469298742) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577847527) (lf 138002668650576) (lf 16577847527) (lf 16577847527))) (node (node (lf 900803497552822404) (lf 864770297789153296) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 96218744414351) (lf 954868684320047168) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 1130534357481406472) (lf 53331750363153) (lf 53331750363153)) (node (lf 13724936101522781667380) (lf 7674737322161552801800) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 79724190736521) (lf 864785690951942188) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292327) (lf 139648446742556) (lf 12819292327) (lf 12819292327)) (node (lf 761939) (lf 1130511268542185492) (lf 761939) (lf 761939)) (node (lf 9445872513900345131228) (lf 108861718052886) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118209782145171) (lf 1135024766928781398) (lf 118209782145171) (lf 118209782145171)) (node (lf 4362592311) (lf 7084360466799689891884) (lf 4362592311) (lf 4362592311)) (node (lf 1153045214564942032) (lf 891802896575283236) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3473695) (lf 9003056034351061729318) (lf 3473695) (lf 3473695)))) (node (node (node (lf 11074084997) (lf 3260771) (lf 11074084997) (lf 11074084997)) (node (lf 2751782949) (lf 783712107270357020) (lf 2751782949) (lf 2751782949)) (node (lf 128107132035209) (lf 117660629778496) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108541542600) (lf 138005219033176) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321394720907) (lf 105563317362752) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362461225) (lf 17046896766) (lf 4362461225) (lf 4362461225)) (node (lf 64327403610181) (lf 882790748511567884) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664330421) (lf 129751768203276) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 14161207443) (lf 954870335466537012) (lf 14161207443) (lf 14161207443)) (node (lf 1581209) (lf 7822284265248361283614) (lf 1581209) (lf 1581209)) (node (lf 1728667) (lf 1130494776001740822) (lf 1728667) (lf 1728667)) (node (lf 17249067261) (lf 11140792358) (lf 17249067261) (lf 17249067261))) (node (node (lf 253979) (lf 810731505474502672) (lf 253979) (lf 253979)) (node (lf 12819226783) (lf 116559775957036) (lf 12819226783) (lf 12819226783)) (node (lf 1990885) (lf 891803996086911014) (lf 1990885) (lf 1990885)) (lf 3211569))) (node (node (node (lf 4764852231) (lf 3309941) (lf 4764852231) (lf 4764852231)) (node (lf 11611234443) (lf 94568200896552) (lf 11611234443) (lf 11611234443)) (node (lf 14832771269) (lf 138552827412566) (lf 14832771269) (lf 14832771269)) (node (lf 15906676909) (lf 1130538762775740532) (lf 15906676909) (lf 15906676909))) (node (node (lf 1171471) (lf 1008913529384468508) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 94568469331996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098999269653364884) (lf 1130538755796418572) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 17114783959) (lf 114358739402766) (lf 17114783959) (lf 17114783959))) (node (node (lf 86321931657349) (lf 1144021519950659638) (lf 86321931657349) (lf 86321931657349)) (node (lf 1564843) (lf 963864884028997672) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 11141341222) (lf 16980353237) (lf 16980353237)) (node (lf 3285391) (lf 135253218738246) (lf 3285391) (lf 3285391))) (node (node (lf 1302559) (lf 85771570872336) (lf 1302559) (lf 1302559)) (node (lf 11953940559313576148996) (lf 105564793733166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7047258149) (lf 891820488761327684) (lf 7047258149) (lf 7047258149)) (lf 3408193))) (node (node (node (lf 9740061023700435124228) (lf 3383707) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 103915460010125) (lf 819750799894036526) (lf 103915460010125) (lf 103915460010125)) (node (lf 6376005703) (lf 738675560167014408) (lf 6376005703) (lf 6376005703)) (node (lf 7852679251) (lf 108860778528776) (lf 7852679251) (lf 7852679251))) (node (node (lf 711647915559436422) (lf 13087522846) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 16443154597) (lf 9371765730346996776988) (lf 16443154597) (lf 16443154597)) (node (lf 135804653068487) (lf 1044920335231418382) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007273) (lf 8560181040999756775438) (lf 2007273) (lf 2007273))) (node (node (lf 30238650327059) (lf 1135017065582231619) (lf 30238650327059) (lf 30238650327059)) (node (lf 4094074909) (lf 1135012667535654952) (lf 4094074909) (lf 4094074909)) (node (lf 15101321431) (lf 15838961772) (lf 15101321431) (lf 15101321431)) (node (lf 3195149) (lf 130857722298476) (lf 3195149) (lf 3195149))) (node (node (lf 417827) (lf 6420241635954756255760) (lf 417827) (lf 417827)) (node (lf 8486466154191170060422) (lf 7896071253637961613364) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9003074085041038983332) (lf 936857584546742342) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3408207))))))
set_option maxRecDepth 524288 in
private def p31785 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x435613283708daf43543f546d38dae16c4369513d805a42f289dc1fb0c2a08b289cc61d210144de14a822aa26b0a440835133879a184427483f2a263210c319512f878644b62c481f29097212c3db512b905a1ed2894c7fb224b449431751278a6a11c2892c82d1091448e85b8842a2430a5c11550bd8796179c25f83e08a170f5421890bc8a131424299850aa0a701e4829511f895e141a88ec4c107c119e61e98678a2270c3c889484b8fb6212c318511b8c2213cc1f95119a1fe016488bc849010a1de64168778a22707ec889511585220412889c60900c208b21fcc3d507f1444603983fca21f1554886c57f0b4140be03c902ea217064c2c38506a213058c2b084dea20712848814ba78b721b3c41d886f10c506be1bd837506ee2e9a0d5c1af002e06aa883c201008a086a882c13702e1440e2aa85a0a20300740628fdaa1ff181c31a50fd8bfa088a26ac4d50a8943ee05480dc847b0eec1df823ca1f31c3c08242798fb6212a108c1f9006209e410850f7826e05da87ac0a901f943ce29b8370827f070c09f8544a1e31d442d345a9876642622d3c5a90a52169a3ecc88906a21f9c3ec50ef862a43b644187cf90d61f3a0edc1c103b543ae2c185a0a1d312c4347485b90de216a873c0a901fd4396399867084bf081412f8022a1c700642eb50e1879a01941f9485d90ae217286fc35906d60a1286ec2030c46175a86dc6770ee54366311806b0471435e04187a78f4e43564378774a1a7211c3e0c8650f81434631990cf8456433633b8842a19721b43de50c98106431e3fa886d0ee5431600b801d01fd430e214840f1919430612e82aca17f131c43b880b90d6202a85ec04107d921ce2eb87110d1215123b4c8730ed242ee4188592a1730de41e343df87960f7a85bc86d0fe942d685a8f41047e3cca85ac24d048e3caa859c5310a8611ca858c1f9042142be1568674a15b0f2c2ee841b07bd42ae3c087a8a15319d412e8370a14f177420f8634a14b429408c810d1dbd429675981131d75428e35f8722a14304dc0b9509f8b120f0c39d4839877620e284ec55d07c611ca84dc1bf075a03ac0f341f3838607ca84ac5812129426612e82b2a12f1c342af86b30e4d4256387874921270edc39d50918ed61e72847c1bd0b26130c0e747258ac61c920bdc70d0e461c9434285f30bad05d60ba800f02f5028e100803f0bf60bfc11040a18146002c050475b80d202823acc0090eb61d62200c0770801423638786d90e7214cc347508b8b2a1cbc844c87d105d406e0028001203510061ea85010c4a1002843c3c10e7942162f8863ea107177c108508184060c8411d507f8406187411c507d8c0618da83dc2dd06e141e62ae8476903721b4421475f8ebe206c28c5077826e06b239ec70f0e7941d61018234a0e70f4c100804d004541c62578544a0db10bc831485fa0da18d23c3c86f0f0d1d8e3b1885ea0df34246838544a0db419c422506b905a1fc2834c81920cf21bc3d350658866418e30d90608f5b012418181768ecf1d9c3d640b3838e02ca80dc51920360f82809c85710351e66809879887f70f541fd506187aa0ff282fc62120bb18a4157505b8406416a829c3d520a51dc63d185950ee220da82dc23b0c3a18a42225047a08e1e6282cc6650565415e247876d0f3d3f5e417859490033f5c40050558e1e08f431186270e79414e31483fca0a3189c11d504f840608f2826c137034d412e25085a0a0930e540ec504790fe20ba822c16b02b6008a821c15702ca008a0ecc56103b141062ae84dca07f0f54200503d87aa18a420050278382409a81dc2030c5208f281cc557094211ca81bc4af09c51fb63f6878190ca1e0281ac38d079140960e090248ffb21fc3fe478990ae1e22428c86510a140ce3868724a06321bc3f5502f8c5208ea816c82f101f21fc407502b8f2220c23b6c76d1001404e43f88709027070c809476b8ed6204a814c1c12025409e2b290258716076a811c7f1105a1eaa810c56308f1407e1c48ff8a03b146480dc7eb10de20623cac5650f29404e2b390128e6f1c3c39b50198c6a405e3f5886f108940560e181c701fd404e1cc81daa023191c331500f8f9221ac43b500d84ba0aba805c5c70b9a19c2804c5bb0b7a19c2803c76f10f1401605a86511ff1400e0b783eb09c9400643e88709fff0cac1b282b69ffb035c0ed4ffb840a081c1b84ff984ba0a2a7fbc7af10da1fa27faca2905922ee27f9c2cb14513fc638683970cc21c9a7ecc7071fb13fbe033809d001a03fa7f6cfdf078d3fae3ef879190ea1e427f4c38f050907d607d81f4827f04fc0f947c790ea1f1a7f3c3d707b2151227cc4ab09f13f960a2869109bd0b5616a8fe384ba0e3c1b84fe1837a154c0e74fdf9f9e1f7a7eec39102c23f027edc1db03ae0e440bb4fd98aa61c5a41cc1c3032207ca33cc5f907d919de43687ae820b19dc2e286788207040c00a81048fcb1dc43f247578eae20e42dc4fd790b222123ddc8590f753f5609b80229fa7070c0fa4fd1895e137a7e7c87510e53f363ee8fcb90fe1e627e4c8870f4320d43d0487d90fe21f27e3c38f050d3f1643e887f0fb91e560e080db072a076a3b7c76f0f293f0e2b6859483b307040b181d89f8307040ec4599837a15341bc81ce8b2f06fc2b883a303c914762cc851d0b2d3efe327836b0a89) (ReplayFast.packedGroup 6 0x14cc26e51cd8e02169a796cf2d1dad472e80586eca3930d5c0ed51c78bb218ba796cf2d1dae01b47978485207e188479b51c58602136a8e1c8450c5d47063eb878e8fd71fac3f351bf8aaa137288cd11921a146f681888450c6d46ee1e191b98b123f4a8dbc84321fd46d64248636a36740c442290a6a3630c1c0d651af82ba050a8d6c0332159179e2f383e0a357177443251a9852a08aa8d3c38b1f8146961da81eea347448c31b51a185ae050a8cfc56503ad467626e853b08e518e629a85a08c6f18e42d58636a337160c0f85199908618ba796cf2d1e5d136626c8678a32f01b41fd519580da21ba8b9c61d0c7d450e2c481f6a26f114c05951259b3e36842a24fff87723ffa88dc5ed0c7d446686690a2a1b3428c2ee8037108a40c41f050d180ba0a54304822aa1471774319508f8c420ffa796c4831e59420e30b863f0e8a402283ec0bf004541562c18fd2a03300cc2ee90192159400e2ad81d69ddf120c2408eee9ffb155c2d24fdb8a66137a7dfc623047121fe2ec86308f131e2400448758c520ffa437c61b07fd21b62a6908e846b01d411a486b882e4462433c1c11fb5219630490d090b3182483e48578c124492426c20320a921063898fbe907f104c8a1483d80a645ca41ac057226d11ae032846a90670f3488d482d83f2420a415c70d214520a62ae9002839f06f40e741e1837e07820f3c1bf03cd209e2b28ffc8e371c1c38d421583f20852109c1f9042507460de81d0839b06f40e643dd87960f720f4c1bf03d107960df81e483c706fc0f1422f83f608ba114c1fb04510fce1e683f2845707ec11541f5877e07d2398c7090e611cb6384872c8e571c2439547178e0e1c5a38cc7070e311cbe384872e8fcf107c86c47a38fce1e8a3cbc7e70f2d1f5641a87d48fb720d441947658fb61d923b0c82d0ec12076416881c8ff720b43fd464590b21912053c859014d1e1642c87848f9321ac3e447d390ea1f4a3aec8750eb91f5e43f87d68f9721fc3e547b990ae1ee2412c85710cd096e432825a8eff21bc3bf475590da1d52322c84d0c8916e642085b8904720fc2dc4821907a16e2293c82b0a4d201641285269007209c29347d79042149a3eac8290a4d1f4e4118526895b201425647b9900612b21a8c7d706a11df63ea83508ebb1f4c1a8425b8f72096a053c77d014d00263ae80088eab1d5400447618ec200223b2c765001145460e09150a32718841fc513b80ca44ea8a3c415228d44461ea9110847b080c11e50fd840243f2874c71121d108462f282108e4b1c34392509b8af6426a849c70f2125420603a9080a10b18748424143838a050a347c7110d1d099e10282668e6b1c3c39a47398e1e1ce239dc70f0e7508e61018238846f080c11b41d5838207520ebc1c103ad07760e081dc8447080411142218402088210ec2010439087e100821e8c9f1c4c32747238e1a1c8a390c70d0e411c7e386871e87ff0f541ff42df840e0b7a25cc3d90971086e100821a83e3070c0f841f7838607da0f7c1c303dd1c9e38687269fb30e1c7ec432980ea0ca2280c6250a0144e603a9138a13f1c3c84f503b80f240ea7f8c5631fe108d610181ab01ee08d28c8c4af0a05463e0c48022a30b107c8c2518d8d661d4a3adc1b70eb50a3e2ee87f121b10a261448357051d462e21890608543149c1a882a11051447620f911ca1b300dc88e50d1848e434240dc06d05ab1884830422d8c0e08b440d90fe854f0ee416a42a1906a1f5a11dc06b0406436431182a1054e08ea867c6230ce11fd617081768f6f01ac87247af8fb61eda116c1fb079a1ebc3fa822d07e60c1c27381ac847708ec18ec31d06e141f612381fb20fa0a5c8675125848e18da868c1fb052e43423f8d1250fe146262ed862ea30f16148435185806e429c80b911ca11715bc8455051a19a18d2194c203065241428c1c2030646189c11b51018aca4402872c20321c94606418880990ea20228bfc2e1029d44761e585dd223945f631a916d22ed45d61e69174a2f701e481e44d78276151226ac4d709a90f861e583e0a2f307ec116410b8216020a817c203205d45de0148084a2eb13ac1f9512183f64482817c321205d45ce3049136815b02b42a251718bba45be3018632a287176c87f50e58c4e450a3bdc64721c909e63bd82790c6545b613c877aa2d717bc31f47d183721f4227fd0db00fd13f627f84fca2d3186c2019060a2cf01cc873450187aa01dc28083fea2cb157426f51638c360ff61ea806d07f9458630b863e909f21bc427515f8bce1314350478390da1e0a8aec2770bc6453a17dc2fb0599456e00e81068fa300f404f478b90fe1f441a847778f16215c3bb5159826a130401b814ea26f07ec1229136a2af173433a515587aa186c21b83fc903f080c81744e58366027a270c4e10a5613923c6c1350982061c28c878d0fb6207a8a9c6e50a110fb61e983eca2a315840eb50cb8a7614d428142fba1961eba179c2fb05e60dc23f5c7eb098221bc40c851aa29f1904329514d8b92172c011512b85220402235c3cd061e446c89d912b0ff51176235845d0a8913f627e8544a297191c33891498db2175a8a3c05922654516217863e907721bc41d85b890c3080c11d47638ec61fc2044c86d10c1021e04380010111450e191823aa283191c33a5077836a41da89fc7910f35)) (q (ReplayFast.packedGroup 6 0x4d560ce81a300454d4e2b78709037a15343e946bd87a60f5c23846ad8d5a1af42eb53518776161c0d281f2a69f1124221861b207d4d362a69330a6970eec0c881eea693161c0c981f0a68f123c9a2c76d10294d0e2c3819303e54d061dd81a103dd40ae2a693312056164a99fc49d0ada4cf62a69331267740ac2ca533981c612740f390470a3917e62fc84d907da4cde06b81dca66b14ec29a8506a667411c2c95331870602ec0e8532f8ade15c45a2532d883a106c7584fa99f523a742148faca65702d4096c0df02594c561cc8722a5df159c977500f8ace4c52177d00f05dd4c6e2b3931aa6530f0415ac6df0b0a1ce2158c2b506be0ac2993c16322a14c0e1c89302a64b058c26e53238b021d14990c3c10e754c7e2ad8fdca63b220c396531b82c24c5298cc0d120514c5e3a585a6a62b0e647e05313873240a42338724a62303440eb52ff8ab24bfa11bc627046d0bb634c82eca61f12dc0a1530d8aae4bb295cc749071a156495c8722a5fb15f41d886cd25f94c2e2ad874926094c260389074a5c74b8c43b5307876215f439753058b02168a981c16103a94c062fb821ea5ff1d3c81952fd830a1cc47e481e8a0b3037c82c52fb8bee087297cc6e10e714bde2aa9278a5eb17ec2fb8726a5e7034481352f185a6082c17552ef873240ca976c5810e8a168a975c39903b14ba637b8508a5331a6494c52e7828a1322972c74b251d4b8e40584caa5c30e9439652df87021a6438b52dd894a155c2d040c18196030401152cf8d664b3a96dc53508ed4b66229847725af11cc96ac5f507d94b4e3ba8080a5a3137c29d8476a59f0e5c3a585590e454b36876872ca597059c26f529987024a6438b52c98f9e1e72963c07105654b1643e872ea58716042d052c18966050a406c79710194afe06781d505160a140af92baa57b0a1495dc5f704414ae61db85810de61ce295bc6510e314a1e1c49286a56b12bc2824313844e0c4a959c4a50b4d4ac62ac92788c7318e423b52af80e2008a956c8790fb6163a937c12d02620a14033926ea557034c14551cb8c3e472a954c58310711f6638486cd05a61f62953c38d250d49de1df9276a54b0ec439692a39f92079a950c62507f14a7e400848ca53b19ac397529b8af606141f8905703d14a6680782eca52f1cbc4008492a52b12bc26d529382da3f02948c66b17e94a3e35a8722a51b1f54443528b9016131a944c6b30e451f663ec8730a50f0ecc1e452858af20fc43668511095613d2941c55b234d4a06366872ca4ff1d4493a527d8aaa49d429984daa4f70b4c3c552798afe168a93bc0f720a949d62aa85a2a4e703dc1595271a0124582937c03f013d49b62fd821ca4d7033c0ed52698092086a933c76d091d49962f8821ca32b156c81251458ab6076a863c07707f51e163c2879ea027015c20a8615010a431c1f947ef8bd648a23bec4c10a36404c01b87ef241d113e4de80eb13710c362f88309807e087a138c437232909ae2f791448303014c087807e814f07e41e687750ee6419c33b90b7216244ec1f9827104d60c3418481810efa1d6422780a69fab01bc7ea52638c2a08aa930d229022a435a827c071209d456e037915b036104ee09d8170a4bf00ac08a90d72499497608a8086a4b7020c3bc884921fd49662c08738a4af01cc16a45e7898a179a7dfc0711f7d455e30486348b8f171c8ab5243885218da3d3c5fd2485084e12585e905ce01fc3d38212a47f012491f47f58bd61fd292ac5871fa51a1e34382dea4a717f402682a6860701242fd83030441494640884f4a147020c3bc88492145493e2ef90fea49b177c914524ba36a021a924c083236b1de48da52478c0e105c01585df24811936326826690bf177c301885f245145be2ef916e84f309e4085c02700a6042a922c2ff0441490e02683eca48309e40415201809a480226cc04b09b144863079120a47f17c491ec2fd044148ee03c906ca473183c41a52338c3648ca91bc5eb07bd193e228864ea46b020c86d822aa46710cc88852318c3618fa917c6290471482e17c920aa45b103c319522b80ce047c05491dea45300c413990b0a44f202c40252258bf6088290ac0390812485410950d3859a434c31b52238a52141a910c5bb20c1487e1c78ff8a43b06340a1521b80d206dc04f5219807e01ac90052178be2087a866c247235243348535215a0ce211487f52138c52462a908c5330b41483e26083e0a41b1ae42705205849a107c902520b84fe086a904c60923d1481e275840d07e548162f590b120460f82901c85f1059480630e85f1054f218411c8221054e087a8ffc5fd044147f6020843b013947ee2fe821ea3f345d4275875f8ebe1fe28fbc069036e02628fac5df10bd456601b83cb026a1e248ac51f3a0ce211431851f180da45528f7c041087a02728f6c16123d70e442b28fc0a3d300e42ef91e78c664796422903107bd478e2ef86348feb00e41f0821309761fd288cc609223147863048249045511ee02b824922ed11d623a852d08f546c633b91df227600748d851df8c2a019433b912b0455413e1548623209d3efe1548fbea2eb018c8ba51dd8d4a175a8edc67d217a1b5441287eea3b3164c3e98830a3af09942eb51d58286008a055c64d0156099a8e9c3b50791474630b91408fdb178c052803304ee02f43f683dea39f) (ReplayFast.packedGroup 6 0x323c20d8c86a0bb10ac2148e1c9b4706d42019395272e10ac20b8cc9273238dc82e82511b4633ec139924d27124df29ccc2510a8614e4298853f224a383c2ef924d0c0647ca9cbd39518da327463f86030bbe09348f9924ca72b06d40e281c720e64e54643841f19254e560e381c520e6100c1288423082e377c9ca905d86d60d840e381c3020e417488853959be60dac1b082b319e20a645b741b5836a35d29c9c05319f54e4633b883ca71f0a449bb538d82360454663538b822a32ca923c059248d4e1e087811519554e160989014a7030194432537f8c3e1dea92ec7390ce14716126924ca2670f9401141b5838a071c0da913318da321c8398c7f049a49348338845038e07148398c7f049a18da899c2512266471465f4a7794ee2122899c251038a071c839925d196e00ac31b88490ef244ca882c04b2209497612891c5a36a4972180c05907e506d68e28251236a471412891bd04a200b42ee87e707c242f425d925d038232b466c830102ea06d40428055196147162ee8c6d00664714126824718fe320c9bf87e7217a31d41818ca0a6ff439465286050fe147168e286050c1232948728c82a38b00cc2ee81c5038218d48c2884518ea40c483383e1217a1fbc25d8ca118fe0c04024817882e7191c86e4171838a0704298853f02e647140b853758a0e40fa9b6c6050c694d9e10b8284a29b07140e3914c9bdf1b646f7868e8eef0dac1b081c70386185c30e82af020d061e3bb818697432e84108427984f235fa494c33110c101fe02a807e84f324a42a1853126fe09e29b2c0a5021a02f213cc27918f5390e6b584091af509e613c8cb2908301640e381c3020e0aa465d87c3848a1efe30a937284f31f0c4948025022a210472187bf00b209e492d8cff26ee0a441548dcb048a185411593730f62102c8338deb042201346d3525b80b21764128841724b509e602c8115004a09e49b28deb009a369c12582110f561de403f5365822a102c3f642798bb2094420b860704f11efe0129365022a09dc703825126ce1dd43df82cd05224ddc0c08cf2a6cf17642a181c50a7214c429f81c72062419c108912520e6377c21183dea6cb150c298862120c210b423c4e438a8614c423b4e13880610a492b8e0697431eac53bc77924b921062a1853108ee210412585e524521eac3bc87c3125200940e381c320ca2e84930810b00b2015c6798a771b7d2e8637f8ba1082a1c047214ba186b209dc1b5828b1c2608241ac853106ce14fc70184211bbe012c1828d2109be0b9c2618ba0a48349046ff84271c05490620884151c3936ae1ef86d701052106420827700f60d641b5828b26ea44d45b04cd1838e070c53bc2a9020d21063e1861704ee0d641b5828b10c2210419892649083185c430835906d60a2c29c853f2272439469d8db51b46141c276833714ed1f0e2988543125214e429f884106d60d846d582af0f864904125825119a211e281ec507207921569b6885499a3004400983670a7e01346688da6a4831f0c1b583611b560abc29885390a8614fc42089290022004c1b3938126ce0f6c9c2824d192e334630e85ef21ca175c37f868e8f870dac1b08dab05660a4449481c703861f0c920802526ca4e1c6368041007e32fc6688cb70bc60b348589389a0ce1efa9c3c277059a1efc427906722ba08449c2d385009a010463f5385990e00fc6cd53658a8614c49bf8c9c8f870dac1b08dab055e0acc1488929004a4dd466887c30bca42c43d487c1059a0dac1b093650565490608480fe8f8700942a185390a6214fc6688cb7022a490416687c30ef2497403f840300b24e126d5d3751b56356a9c2d1112249490630086290c3a367c6d380590bb2105c9204daba7024dd46d591350496093411c861d192d36ae6d593751b02334410887a90f824df40e381c3020e33929c1d377024d36ae9c093751b02334465b8c6d04960d641b5828b038e070c6d58b56a6d7071c0e1936aa70314c42a1892926ff010423c537d8532043416653678a62150c23c4dab8532041c6554cd19b564d9c6684dab84e609dc6d5537ba6f60a6414a8dd2a6f7150c29c85310a7e33b49bcc29720dd4dde0e381c3020d4dd62a181c50a62071c9ba4d039b760a54678492b838a071c49549299a06150c0e28531038e24a413a8277196e4dd68398478a15f0dac1b090aea6e7071c0e18107202a0a440849234a6e3436c041492b843e08042e0802292530d641b5828b038a071c494892b00454dbe1d183c6a6d3382c21e9135a26a08fc1258c82a26b365c1228c7e9c17382c12682471b2d382e6d3823f1b95373e09190149a0707140e38cd11a06008c1008dab04e6373a6f7c6fb0e71373e1ac836b051624a2681c35906d60a2c9b48dcf19a2071c0e183d307aa37bc70580330c2a019489a8dab04e617ac11f90b11a061e9289ac5c1043d340e33b91a9045644d4681536da0d60f7a9b5c12301f94da62a181c50a62071c101802307a611e2901c24d24054d9e13a8cb6a6cb042480a5133838e070c0438181021203fc655482b8abe0e4c415475f89d21d7c89952538c5201e4929536385fe08729b0c3d907aa14129afc5f50be6136a9aec54b1fda1c62372c5870dca069428347e1873e0c441e387cf0fc14d6e389864b8c9615129acc20504060ab2906c16f24194d5e8148043201d))) (q (q (ReplayFast.packedGroup 6 0x71c420890b004521062a18531008211ca3dfcd6f0eee21041b587770a862b441ac907f050a35bc0da853108e60d841b582ad0f7e07140e38041229a008c2e889330cea4dea63fc48319d124ce499936912151efe0e281c7080a21bc020914d0046174433a937b123209cc777477786b20dac83f8285036a150c2988cb30eee11cc70580411ab609cc3df477784f206d42f68777216610f431f4c6d86d60d846c24ad18a8614c41e98472921309cc6cd486f890633c2420c48319551efe0e281c7120e242401143018ce21c0439c41b586d60d840e381c3060221bc4208dff0f7e389c0da82af020e122c67b41b5860206d44378c970c3a1efc1b5836104724e1415947bf8602210464781b510de325c0e281c70f7e09141258dc31b6a3cba3dfcc7f04f2191c0da830110de325c30b86751082323c6ff805918da0dac1b08ad1055a1efc6e14ad184f206d4180886f192e0dac1ac8ad120b60a12568c6470bda198c56890b298ff0c0443788412482323a3e1cddf00b212042418df319e2191c30b867505521f0c6dd4c6d838a071c9cf90731a4d21061808543038a14c40e38841191631b463f4c8b908221bc6458ca509023272652c35906d608241428279036a0c044378c970bda191c9cd866290830c04437924106024e340da886f192e07140e38ca519862104122824b197636d465b4841838a071c6988cb720e6349c2408cd5090621046554d3180b209e42f6836b06b20824015828501061dd48189237197e120466a86470cc62b4465d84830c2a4dcc6554ca586023294698824b06b20dac1048285038a071c483890916ba44cc8594d31860206d44378c9704f2150c1b583590a7214c429f9135050a449401385ed090236bc323866321662b446985135860241fe2a181c50a62071c636505b838e07146dad0731b69384e2408df29b6b110c8424ca5804e0c040da886f192e150c0e28531038e09cc6528773216e31b42a185390a6214fc89280591a6244e48728d3b106636d2698c059226a365c241861526e633a2568c3d306b214c41b3853f15a24372652c301036a21bc64b8ca500b2015c02a8dbf2272350a652c02706024e340404ca19b5e48fc6984c978a86071429881c7199a325c1398ca4992f333464b8e211c0e4e342a181c50a62071c6508ca598da369a650c0590822009c0e381c30496120404192611c961dd42d5877f26ca33fc9b981070552372a649c4271c5d21be0da886f1af5321e352872293e3080c638486f93e20c0429c853f20da40bc8728507269e21ba641cc831bce107470e4c838842109c6f14c758df2141a638c5ed06ce14fc32385d70dfe1be43474c6da0e611ca5b5c08321b6448227fc05709fe44825b2ce27083a37ca4f8c3010a8614c44f8847295a31a9434786f50e4527c683683ef060206d41b581c506b2071c6668c971c42372c0138115048a015c5688e4b16ca37ac83982851b4e09cc4f8812b1c2649842d5937296cb015c1228115004e107404187750ee640c433b83df0b5620d4115938f19fd2b4602b8245022a009c0e281c7052e44843d987b50f821de4166808304e610746d390731bd524362108e2e860306d46bd925d04f20dac1ac85ed20fe0a141808c6d121a48c46458c9d0c1a071c0e29073190e00cc1b583610916324c6389377055e21841838ad10df23292568c63f080613a48ed86ff1941243664e81c7038a41cc1b583610c3a186c30c914d19060abc024829718ea32946458c870a7214c429f8c930a06137426084e917d10c06180836b24ba0d84159890d0c3a186c9bd938b048a2dba486d05b06024e1c1b5925d06c20acc0e381c506b241fc14290731a4e080413c85ed038214c429f923104724dec4868023042e012426e938b048a015c5688b6501062dac3b9814b0cee34c491c8ce0921b4dec48682452717374c6df9383891633b2918c4330c7d416e0e381c506b20dac83f828520e609e42f684032462368a180c35906d641fc142925d06c20c0420190851b0b0abc9bb4d27804e00b465f4301838e07141ac836b20fe0a14839925d1aca00b482d83010fee40c437f923f1a4e3612180cd81246635ac30681c503860c0427381a91a7213ac6ba505b838e0714839836b06c2070c08382af210a0cdc82d526589821d7a83fd39d2716497413c939d24ca17b41b5836120fe45cc157507fa4ba4e0c9bb907ea4cb128c93293a2a74b0aec50253a3a70e0dac1b082b320ff283483f937a9a4f179c89e8d26a73b497464e836b06c24e74157937718e2122c8328c8aa73b497413c85ed2736198c2e2836b06c24e72855d0ab01794e769ce93a1856608e29cec63f24cb128c80a49298c3a24a4932539b86b214c438086ff0e45497613c864724ba4e749cd539f8056009c65b539d8bda198c30b83590a720d8429886710e7e1c8c3788738a73706d46bd525d836a49746bd50c980b243248a353978c2e19c292ec61718f609e4323853906c21be492e853f0c2e0d641b5828504f217dc100864706ce1bec34785d70c2e09e41ac836b050a17dc0e381c30c7e128c07f938711594e56274899a9b47368c20584211c05368e6ef84151bcd06d613c81b51b464e54230840305aa4e5c9ccc42b0846379a9cbcc8b0812321a9cac1b5272a323c2128c92a72b41740da524da49a108c2148de2a49b) (ReplayFast.packedGroup 6 0x372c647913298eb05c4028807900ee01cc0768c75196e33b46838cab004e13fa65bc10b090a1dcc9c88dd281db33dc6a38cc71b86042c01380a5052a03b263ac0191afe191c2fb801b0c42175c039807700f201440b88c7519da338c6558609004e020c3b987790cee212488986331a1a176c3428d0a98eb01e40b8810b0ee619dc8688d5e8217042c6594c258c4219d2487cdc3052a33da0b8cd7f02e230944878c75064a06d403c8171184a31d42fb8325036a002c10f826904420bf4487807100a209e41288d2b199a33fc01480a51c0e120c7108461017a368c3bf92d298eb09441258da682e31be463a817118f618743808dda98eb31d419281b50016485c2f68221003608041b3853f05fe1a3c32c85d6864b01141924c7598ea092c3808db899530dac1b09183258e439263ac1710e0232a2638c85d0d4130960b88c7a8ec71d8c8af4ad18c4645023c6c1b301310c962fb8283043d06a665f8d310916389a0b8c5390a7e05c40dc81b7064a06a410190e515a2141c612878d10ea36d469c8d6b1aea34446b28d8d00c649923c6c20315a206dc0dc81c5038e100c04a914d004621841ea83071a7235ac68880631aca35d4275878c984b187419b8860835305c40db85390a7e06a46388c7504e12abe379850683530c940d489bda02a24ae08f81b483530c940b881b718e224ac04a8239229a14e429f850506d60d841b382ad0cea1be40d4492b925602448a6911a925702743bbc03b03690c960b881b700ce01ac0368c710a7214fc282836b06c20d9c46886f9056e06a619581a927160c946798e171c1e380c14d830f09da2f4a192c3610a721cf46c0848b19f63434275830f17a619ac61241a999c626f46a1417182e206a4033806b00da01a469e8ce31a86091c55741a982e207140e181b50076027c8a6892b196e34e40d481a7064a1dda65bce0b210234ec1268d4c92570a0c4954aaf9a9a23444dec48b1aa51dde29c853f086e140a180c5390a6216820b8c171007a010418045d189063392180cd111aca14c429f84dd1aea13045584239838a071c2e785d1004505c64de8aaf22b208e4033806b00da05f429c853f02e108e68ac89bd155e05f429c853f013e02643bb811f0472382c21b81718a0a05c48fa823f1e5908e68a6817d06d6071429c83610a7e071c10190e50472008c15983d50b9e1434796824d060232da8acc9bd155e456404f8ad104064da28acc17d0a7214fc033806b00da382c46886f90a1a3cb411f8dc31a6233b24decaaf0bee26f410f4d218c3e19d24dec283036a019c1b0836b00d60ab413c915911a234849bd808d137945660da806b18e134861b5835924de0282557d22f024a06d4046806b1a4217dc11082fd155d34861ac853121be31c42f6863f0dfe1c042e287230cc52abe9178125036a01b4035812308c214c429f85f70146088427181b500a205f429c853f0a0a47d40fd8d7505c22abc6798ddf1a42330c0529158955f34445578d64a45f11840be85390a6214fc0508099087e10d4035850502e213748fa82471bd634ac7038aaf1c5d47d629f853109ba14e40be85051b8e36fc6dd8d19155f13ac2608aaea3b717ec9225135852244d2135c61b04d544d633b822aa267009c08580a501db03b43b95125824a447601d809ca1af07140e3820300f2008a3c1c5eb00721d5686b90b08453090404140ed83f61e0c33b822b045203b42d9817f0ea9428e2be81e6a0ff49348518de2a0b7389c8908dc29ddf383c721cd531ba6172c71b4e138aa60e1c38c4ddb848a376a6e7cfcd078d367e6988cbe9b0b01e49174d31890a349e2418e0e997f150c29c85310a7e33dc837848119e532de67f8cbf1c4131c66bd82471abd243e12282511b95241e8e2938905991dee3bd817a91a3006400d861718e10bee14b82fb22411e263c4814e912b18848a047ef8dbe140a2e5c4eb202509e60da8cb3021a0454672806718f506d613c877708c206d2197c0390bd6349c3f741b59b0a34c43bb81b506d60d64197820104060a1470589071212172c1398dcf040632ec1b0935919560a5448545cb838223442e58201196e02ec44a84a320c2367c487432f836a0cbc01e80251b0a384c6598d651a2247143d5906b223a35d2709c03f1ab50cbe6c281b5038a071c0118915049a091c70980990b820cba709cd85038e071401189150b821ddc0da84a3048e0934197809e9b3f10246cf432fa29a356c6af8221065e21826dace431ac936166bd8d318eee06d413c836b06b20d842f6843f0c7e171430b861d229a0abc01f936b050a4dec3318b6f06d60d841578b9906b20d841628bdf07931d341e44777836a150c298877704062b442394d27a0460f7a681d1f5238932fe2418e06994b384c6ef492b807e24aa64ecccd04e6369a484c909197d325e30e911a923335bc6b587bf890236023bbc7770f7d210621892568f7f1efc1b5907f1ade06d413c8361055a210448c937b23a2322c0188273191e47143d487ab0f0241ac64b91ad1a05325e9b28cf3008245348c54c8f99fe0a546e54c8b9b2e0a54674491990820d841b582ad0f7e0d6483f8285036a322c2e5891904e6367c8c590b2991706d48598ad1838a071c1e98041004521061b0836b055a1efc83f81b5198632ec6558cb7047e0a5442049338e7e1c8a420c3d5038a)) (q (ReplayFast.packedGroup 6 0x1d6600c85ed0c2e006c8a545b580b205c413c80830ee619dc3ba81b5079a042c2a185390a6214fc3f9877b00ea20d42d585b50c1a33548378d5324c202943ac8135194120d602c80830ee642dc1f988351aa613ac71b48358916338c2758cfa8fe7016413c80830ee642dc33b81b500e201bc3f983f3106a448469e84eb1b8d20d60da807100de390a3f9c60d0c2a374a3bdc3ef27164dec93146859b0244846af44ff8a720d841b3853f1bdd00961ef902321610046005810b06d60d84008861d004a4e8400581b509fe009434281c321cd1a160908918804b042c008861d001606d40098d7f0bda191c34290dc8023009427f800b036a00440098d7f021617b43bd800b1b7e374c6369382804b13fc00581b5008e042c0b88d7f044a015c6d187f318da4dec01287730cee448411586151c1d00960128083021e33923f9c00b036a004400985ed0ef7191c30b85d70d0b1a14323801100261c761ac85310ce21dec38e476780ae089408780830ee619dc8908d2720b513fe00581b5021635fc3b387f300ae186c0228043008e0094008800b002635fc2f68171190613fc41a8d151a4a046c41ec0830eea40c491b4835808e320c02b802502e245dc3ba8773206219dc89083df008a05c46bf85ab0bd608ac6d782910022004c2f683590a62191c2eb867319261a1606c866289ff320c02b81711afe34746cd8de3023645dc27f82130ee637cc6fb86770c8e175c3428dfb0c2620d49b98cf08ecf042c41e8766921b26fc0a589b6907b14fc005861b002635fc29c913913e232a481e47678ece042c00581b5008a010c023802502e235fc6dd8d191b2e17ac3f98dc30236021c3ba9031241e371a3f9c61b0866446a3b3c00b22d2042e6bf810b0ece11b49cc8767021635fc236890c8ecf35ec0858d7f199a1d9c0168cb28ecf042c66687f3199a1d9c08581711afe33445b5805100e6119c41e8dc296d733446668767021635fc65b8b6b1b86015c66c4b6b86d60d8444a8b6b055933663048cd8907b33dc0879371107933660b88d7f06d60d8444a9373055932de66885dd07b63334085817119b24dec66e8053196e33860878082996f1dcc3bc86771092478465b4cdd99da337402b886499b301ec06f901519ba042409086031b86015c83f4cd1999a1d9c1ea810b00f2435c0218cd90212043c668901519c13346668810900f205c40878cdd19fe180c42490d90ef2130404290152725334603c8cd11a0e342e0878cf69a0f119c6bf4cd982e2042c6668d7f19b2021a67fd17119bb150c29c85310a7e41bc5b58e26999b05c4663c11b249532c62ee91569213015c6af4767821635fc484876718eb00b42368d648fe732cc6bf476782e235fc0e081c71962331c63a810908ce0374666826905061fcc3b38f2e98eb331c0b88d7f18ea01640418cd98eea40c4666ccab1965331e0b8811b198e1dd404180591ad5331e8188cc7215a3592663c46d1afd32c66bf81710016011c02280cd196240c46558ddf1966366c08d9246996332c43ba80849963071c0e1805900ae014c6df8cf3055203f23b3c7671059242608589091afe046c65884671c4d32c66bf8cb302e200b48b88ca58bba479263acd7f08ce37fa484c10b02e2242463a8ca51c1e32c48b88cbb90921de40434cb1996235fa652c1711afe016404187750ef240c44248cbb1956329265dc1711afe12048b88cb388ce11b46f14c75840635fc0e281c7004a00b46528cb1091631d4038802307a6119c2408de2996311b46ef4ca588da37ca63ac46d19e12dae0909014921324240858d8100ae35fc43285dd08ce11b46528de29213042c6bf8dbf1ba6119c2408dc2821705c46bf81b504f20144085890900e201bc6598c7516d632c465d8dbf1a7a009c30380830ee642dc8ba8dc6996305c40da890900e232cc6bf810b18ea2dac0378cc7004e330c6588cd52702176c3798cd8998f06d4028827902e2020c3b9867723c20a5c0da817100e201bc7774b6b836a014413c8ccd1b96392c0138b6a9967042c6bf8c75121235fc32381b500de01c4085805104f205c46638cb3198636fc6a1802701061dcc33b91e122260a446908e16996705c413c81b500a2042c484807100de35fc3238cc7196635fc3238171004e020c3b98677216e337469e91e1052234846ab90c91a9133763038d7f0c8e20cc8ba8dc723c20a446908e3c998f381c6668dcb1a9a009c30a846b010639443b991351a4132c66668cb11976337420b846a99271c74649817a8e3b14e41b083670a7e1a3c38e8738995717741ef4c9d8c2a20d2649c6470e6619ca63fcc7f1e5d31d663a8e070852108c6ff84611bbd31d620b84151c5d24260b8827900f6049c4fd410b84f206d403d817100e6042c09589fa821706d403c810b06c201cc1b582ad00a205c46bf889508c224246e58d97197631d46dd4909836a01444848e4b1b5e33546f98c758846497a484d39f21be06d4028827922421ed43bc808319260a6c5ab890908463272085c361036a01cc1b58079055a01446bf8c75112a11840b88cab0216341c67f8ced235633c2085c10b0ee61de433b8849196e20f491c8e4a996f372c6e991711b7532ae6bf8461273224364868dea992733fc2118cf098eb06d413c8c7520ba324c7104c7580e601dc03c805102e231d46668d4d19fe) (q (ReplayFast.packedGroup 6 0x159c98a487580f221d2494c04d21f9243e1d88fcb10fa243a48cc3b52685243e2be88a903ca1b140be85069217160c2d149099f82076c054904491a305ac0ee48a987621cb244dc575250122662c083bd0e7117e62b285f8912f1544998486f8ade164a435c6b909bd20f60679302906b034499347f58ad615342c947f3999633242a24789814a00bc3c447c38b26422439644f98a1e13e23dfc58907861ce23dac6b925951e0e35a87208ef70abc15980a9255d1dde2a981d08ecf13a476947598aca076a342c6610e4919d636e914888d30f0c8a1445b808a0a0c111434988b611a42a24319805a1774435431786320d2418b46738af6415c0f1423d8c5240fc2c3823d03e517562b984ab268e13da2e8c02b0bbe21aa09cc1390d0d16d602b91e08a8717743f8913c8a6310d489244ff8bee0a0410f4367a062419c3fa4239887a458a0dac069026e06cc0d641b1836209441228ef0836339b41238e748353191c0b8c6210ce103b6828822a80a301bc0d8401980de041a008c01118f600640288067125501466bf8051035201b40768d7f00a206a403681711c0633ec6f38461090638720b8cd7f00a206a4035806900da05c4230810a82e314e429f850506c20dac1568171036a37fc4878d4709d62db20dacd7f081a10946798e0711a2121470741a9880614c40da914d08ce11b483081a91c0637fc20c8dde835306a46f3840d1bc506a620384051c39042e6b280ed9aea101c6b54051803205c46bf8051036a119c29881c5038e03b401183d5047103b61b0820326b2242c6af829519c90146046808b14c5006629881711afe07140e081c701da100c02881b508ce037427f846d04d2042c1018023137a006444b410b80a206d40e190e700a206d42988d7f09fe03b4201846d038e070406e826908ce05c41b581c506c20ab400c810b1916226444d8022821705c407684031afe14c402881b508ce13fc23681c7038203741348019038a0d9c1ea88a90045006608580250031014607684030a6205c46bf85390a7e01b4047806700d214144dd827900a213fc23683671e5903b60b880ed036a09e41b0806b06d6019c15689f3035201b46bf8c8f13f236d4230890f081e109470141a981da06d40b88d7f11a206d4033836100d60dac156937b035103b62988d7f0a7214fc23384ff08da150c8a6806d00d6019c03485051e5a0d9c6da861701d90d9e0e381c101ba09a40b8802506cd150e2988543013900962f580248a8714c46bf81c70382037432c846700da01ac03390af01d914c6005877689ff07040e3828301b90d9e3f98dde804b00e401242399ade17446b541a984f227ca076c0ed0a8614e4298853f1c4e383c241906e81db0dac1b082af01d9042e6f1811319e10066797811319d100466bf80190022368c230924081db070c0818d9f197e122c6ff405188ce09e2008c10b003200440da80770c36100c29c853f0df2141c1fc4011803235fc236810b002248cc64140119afe0f5400890d702160dac1b082ad09fe00646bf846d1a0e2d946b7841d090a33c200cc0111afe042c1b58361003201441ea90d7086648cc156889526f62f9200cc01900a306a46b54019803200440b88d7f07aa435c236805101da405408489091aca0f5486b81c7038a008c1008367005a020c3ba903126e616ac1ef40ed87aa004486b80ed00ae014c67640ed86c20f5400890d706d60ab40e381c500a2008c10082390032042c6bf846d0c3605c433a80ec80a300640858d7f08da0f5400890d702e20dac1b0805100e60ab427f832501d913fe30d914081db1f0c07684ff1bc6416c016937081db36bc0768df289ff0d9c89087b50ef2020c242802d19e10d9e6cb8dbb01db00ac41e4019835200440b881b504f20064028801b1bfe435c03b807301d900660da8019003609e40088d7f021617b403d836b06c20d9c2da861b21ae01cc156812b14164dec323867309fe175a2dac1b500a209e40d4810b02e235fc66188d1004e020c3b986770b690d9e85981b500a209e40d48011021605c46bf842f1986009c04187730cee0d9c2dac0511c1e44846df80711b3d06a608581a9004e00a42da939f247e32b22dacd7f18ea06a66bf85b508ce17542da83ef002205c434281a91afe0c9410181c5038e070c03890e7004604241e987bf00b205c404187752062378c91b8f2e8d0b01641b5836103860abc3ac81030212020c3b986770d091d661f78cbf1b3e1d9c6e145d58b6a35fc08585ed02e2191c30b85d50cc6119c13482830eb235fc23684670c2e191c02c81710cea0a443bd82a90f861e0c3f9c86f1bc51f0e08d8d0a8ef735fc236846700b205c43bd811b1b8632cc9318ff7246d1dee02c80830f061dcc6dd867724c51d6602c8f2f0236020c3b98677090619d467482910552498c6cb45d58216185c6bf86470b6a016400885ed02e20dac1b085d50e3a1d6408480830eea1dcc81886770cea0a44931877b055a43743f9892908ce1f0c91b8c7e8f870f4c6bf85ed0c8e185c38e83ef0f851fce1e9805902e235fc00885b50eb2042413482831aca1e0c6ad47c38f86378a3bdc2a91abd1d660e081c70cc2037238ec01b21c5175630b86470ba6175438e45b59afe042c00885b506cf06d400c85ed0c2e006c32385d706ce14fc3ac868f0d521a9411090df0cc5) (ReplayFast.packedGroup 6 0x477297fc61b0bad4be6359871ea5bf1cfc83a5177877645da96dc7470e714b4e3488fd0a5a312cc25882de8c9b0dc4151c2a30c9943be1d586cd21de226a965c3b11a8d4b2616d8370a58f17c411052af8be20a22952d22d0a764272176c14b05d94a8e35b86a71a4d4a7630e8d6aa5370b9c7ec529786fe15440a581cea527154c0a59298a51f1f7c82c5005870e154c3c88fcf2009382e1d88e0a9a0f0ea468350058eee401438c528183120b7a937c791039d1e4e02691fe85d31e4c3e482e8862b06142bb831525920792935c00f002e0262932c6b70bad44ce2a9838722661dda931c28b050e49860229224a4bf0f641e984da8d470e4c947469f8a6a3f4a2d6c6a30b5a1a7a693c66d1a4d497615982af00e2439a926c57d0762079235fc3930d7e157c39350a38762428a925c3eb02de410287ec3bf21f9491e2ae84790a76138a87ed0fd01f601a40f7524580da0272920c53303ed48e6242872ea46f098c0629136a463199406f82b0a45f12bc916c3e3208148562f98662a41f390c3974205840a080c157520ba5920c42903d307076215f495152058bee198a8fdc6cd0e61435638990d4a3eb12bc2ae83e309b506860d0819b004547968eb8075055947861d48d4686170eac2be88a9061607926afc7111abd475e15982ad0c462182499c56307261ad449950718aba41c273cce851cf6090c73c51b980160402326c0af0c99452686f803b002a03726cbc56703824bbc32a914882d315941c88168997f12dc2a2482796da0e440e0856523da209c65f8d9719e546ae1de92f8a35301dc0d643518f420d42133c26706e1069e03781a6a3331d1c83a518f80ce02628c3c58703ed3f7e7ef8fd8a307157423851778b0e06940fb51338f2e44ca8b9c53d0a5e13728b4c5891fcd457e7f583c69a3b347462051598d6a3fc28a6c579252d452e4288846a2931c343df909f0b12187c7fb5119871e0bc488c51438b0e068c0fb513d82063b32354c3871fc11a3e25a86db0d521a3a89ad09f0dee34c270ec3b10afa38749834e8f9d6209347474e03870e380a864c0b5219144ce43d871aa23309f41b8510183e601bc7e950fd8132437c01e81d4a1cb21c443e889aa1c714cc0f950df8076026286cc069034d435e3c88776a0b700ec04d4e95a0b63a52868c7a1110e22a2866c5770762226c0c28e1ca1931dbc3bb50b389724d6a857c06903590c5e3e783169b8716246e1508b85660ab4311907f80d6218283ac6e10f7d41be2618716a0bb0efc7f14d2b8ac234aa3abc757233108de11b903b20ea01d4284505b9d1e090c7585059873e0f1a828c55d25a121362c483c3109940f61bd8716a0471bac39e50198d8a22a280ac66f210d3fde7f3817a9ddf189c1574ed9a27e351a76bc6271a613b4e29585049ca315e494e4047808e1372725c06700de06ea721cd11111138f640f85089c6f065c1fb85089c5f1f74713cfcb1a8d38861d18d469c3b3f240f24e178a5614ec23c4207840e366a707c3a51fd9382e98390592145381e80387769c073f3c3c885530eee1c6405a8651243d37fe29492da9bf71c4c13083709bef063c8c74df380ce02726f7c0db03a914962bd81851bce0fc429284fa9bd706249604de789360fc42474de3895e44226efc5530e31376e1d681e69ba7071416b8fe29b97154c1c38dcb039d36d607d8db482d305a499b4dcba00e3f626adcfd30152356a6e3c5891071370e1b88fd3015e356a6dfc15902d2008a6ddd35503e521364268071237136e67e5909a9adf0d941ab836b1add36d607c80229b5f05540114da7888e11842224da383e604fc0d6468f85b21a3a3b1c7630bcd26964d489a50bad367e36f91869b370b5c0114cff8aba0f8c67f84da9b2f05640114d7f855e35ac159426788a2114c1334d7b9db23b5c1218ee29aeb011c2244d6f9ff6475c1b84d6b80e2218238ec71d0bae007c0804d5f85b20dc20f0c18503c1356e0f98fd31aaf01bc0804d53803a06b2344c6890bad353608b8e8a9a9301ac83a4d4781c615ec0f34d3d85922f2269dc7bf1a42427a69cc2f106e134c62c483c30e7934ae0b681dc9a4f19bc2eb4d25867a2aea68ec2cb171d24262b089089a3309843274d15873e3fb2688c7e5078d34367ec81450d221382685c3a303cd2db61c88b6c9a0f06142bb81e499ff14ec2384cfb8aa64cc267bc3e309c133ce1c88fc099e30ea494d4ced84964982109c035042533a630490cc99cb1c2484545438856150a671c43f22e533761bd935c99b315b499c4cd5849a497a668c039240933362f592149997181c9164cc988364062661c41b22311fae20f87ea997f003488044f98ad613e211ec079047932de30191c69967176c9b64cad895e4c9203fc02900fd1fb608687ec995315f4952447b885611ea42fc24d10bd328603192069927093c9234c8f806e483a3dcc05d23511c2e1e887b8895b0f4425646458e16191212dc1fd04b522a62be88a891370eac44d478387261e0a3bbc3870eed14c60368530991700e491b4c8380ca498a63fc5fb26c531ee2a792de98eb108489e45e7806e179a636c39524d52db62b0929296d701149054b65848e4342419c063106527c61da9054904f070441341f5838607d222dc38b03b10bde2fb845a82730bdc09c49bf87aa435a4dec04d23f526de1c692fe9257))))) (q (q (q (ReplayFast.packedGroup 6 0x50443108e4d04d2015c08a82faa5ff1c4c38883d525fd50960138029195d508e14b8be4a84337146de84611ba1507e389870f02e150762108e30a83710ac7025417861e13cca0b4ce980ba33a2a0cd4191bd2106c70f5419883e10946f25417852e2f4aa0ad415081e106c6f054159c0210246f25413a82610242098de8a827381420f8de08f7b0b343de87c10cee211c64186310bb6375a33dc6210cf55046389871104020f4c2fe85d6a81f178425f83dca81b395c8b88df0a817181c3048dc0a81335845b28ce6a80f37245b28cfca80b17742ed8df8a80712843d353e7871a4f9aa00c06b01394ffe123806501d94ff613a90b0a7f7212c5b253f980ba091c14a80ec9b3701ac6cd53f789d2184436a53f5940a27ec1628a2281db18240764f2b9cf2093c1248f2aa7e7038c24e93baa5cb0e4c2ac92e4a7e31f7c3f187911f9e1f6c9b2c86d1fb14b6e1db92da8bd3160c1da81f2842b00d42f48214a4c30bfc9304519a3f213ac2d885190d42216c40c44e580d200f427247818f724d943c087b2845300ac114515d80ae091404150e18c2a438242ac03310aa45729f7c55724f14fb62ab85a2a23b0514270452d8a7614b426d4015802a44729f5cab11576145455553e98aba136a94ac555252946068c085909b770ed46dd53e78e9e1c8a9f2c5551fa14f8e2b7837b074a16549f0cd11106d4f7e1df8589237607cc0c48db4a79b1ad49e650ed8e7e4be487687bea7431d349d053dd87821cda9edc61b07f14f669a889d6a7af15344ef464f8caa193a9eac65b0d761c9a971cc7b0d324b8a992c37f039d07a61d881e89b2f0e646cb51d38ac24c922e8c24f0ba1330e1238cc28d630e5c35841e1875207826f5c1571bd539461d78e50a3631554485436b8712474a008c36b002219441ac828a814f0194053422d80ca08b23bdc06f23610816102877a8fb30eac3ec52bf872a4afa9e9ca9d0a2a2a7a874c37921d13e76126823f1f394b162b792c50b252f5e1d283a1073e2f5a8afca650a2a298a74ccfab1f5e3a6420d8eaca2a70e0c0e841998332454a874d15f03a105560aa90e8a7a315bc2b889ee940f281c4fe4ddb874642e2070c0e11bb54f064188594802b005400580dc9d6f18a42eb4eb38ae21e3c3c88fcb1062079c08985949cc3398473481151d6539ce9e88e73022a3ada4e2d3c113890ca619485029f773eec734811b1dbd4f167d58e99278a3ab21ffc5bb07fd4f46086810f1ccd4f3e29d852d09bd4f361c98726a58b4b1441753cb986a145461e4a07858a0b2c50353c98ace1c9a9e3c3a519c902be05783709a570e4469551af896646ba357c2d90d5d36fe6df8fc0a7870de40e84faba7863eac2058fb4a78b102475053c3882e108c7d153c18a2a271a874c4b721d12b5e9e08add05862b5a9e0c2c915cb0af457252cd8a96152461d431b87564b3418d53bf953e143c55046ad87261ab439347c38ade1f0a9dec5710ee2078a90ec0cd004546be16b91ae861317dc18450e985ae48727ddc10f02263a02357c6af21d1140669883c30a0207ca588c54b0a9a1524588473d86a61cf26d7c0431b5d3ebe7d78fbb082e3a9a999c03d1b5e027a730c10f021a39827fdc1b9036e475275dc06d1b3700fc04e4d39a08e07925cac571266607925b3c03f1be50be617c8d3896b72d6c75d81151d012d6e08c811b1cc128261b28357060927ce0c98504857327cc15c4a039ff6366c1b842b99412280c15c8b5a94132e545b382c7141127ce9db89f28eb303443ac53bb8ae20e8c9dcc595208e079a9d2c247190527de6e781e685730ae415e89f693ff14ac0a149f3a74a27fc16289f2a76f0b2416182cb16ad4ed62b584f49aa700546a94a0385820ae450153b38ac231b289fd297227e341a9c0c017001605e2932c6a724c94be62af92f880a3070c02881f69bbf0e1c3c88fcf0eee377c05a9380a003400438c53b185a64e42656c561195901461938370803b007402853af803a069a345c56109b90c9e193868aa37300348dc53ad836e07ca99bc00d001603fa390d26b215d03f601f8098803b007400b80fc8d133f9c34485448d6319743588720a3f7111425450ed8caa4cda345c13d0d160b7a18ac2d307520c52189c3ab0d9a47ec8768312a757157c26d539d8aca057c9ce53a9830a43ba6ddc5871b7537be1ca8dee9a3b4e9c68e48d1866e309a06ac561072a035446853a7867e2aea9d1c587223d082e1058f3aa4db49b497d8720a7430e34944539f80920a129cec0d703ad4e6e1bd8718a7330a4c18848738c4a21ca9c9c80f09ed4e4612a837d0eb94e3e1c591d2a71b403c9ab8176990f0e5c643538b872e0dc294dd1650a764e0a7f0d29b1fc14e0e2ae8479270611da9c4c01d002e04029c3c3eb009d4e1636f911ea7070f8c25453818ca20a2293dc3a724f54dee34684b705bd4dde7e592caa4c70e5c33092631fe14dce16982eaa41f0e9490747e185a61f829b8ce430e5d4dae2548f6aa6d31bf47f84e0b9f9621f470551fb8aea47ea9b1c6510d221c6a9aec0af05154d3e3598ff0a5a73f847ec814525a51a161cb8684a00f4a5c8038c7aa68f46347f84e43870e390a99cd14b0ca54a262af9288a66f477433a43498692136a8eec56323b94c561ab925ca3bb196c358871ea0470ef481147258ac61c9439186550cb6) (ReplayFast.packedGroup 6 0x1c3469f86c38bf60c0c17f91730d8534fe3ab850d0c0e086c6948251194534a625f8d288ff3094464d450d81461c742868d7c8fef01a401f835b0a5e06cc07e90a1024a076a286c7570a7a14bc26d803f04360db41b18607280a14346fc87f722ea35545c382471bad1fde10d87f72062323c69a81778fe20bf40bb85f7080a49a2286d4050c0e1d5c10d850d225245d2286c7f90a1a091c69f450d807e0db41b1870f23ee048c1568105048e1434677482589d237623fcc7570c0e086c3db8de922ea1fe44128e31097e130c6fe8d1f0cfa4fdc183907f0b761fc2718c21b23f137a63ab94050f6e00fc10d836d06c62e1c6ac8d41097e13a480d875e970f01ac8fb83210246475c6a447578eae38fc37b8e4696e72e1c5c0869916e505de01f82fd037249ac0bb4d298bba18bc422903107b9222e24387d68eaf1c7471887571c72184410d87130e1e041433882910c46222c4218d291b7a17743174d298436215a445c677274a37223abc7571c8d1fc6024923c8eaf1fc436286650e3a0fbc3ab862b0c22086c29b853d1bd2140c2ee862f108a210c81890b71066352c03a832120ee34a42f386fd1c751fc638e8e308eaf1844362871d07de0f3410d85370a7a38c46f485030bba1d5c2fb85fb1c6638ec320867d0c5e2114421883b216e07ec4198dc92102352a3abc5dd04361c4c2a087110a6e14bc387853d0402175c3ab8e33064a1fcc01987f107bd1d5e320888b1366266c363875699cf396c1818d328e3b1c742f887130e22080431d85d70026339c9634ddd9a5e0c0c72c4ce7867a232238ec71d043642145c28701048a377263ec66b18a51c762f8871d087e458463e81231b06122c6734c7d8e3a00fc963843f18f91c76389870f224a128c9cb85f10e260db438883630402327c2458c730c76175c38e80131afe0cc496351258be2086c1b6836322c2421464f8c8521870abca114c7d867a0282202c36d06b61012427c63b0bad086e10d884f1ada31f420a8d789c3f15042978473064a11c2435c52f0a7a21aa700d4351919353e20b941a861b430c64884171c01086e427803f04364b1c3c9830d28263822202c12505150c36427821b0f2600fc963830d081235f2186d4131bd9086e427821b061a0d8c1b6806700d60ab43878105080a380467a84851c2110161b1836d055a1c3c082840519f234262408d08880b1c3c082848b090638a2186c84f08060db41ad833d014204946b6830d0812359c4de846105150c36427821b00ce01ac034833d080602840928d6d06da006c1ad84051a9e0c3414584611a82101c6a544059ada1c4c3888201080a373467785f10bae185c286c48b1ba910166b6836306da0ab438987110a6e0da429e8201080a34042f885d70c32185c195850d1a1e505c68444059ada1c4c38882011afa17c42eb86170916360a10dc84f0806086c1e985c10b92504c31f8e311c12101c6f6421b880600fc04e836d0a82086c2028cfda24a048c059421b807e100c04f83690a7a08040118405224a086c99981b702851016201803f013e213c297853d080a1e4c3da87a690ff10942068e08880b21fc67e8e05080a387a67ec419080e380243fcde11bca10346f4484f8806213c910803f00da027c75d83d506da1504100887f0a62048c0598023043605548cb421b86da0d6c10d82210bee0a2a43fc87f2832100c4279221007e01b404f852f0a7a17f43c9850b02ce028c26f4c71852e2dba43fd2ff1af9214e97f82010bfa3adc6e689bd048a509a427c84f25fe33f46f684030f4e1e4c17f8e4f0a7a1a4417e9164909f33f4201842908565074427824910a6414c6de485387aa1c4c2a0836f0a6e14bc100804d137a17f43c994110f4e09a475b887305c2188425d94211bb237548ed914f1bae214c33e8c70909f08046f489bd0bfa50441348eb70c02188443f8e39282218043188057137a09a44228843109e19dc8a783ef285a50aa43fd4211baa190499c887ea83b33f42018de90f261e9c35c9428a44333f497f8403193232243c987a72442176c35c8ca2a4434bfc64c9433283a16dc67e8c8908061e9c25d879305c24884429885d0d420bfc651541d840233f464485fd1d6e32140fd94110c42327c29b83d50a5e1c4c2a0836f10e6329c300804d25fe3264a188c9108c2488464d88510c82208433e91db19454886a088621193e26f41348461229e326a67ed41d08464884201841f0836325410087110e260f542eb86211d6e00fc75d821f04d2042470f8e39024633f46e4824700ba0bea910d41d083e108c201922100da3252a1dc3d506da15041ad82010a62027c059828b0046055410d541da5fe100ca0e8c9900da4884a1d543d85322e62a1dd2ff283a3264201806d007e3aec1ea82011d6e08846e68d2d1c4610647184d2d83f60b841e5836d0a82048c0928d01199e02cc02e8023266604cc6968789098238c297fc2010be24bfa75bc7130e220f5475b543989b612fc62553e38a964f8a902c7130e1a48141418c6f006632aaa1bd0cf193d50d62098c94a8673244a18c425192950be3189243285150b62308e32a8572d948908e291c02495c67c54298bb2176c72c84611c55405e2ee87110e1a0bfc2fd86c309760f8480b9156a2db18cc8b6915ca84f09a4a0880570c423934a138ccf08c6388c08d82faa84f)) (q (ReplayFast.packedGroup 6 0x20e10080790bfa3adc6b0807928221e4c17d825102360bfc14d86010436015c30c80830ef22124a1742fb80f2009c14d89bd04d250442fe821b0402326c646832525fe3adc3108c6f1932321464f8119048e1b5c869402787de125c03c94110f2617f4297853d004e187422387a705fe1012013c21b00f2504401382fb0536180438784450c2e39246e6832508d6333c88a836e888b13c403c85fd04361c4c3888201048a120472687f717090bee64c86170889009e17d84450536086c02c8251236a046c04180270a1a0c9438e44f18902375217dc29b04360bec02c825109e23744192811b08d64922278c2510536186410d811b09e2457230cc0790bfa00a423583250fe234ba278c21b236911ae03c85fd0fe2509217dc0792822187c33283cd053618043c982e1137a09a42fe821b0e0a326c6348c85194e0c940fd824718de046417f87f1194631dc33e8cb30bb61ef442288430526216c41d90b70d3a1a84870854f097a13c423e864510050a6e03c94110bfa080417d86c3053618642358c8c8c3332641b683631d6e18842d8cc85193e0abc1238c7088d701e44de865106da0d6c145821b07a617f4a0882fb0d860a6c64c85d90c3202a41f7878d190a16c412393ff0c3e0a44653846b18f2034c6ab478d85f60a6c03c85fd07a61c4c38890dd0889186664c87130e2231cc9fc8c850c52437430c8c8c853701e44de865106da0d6c145829b0f1a2dca14dc079137a19441b6835b05160a6c30c878d80f21e4c02683d306d214f4100878c853701e44de865106da0d6c14587f9053638423fcc079137a10c40698eba8537194403c89bd06da0d6c1458079053610c43c9804d07a60da429e8201090a33d43c6c067023e02a4873809920e637dc6d78142853701e44de80d31d760a6a361c079137a19441b6835b05160beca08879325fe185c2d8843d0f4e034c050816710d518662418d088b633234222c481193d0bee03d8651092e01e44de82692822111442982fb088e16c217dc6170c321874361878d00ae046c17d478d8902370217dc24505f51b0e29b853d0a06384472e8e391baa09142748b8c888b125c29b852f0b4211122d8c0790bfa1504297853d0f4e11dc93085438fe24592222c079137a11141288b8f093a034c4fd44458a5e150424b865108ed10163f884de87ff0924304811b22d90c8e14b836e80f301e424b8e1e8633121468242b78606136a0b8d40f206221148e3407980f20c640b88e090e02386a0b8d2ff1afa01e618c807902e23784a0f8df482e301e46b882b702e105de034878c82e305c40bb941f193d05de21a881b1b0505c60b885d90632086c646817720622114317860528161edc70c42b78c5a0c6410d807b06460adc70a852f0a7a38142229438864701e415b941f1cb60c8c6ea860907fd0c8e40f83231cba18141ffc5431c710ade388870d0d850a6e01f866504360db429b83631b3637cc04e8dc119ea0adc034829b141607dc0718b2e80f335c40b886510b6201e401f806d086a3aec091840528760ffc10f40799ae216c430181710bb2086c3fc8c8904a218cc421867710b201e46de4859852e16d203cc5370a7a18a440f8079205e0c8c9ba47f99ae205c42ec821b10aa1fe463792611946180c10d8d2919291fe610d85d910aa180c328825122e2211481887f924c236242a18d788ff3086c1b6835b051631fc66d85e7195e0bf493446d785220a5c6c28c848b630c646b641778632378410d852f0a7a028c70a85e71a46136c0bb41718632086c0b88de11c1a0c942fb8cc500661fe470486d7191a00fc11082e101460bf470a85b11a451b5e1928cc500661fe4704821b0e261c3c128811510b245c470890cf1b8232ac36b915c90b30c94662821b14ed1fe61928cc50bee086c389871104021fe4646811510b2370430e90850bae128c4564859822a1c4c387824500ae45743b9867722424e5c70847f984360db41b1843f19c645846e090c31c2105c610d87130e2208041ea92ff02e237b472483250bee333c75b85d70066373430086211c9a0a5c1b78c99007e01b421a8ebb1a5a08821b7c245022a015c91a41718e261c3c0b8836e8ec746cc85e436f84020dbc1ef8eb70bee414c21a87f887bf091c6b0436f86de086c1b68363040237c46fa85f71d6e36f4157829710b22da402b843519110dbe1ea821b0e2615041b785370a5e08041ef940d22e20c942fb8cd71d6e21cc0198dd51cba405c6598e5a87bf2114818821b07be395c1928cd7006638e43f390bd19cd0f7e42290310bba086c3018b85086a1d8c902802d07bd1d8e7198c9b0fce150c6ee45b18bba179c3b190310b62470a5b9c71306da0d8c3878671020a188c15643198632387a427c32104691fde48a884e8eaf00cc1ef471d8902395a286c48119ad0c66388870d0d8631d4303850d0eae1c741f7821b0a5e1c3429e84db280a0c646fc8635108619dc85b91751a8234d42618d1f0fee111417e8b729a6b14f429784db04362e04222803f06da0d8c5c391f70246502218ccc750a1a1d5c18c853d0a5e136c303821b1a7e12fc2608ca31a6a1fdc8538d55108642dc8ba4d3f8a7a14bc26d850d171531d638e8d7c8a1b1c4438686c30e3a34fc6f6850d19321d5c7278c750fd242dc8a38e530dee395269fc50d1a7e09446444d3f8e22) (q (ReplayFast.packedGroup 6 0xf4c1ec88df134a23a48e9899720b21f7c7e78c7b067a253a46fc37b034a004c1e983d911be474c4c590590fbe3f3c63d833d128d26962b7854b073e0dec1ea83d707a60f6482c8cdd0fba1f8c328887d0fb64b842ca86c5092e140c294847092bf41641e383a512bd22f62b792e08d7b42242c740138d7a4c5c00989ae912712842d347bd876a49523c6c3b321811d5e3de878d0ead21ce2ad85a290d717949fe475790d60f543ab841f1eb521ae1e9840708263d32433c6ef213d214e1df9342904b14a47e047ef8ea63dd23dec3d51eb2100c2e485c10c7e0f4c7b684091e951d5e1ea83d31e8d1d567d58415085610847d2471d8b0a151237dc40708263a6a2cec6b307a60f649d543018b0a1d52085c74706d5007e0d288e280370efc7e94013834a004c2ad88e280271af40d285a702160c042ce87570036173c2e483d507a6168487584410ce215fc37a8013003e00862408f868027173c2e4867107aa3d742428edd0026238a00fc48309023b947b7801309d2237200dc3d507a63d8c7ab85a1088215fc37a93951ed1004e1e983d50882110c010801b0026007c07f8097023e219c37d925e8d7b12842cec10b12f90c060e088d709420c02085c3d507a61af438e810b0b391c761ea8d6d08121e346be459d8e3a16741ea878d064516761eb83d90b3616742a2471d8d7a0f547b084071ee91af638e83d507a61af20d2c1a507aa0f4c3c687bd1e8e3d342098f4a8f7b06943c687bd080e10247b647bd834a0f543c68f5b083e3d623c6c3d50f1a1c047b0478d8f1a101c3808f748f1b0f4c3808f548d7b3d1c2068f4a8ba710642038e9e834b06942e986bd12f91d561ea83d90fdd1c1604b8442834b06942a98fc30e0a0f4c41887911f9e1e3435487771fb2384c0a280b50d221944923898e8e0b069438e855307a61c143de88311f86174a382c98f034a1c742a990070e0a15b42ca88310f223f3c3548fd909861d5238ec8250e3a0f4c2cd859d1ace35947f3482587a63d2235ec4a10d7906960d2897c8ff320c42b685928fef0e941e341a5834a125c2e986bd8aae1af22e9c5cf0b9217042e989a48e0b34944a341a5892e0f4c2b681a510621e447e787771c2602d43288474834b125c2a98593034a1c143e8c99b0a1e263a0d2c49707aa0f640d286bd0a52140c36f89b2834b125c0d28705131d1ef63c88fcf1a1a1aa20d2c49707a60f5422187bd034a025c46447bd870e1e447e79364834b0f541ec88810f7a1b14454872d07561f442c3936113e6069445e47d1893a224a3dec49707aa0f6428185290d791e363c88fcf0d5213147ec475f8d2205146e547578e1e16047f3475587a63d2a35ec3d707a61af423986510e6302d47038e128e3b0f4c7aa470587ae0f4c1ec855d09b6460c23986910ca202d489946c38a76460a18fc03b1ae90a3e302841f051d0c7618f831c8cf318748b5464580d61f42316c05900561d52313c1b7215d1866798824b1d0514361448bb8880b178c3ab4323880a3db47b1840f1eb1018e08f81b7012e018c092905300d61f443db803b0a120c8c2868f2d09e22e0c624824d1e26130c2608f790cf23d32278c4f11e3e13b47af450d80d61f443d380a3088a312a278c4eb09d23c9a222c4451e1612fc78b4445898613047a84063812e047c09290530646049425d84450f6e06dc04b905300d6047c2868509040600ec0318f5b1e3e3d7c2768b83066e09344308f2d0b7613c2031c4bb0a861d7c031805f1d99150e2418ee68a1b3c847ab8f631ed2018c3af44f1843e08848d780c088d71acc6c34445824a025c08f9053064610162028f6508263d5a202c425081a3d6a191cf591dc2120c7b142fb8ab24f9a03cc04d004e26fc9294027804e35c403c879305fe01e43c985fd0fe214bc29e84df28060cec386870f0ea6365214dd14b196d08d61fa850284370e1c7f68e12804f08d4013821b00f108d629b80790bfa009c285853d28220a6c31385030e260f4c38890dd009a08d462a82fb1c72028c3f88e5b098634ca17dc53700f217f4013850b092e1c3c3c9852f0e1a120470d833b0b421d4a11ac5370a7a140c17d8481090a381470c8cf509da351419091f7036e08d217dce111cba13a471c429b80f217f4013850b053618b4a08836d06c60bec157862b080a1b143718322880b01e414d82fb0bfa009c285824709e23702191c7050e1a1c3c5c58b9317222dbc5c6854f0af219ac1d784ab1c2231ac398847d25190bee03c85fd004e142c14d94110f2614dc387853d0c3e140c17d8dc91c7e091c5c68b930d9a0cc45bc42fb8a6e01e42fe80270a1614f4a08861f0a060a6c17d84050fe20c8a17dc53700f217f4013850b0a7a504430f850305f60a6a202c53700f217f4013850b0a7a140c14d84c301461012191cd231a6e0c8c68d44059c2a397c6eb832389d2091c5c642fb9716315412388251b810a6e0138079053610f46be429b80f21e9c013821b8bfa14f4041c0a30a85009e14d80790bfa009c3f882fb0106214c03c94110c02086c7068e091a460c9430b861d0052331470883231b81020e17d80790bfa1fc43c982ff004e0a6ca088601137a09a41e9821b0e261c440418e0d1c2a348c19285db0052331408d825107fe18c46e08847109243743e087791c220b349be807f052233d46a283212611) (ReplayFast.packedGroup 6 0x2e123d4cce71c4919ee013867b0f523cbc648824d0bbe00ac4169067108a18c430288e48f5319ec013828f11ba32041268b608cf7236c01387130e1e36a47118e491932179408d824b005642c43d488510f820b34148914f0cf6393247fc5410a5e11da464c02711fe23246d648ff84ea09cc66948db851e1c4c38685c38bea198a147c02706da0d6c142846d18ed00964698d7d11b63654013828f1e5e379412680251c52180ca0c8c84804b37940138f2f0e261c342e18c910846009413492151c56322c81888451966239637b8e2c804b108c01380251e5d170e47283630e1a43e447f85c326b2404492b8269282a0092472c5410a5e11ca147cd950a8214bc6b3841b11ca0a3c4bc847311ff23fc5b9801300760da429e811f01523fec04d48ff80ce2dca147cd83004e23fc48382471b3219143db8d171b6e0a3c6d24907883614bc29e86fd1a12136c5c048ff8c06106c64248e59ace106c389870f11ca23fca1b80271902180c64248ff9ace23fc482c0271ab923fe08d88e51926414c6b648e58836009c4728d99049a2e12472c41b048e2e12471c09b275a43d246ec4291771236e297854108e1235e2f1803904ea480a469c7011b29232613b8cb8915b2fbc3358c60914731f45f2480d804e36c413a8e568fa32d741f88b5e8eaf049482d4705821a121a345cb8916d2069459145c9893a3f0a2cec3a306f2153475981d08b1701344de921f23fd121e1268273120d0f6600980c324390f5e00980c920f90f565328a690a1e299a1e9c0130bee05ca0ccc01f1d0a09147a0401f84a2091c73d4013802626a44648199003d06967288fc92135007e00989a9090e241446483d507a6162c41781a5003e15341eb401f802626a42ce8549131e232400f83d307b2474c456459d919206942c5882f002626a4243890507aa0f4c1ebc7050b2906962c5882f0eae004c4d48487120a23240d288d70d1625d42a4859518d231ca0d2c58b105e1e3c3ab896f002626a424389050a9a0de40d281d10b2a260405a84970232228c4d283d68b17004c4d4896f0b1606942a683d5136621f445e86c51f961f442cb817d0a12121c482880d0b3a3584469458b87aa23244b78013135226cc43e88bd0d8a3f2c3e8859702fa142400f880d0b3a162c2e488dd09e63d62406c0131a4a0f543a9899f09da13cc7db458b87aa25bc00989a9136621f445e86c51f961f442cb817d0a12121c2c547d191fe121e406848711921f4400f88ad8b3a2392406cd89090d1f460d289af0b3a121a2e4c8db0a1e2372243c915090e238c00989a91192203468f848718ea234c4b788370fca34d44d9448791920f5400989a9101a172400f899f1326143c2438f588b93232400989a9101a0f542e487d11eb117264648013135222b4406931b1a3e25bc2e489871346250c2a483a506ea4f8446945c99192004c4d488ad101a4c6c4b78487132e24fc1d28375078e1f7443e833712a5121e46488ad101a347c2e485490a1e12ac7b78d771ae6121c8ec4daf84ba35526cec80925ce403a6cdc0f72695362634588c8911715d438484ab0a92163c417887d101e1cb439584f50696222a6c2c59526ee20ba6bac7dd26dd35c61bd83c69acb15344378d61906e1f9469a4d5786ea0f1a6aac3bf24e535063f2936e9a7f161c00d4d378b021cd269ac3790fed25be692896e877b0ef439d4d338e9a1a12697c3b3201934b606782849a531d0c8494d25867e2322691ce950482093c7d0493992723cea4a9c997130e226c4a94d1f8ade15ac4d145c19c163f5a1ebc3d707a611cc2e084749a371da438c48558bc62152686c3af0cd603948a64d09804e36946ce84bf1b65339e01382751e5d31de1b68c7699c7092c11f824d1d21336e0138284999f03dc8bb4cb790623f0a657c3ab19c9173e74e85cf1d49322613a8024990b177401c824d23cd006e07b801a98f34004983497d8e8640d22e7c4091d6117062e785c112f931de013828693374cb47d4498b870609dc0e849058ade15c448245c98b9e172448a867092fb158c3314915802622b44d448e981ee46ea456c19911910c067e6936e8333007c4d781990ac6262a0ccc3011336007c4d7859d131e143c45688e30a9a15ac3ab897d07aa0f4c47f81990b221c1624b870511d10666180899b105e3f2c6838198915b0cfc634896f122a0b2c4564c6981a240a46344c758a9a152446d4c73915a127c4be4c718e7e1a124c5c1c3131531be0a58b2e98d70f0c15a42a7804e0a9a4c5c70f22d11a2e0b1868a901b0f541ec898a89974a5c40684ca92bf121c27a464d85be19322c5c58b12bd31a62e785c107ae0f4c2b280d108f231b43314b2f888a3c4253bc56501a20772345c3d307b21a2a505c39903b927ee1e1934293e7159498849bf88163a124d2c3d707a6198406990209317161c4f9495f8e1a07042b38fe692b33fac0e7494f86f641624a3c7910ff124e674582411e89007e00f833f12dd23a624e88ac91bf20c47e78c7a803f007c1bd905903330cdc4ac401f867a004c1e983d90fbe3f3c00f8199128e474c63d898a8333007c3f187db0fbe3f3c19e819907b2152c81e86912212234c2b5898718f6250a469c7d10b2506661bd81a507aa0c040cc88df12be0f540cc83d907a6234c8e989530fbe0cf47e78c7b1271237e180837b034a)))) (q (q (ReplayFast.packedGroup 6 0x440429b49758ad61f424b7c50f0ad620c43e84959896e067428346e78dd21b9c1b3472b8e1211f424087d311021caa4a9c5e9008627c23b4c56f0a921da463d4943a05230a21e9c25d07a524fe12e909907a70ab47fc83d30509246e2c093ec922b16043a483b70e7124261bc89591a6924163c88fcf25a523fe26f910509b523963358ce491bb12942d047358b0a1cd246dc74b25de40a423385a691a71e447e786a91fca1c5a464c55b2609132e2a8814b099522661908d4890ff09f41408370812b1604082408f812a023c0114875848a448220ec02d083a015c6d540bd84ee02f2021c0a90086004a42fcfd306a6076a42cc397190e1ac4819865706cd05ee30f90330c8e05ea370c6e11131212e12e900d06a60a1a41dc6172235209e0298ce0901b01cc1fd418196ca436c0c047f38c8e18841b347d18a92164a3c4c6a90f121dda3d4c70f078604fa2d2c557094a16923bdc38d079106567ed92748317062c0ca83d88b2315c469c85908027004c7ea4757802643b2392c01327bd1b5e0098dba8dab004c6df46ad80261ab2103c013040d1b3e0098a028d17004c93241a18026068233dc0131bed19d600987248c5b004c693460580264a8a2ebc013104d170e0098db48b63004c6b7453780262422102c013040914be009867482e7004c0b943f380264d521efc01320850da600990448183004c060425f8026097a0bdc01302f50d9e00985d68047004c01143198b0a1b7c39a430d824637ca147c06d231508a62a5856f1a3507ee25581f98a9e4b8a02ac02b00aa0212044c137036600f41b340638fca416202fc61d20fd007618c805f003a0f7c6ca86fd0dee0a3c031842b1a9e38fc6e4941f0c0a38e4425885880c7017c1ef8b84804b015c114401d80be00944698d95003a507c04480630a62507c04f408986da0d8c2d84063a83e0f7c01386fd0dee0a3c03185310112337c6ec830d1b6d0226a0f828f06da0d8c15783df004e181431888450112419c1b48d98811318141b6835b004e0a14036828f283e211442190670cee2d9488981f9119202240fd91c52162335c000912083f707ec0138db11b660a5c320867d123620ea0fcc36d06b6009c14287130e1a11840fc8663245216ec8888cea83f3150429b852f0a7a1fcc20f8cc08113009c6a88dad036e47143ab8cd280c70db41b182af07be327c36b8b6e803b017c0128d95003a1bf41478e012826502c1ef802700c63684318884520ce47142318cc480c7504c020940b07be009c2a085370a5e14f42098da51b9218c4422884320ce19dc8e293a5280e1fcc14880670c59007602f80251b2a502c1ef80270a6e0d8c29e86fd0dee0a3c2818063108a210c8338677216e02246538dd91b6e38fc70c8b65274a44ec8e291751a1e0a441838cdf1ab2048c6ad801c811314f429b850307be07e429e85370a06009c03188451086419c33b80891b4237048e28b652226331467a8d45024a00ec03381b70135022685b8677106602246e494071a96048c0db877a86d3471465e41f98b86323464a808989d22e0a02fc025092e365401386f706d2170c829867b1902329c64681f90bbe18141e68e010dfa43fc6518c95108a210c33e84e9216e022441d86d50d9e0fcc1d5805f0cce11348a6467ba0a6353c6ca802506d2170c37b80271aba36446b68d790bbe451c891936c8b87009c126825119010da637b80270c8a0da46ae8d911af2344c6b3824d0c0a46121b4c0130c8a01ac101836d0a820d8c1b4853d008247f45c38cfd23a90c664698d7c851f009c2ef85db1b65018e8ab86350c0a3762012c7130e1a009414785c300c50c368e2860923e5027e0138d5d1b0635f442f8cb480c7004c012830d0082234c2a0852f0f521a2c33d83192802027c03184768cf7010429b8363275a026c7e985410a5e047c23b43198f52234c0128905051e0db41b1870f06320a4415782ad0cca037c92b867b04ea39247068dd10bbe4ffa33dcbbb240e2ca218cc8d3004a0c34482868b0f520104147867b101a1f4418c8875052a120c5cb82751c1921d62418dc086331c3c83086210632228c6ea480d99de203443a870f1a0233bc6828cf50bbe09d403280ed17760694594468b8f52234c186890506da14dc1b1870f00d601a403381f7055a1a2c43ac24d047e37323e8ce231b8a177c9fc47a991a600941868875120a01b4035887f047e0db41b18067055a14dc034828f0a7a1ea42828b570fa20a5467a48759b2a234c0128875061921fe6e68dc1081e371243ac87506451ea63d4827510fe38ca43ac90500820a3c1b6853706c614f490d8d7d10ea237446d82ad0632423c471c6f70a0d21d629b853d0f6e141c43a48dd9b8a10946e4480d85aa0c6646e88e31732203413a831891c7150429b852f0a7a0a549bc48dd8f5238a4a1e8cf891b70db41b19257055e19ee47f862d8a6e0d8c08f88e2861b009414788d3004e19ec47288db061a3cbc6d488dd19010c36316830d049a2d72316ce231c923264704811b0bca092c208862c91cb0a3c389870d0b862392483c11b1925239601387a9120e046c4728dad1c92324c70648e5920e046c01382751b52368421482510bb232ec665467b804a234c6ca802711b619ec48388e51b5209d47244907804e320413a8c9a91cb3654469802511b619ec3d4842904a2) (ReplayFast.packedGroup 6 0x3b02090c0251ebe48cc92b8f691a523e1a018cf73084e00c47b440a7847e17ac053886b02423e02108c23f0c12108c2da86771aa10486233841d1ed1029e3d58779104e01962108f72806300947af92330866186c11c85ef08c6049c832800b0e0212a41fc92f707d9009601280311d1210547b94031804a00c47a984071ee500c601280311a8a0192018c025006201967b4840d1ee500c601284030c2a019411f820908c2118c7c08ec104ee084401887810f4a3b9c33b912104563e1c1488103020a12a43a287be804b029c0128e890a1a3da421f8d4507de1d6c6954025814e1854032802b004a3da40908ec10b6204541b785e5195a0a447c091d11f0d009601580a70c2a019411f848102363e1c01286170eea1dcc833867710d608ac7c082912281048611f84631ea604843f48c8a824318540328677224208ac3dc8f8705223b9c08281210152040c8ef806f225d029e0328f7b0bbe32746a78e8900560ffc2d880a71ed1353e7bd8c9d0c2a14347b48d031a9d327664e8f7a9a9f3dec0538c9d88263dca053cec10bbe1854032823f1b16363c6a78e890056354433b8c9d0b6a3b9c1488121015204040378f27014e02126a8c5df2261353e2ef823f236e352e33b922b16ca3b9a286c615047e120c773850d1ef6177c6658d03108648ac760450d847e120c77380670a1a3b04915811f0fd2322c8f78f528a1b08fc2408f870c2a019410480b5065e09cc7a9843d1a961e9433b822b052247442864d4b806221ac41d8f809a8b185411f812502463b04773827300621e0269cc48109163da40918ee69a5b458c6958069013934ae11f8f73170714242788b82813701b411c84311ef6026c2ef8865036e01847934d29823632b601290db10e911760e08585095e11746564d2787324f22692c00f001606b2681c24d1a05347e1d2856f26e124fe1dc825d055a08c43868397127e03040e292c8927f0e5c38683b904ba004483d893e90ff1a44438903c907b20f495f4027804e21fa3d4c5890f51346e0e1905c9a3317648a744198832503a68bc027240121d602b88749647157c5914177807a05da4acc58712b10b9e2b193d4842b0b9c10a41e98afa07a21b6c35f06d9344e013921895f70f6c57d46e18e8a1b8263bc35b18ed343e32c8d18903710d440d40a7847e029a684c38725a534168808da29a031c347fb4cfd86fe3f823ecc5750fb11b561c886d48fc30dd43f042ed870e0bb267cc027223133b62b98de68b6300c467645018b12140217cc02705f10db61b685b099eb11b48144cef8b0a1b9c39c4981893e2e123a1c743130234a2675cff10cc2036c6f783030511339e39f928899c313842368a0a99bf0edc3a382b4802744b400991ba99af152c5c84cd3a7c2164a668c3970cc24aaa662c70d271533061e0837096bb0de45ae4cbd872a34b264fcc9f26dd0a668518299260d32ee3358f88997300c485590b0996b0b4c9d442038406080465a8f45047e3cea65ac20104061c0485a4cb38f2220c42e44c9587463252653c5130fe931f63488c7c899712ac2654639894a18e2137c1bd0fba1f7c3c5879104de454a651c55721d5327e3ee8fcb10fa323264dc58325b932662a585c8992b15c44d24a6794ce3afc13bc27704ea3ae2649c27319a132467ef83c6991b428c9189306990b05f427b4c818ae215341e390e90fba1f8c05a8fcb0fb6079c2ca80df092e04aa63ec14527c931d62b7872e839b02ec0e64c738fc61f6c2e442e385c64e42505c567141531a633580eb25f903862b880e0977722047284b978ea24aca5c4c58327d92e1e2c1904a9703128488646398aae18e25b9cf2b1cf23d041208f3296d30dec9b74b5f8aaa4bb2557c555095e2abc7e84b5d9bbe4a3a5abc4f11eb23dcc2798f2296531d2c9584b238d663f42534c5852709299e13b82731e691d5637487348df7126451442b3893a27220b9c2b302e60ab22e9c7551d32174c37d8e96934b373c0f249a38aaa0f8c81c853b09b9264e383854f0fa525562c185a492870efc82a48138ae6126c1f884948fa336e43c747a186f2220444387910f42074408690a28c9f099432743db9326304c1ed8c270fa228644098b3b134a4fca409c9a312860f6c61389a3102620dc3f289931826255461583a51aae2fe46958c1b0a9220c47e78a6714d22f52409c3db184e1f4450c89a30b92152c4098c2892ab20c47e78a6717aa264c60983db184e2554614854b14d34e6c32887d11432268c4c98c1305922ebc1ca8ff892ab255439f8d9694cf1f4450c89930586304a3e8c9a3152e4c0c5fc9327183640a46148c7b10f21f6c1ed8c270a9615b43e885950a2a125c60c8097026129961d283a1185623a45ea4a0387221d624d9c37b135f350441b49a9877e03dc0f749a58a9615246148c1b0732076454b49a39326304c0688a1905921e545d7499f8dba19bc9ee43db87b628644c98c1305962de2180c37b06010f6e54b83db106a306a1edc3db1856265e3a288c891bb15fc3a585a287b70f6c98c8c2887b7156c1ed88dd0b062cea1edc55b263e2fe463d8997184212ac43b880b10e21a642a78709037e15ec3eb844b094a27cc068814508e60f6c26749978afe23724c9c33f152d263e2a48987a596411c2e4498182f61ce2009c0ef0025254e1c5855b228a254c7e049799fa6)) (q (ReplayFast.packedGroup 6 0x3d7c7b984130c0e3c6403d8f2719421fec42491890137028c7c5407b9ef601ec8fb407f820207ac057407b9ee6025c051884f1f163d0c2618247171500be0108f7b005201e421d8f6900aa3d7c7b984130c0e014c7738067006a3ce42fe804d1e3212ec051821f04423e2c13482e10bb618bc4228843108e1e1c42d90b70f8216b43508ca10d0219fc79391f7036e042408f8ec1005e213c7a18247045a01ec09981cb02a101ee6c58d8f21a60b3c14883a106f622647a1829308fe11f41504079805200d479c85fd0f4e020c01a8f390f4e12ec02a8f5f00423dec7b98413005217f402684d31f16176c90d82211e4e0b8428c4055805200d479c85fd0862142c8cb84af010500a60298ee700423dec78c8e890052015403f8f5f014e3d0c7448f7b013601ec03c86211f0d026e7448f4300ae3dec128809a80ff01fc744409b9ed2046c924407f80423dec20b80211ef63c6402a8f431ee611ec3bc884910ad01e63048057052e21941b785d9024101560108f7b04a23c6403c8f810bb201fc7c3860300aa3d7c20b805922f901560108f7b00fe3e1c30180791f02176412880531dce3c64314809b00f618cc7b488490ef2015203fc0531f7e3b9a03dc42d222101e60298ee700f23e1c1548ad080f300847bd825100f21de4424846124863da203cc0211ef63c64089805584a2046c240807f1ebe40bc793403580a63b9c0108f7b1e3200d403c80551f0201ec4229067238a11b4760407b9d123dec12680a500f63d7a052c0251e863dec12686290136029431482a92281015674480251e863dec126803510d61eac8338779108a01ec7af86290136478c02a86031e4e3e1c190904e8137100c888407b882e493a03cc0251e863dec126807920ce211403d81811ebd01ee038921280f3093411540538136014c7448431087601ea029c09b080601e479c80211ef6014c66a80bd024102968b78f86813701e479c80251e8600847bd824d1e3200d40528f8110d6419c42280211ef6026c0c0c5df0c0e18c205ec0211ef601e479c824d1e3200d443587ab0ef2209c053c42b1ee5029603c8f3900423dec12685df08da029c760409ba0a63d7a03cc0df1e32026c01780291d823a2403c8f43052a07b47af848308c63da203cc5fd009a363403c409b8bfa01346c681811d12029403cc06b00f2026c15340a583023a2406f80211ef63d0c14a8b650f621dfc0f68f5f09063da423084631f023b0408680a5017907b60108f7b1e86091c147862105622dba0c0c02103023dea04dcf5f0c46026a0c0c2510302100c0f68f5f085a331c7b441ed821e07b20c0c25103023d0c08790531ebe07b692d84831f02044e2308f6880433c640108ee702263d7c21782391d1200a4087923b1e8600941228f39009a41b43d3807709763c9c09a807f0eea1e1c8bf92c68227008477381ed02263da20f6c0210a8500c601881138bde10e48b0809b89163e1a03dcf5f0063120c7b440219e320084037806700e601c47938e891ebe3d0c0148245022500867b9906d1ebe008479c80311d12363468b8f43048a3c6401480570bde36442e59013082a3c9c27380850ee619dc43a8f8700f63da421c916080f7091402b80850ee619dc89d830719060a448ad81ed03d6474402684970cee320c1489217258e0e3c03d91df1ab64d7203dc38f026203bc13d86ce8063013421e8df304723d7c21e85ef1a7245847c340219e3200847b48463246610e47608f5f00623a24020830c8063045402c8213013500867b98f19004a3d0c03d802104e600c474442738496046c21389f8804310bc01042118902021e7df8f8680f73dcc03d8e89047200867df80211ebd01ee0848497006a01ec12584270262021c23687751f02419c43541138b963dca04dc6ff1f1500c6020809c804b00947af80311d1208447a982391ef6044c77388411f0e0a5c04d8109023e121c760409b84223d4c0188e89004a3d7c0898ee710823e1c1398f6904723dec020809b084a3dca089c0311d1200947af82111ea608e47bd82731ed208fc14a8b650e0a044c3d98ec10f8211b416682751f0109ce0188e89004a3d7c1088f5304723dec30485df047e09cc9fd8ee684e700c474480251ebe08447a9804108620c32108c21104e63da2108c2111dce00c474480251ebe08fc1978f8724ae100c21b92091ef50cbe1088ee700623a240128f5f047e183c1ff832f1d8200ec08f91e91ef610dc69643ff804a3d7c0188e8900da100c20d90631ef509ce1088ee7007200c474480251ebe08fc919881b1ef63e1c139882d20ce21148b88277883e3dca139c27504e63e042338ec0842300c47448039004a3d7c03682111ed2330c8aa8f7a842300c474482111d8201740128f5f047e206c7c391210f62419c43584671f0108462f5823f014f09cc08680a51971019640d8f86806300c47a9806504223dec0188f530bd600ac02b80251ebe08fc2d88ec1014e3b9c9198f6902361072053c10f014d08460188f530bd6015c0128f5f0c12108c46b821110ca3e0414888951f0d00c60158057004a3d7c11f80311ef6177c13b912116ca3e1c7739257080610b41ff8f6884ef00ac3d890670457471443581219d8211b47c040318056015c0128f5f047e10bc01881211dce0a5441387750ee6419c33b886b04563e042d5846d2452) (q (ReplayFast.packedGroup 6 0x3e9a14ccfcb10fa0a62166c6b319c2349a149c2930a423432153c3cf07a21f4a152c55d1b963f640a2887921924672150c55d0d6614b426d918309621954043429786f6345481e4295840247240594293875e12744724239876e0e342b18238851f349490d42839fe21d4a13ec39503b509ee169929884ef03dc15842738e8a34da122ca89148e052c554411f823e437a03dc5f30c92021a018c07b006100ae03d802a847701ec49f423980f61d0a116c07b19dd004e03d8012808701ec021408f80f6023a0c5c07b031508ae03d87f2843f01ec373417b80f605ea109c07b10b1084603d8978840701ec4a9420180f60f5a0f6c07b07b107ae03d875683af01ec39241cb80f61b5a0d9c07b0d59068603d8688830301ec345417180f606820a8c07b0cf504de03d8674826701ec316412180f61812089c07b0bad03b603d85c2818301ec68040bd80f614da057c07b0a5d029e03d83f2814b01ec1ef409b80f60da2044c07b0181021e03d8366804701ec0114085804e087a03fc5570b4214d441a80d125ae18e203dc203122501960ea81d706a614a40f9405d8dbe34c202cc4a30261015e2ad910c80a70d8429c873a807b3ea44cd8fbd08463aaa01ccd231d2a3e4c1248f9a806f152c9568c7a806b0efc66240318d1600c2019c1990e023a2c1228f44806315841b48fd0805b207c194402b8e9a0e3433a40258ac61c9a010c217040d00060158f7b00423d4c13b80011d1200847a9802d00ae0092014c82503e50096018802b0c6e3dea000c031005200ac7bd80351e86009479c80011ed210d47b98f5f006620fc04d4033805200047b484351ebe00ac7bd80351e86182401880211ea6210c01c8d4b00663b02000c0011f0200d47a180251e7200fc100802b1ef6182401880211ea633240298cc31d823d7c773811f01520bdc141806d21f611bc36a400180563dec01a8f430c1200c401480211ea6177431993f9108a210c773903100ce1014760922b023e02a47af84351ed242b4000912b01d900d6018802900563dec0108f531b1a01ac01a86010c0e3d7c21a8f691ee600f401b8f8119123ce415385fb1f1646f420c403780563dec01480350c0e3d7c21a8f69006200847a98637108a40c48d68ec1064a322c79c403580423d4c018802b1ef600dc01a403980423d4c0158f7b0bba211481883e10976210c85b8031005210d47b98f5f0ec6323c8ba8f8b1e323c9c0d98089026e1eb479c4037806200847a9802b1ef6177401c8f390c66211481880371e320c0c7c583dd097e3dca01ac5dd23cd00c601a80311d1100d601582511ef500c60158f7b00b200c47c0805d1e8601ac01a8f871b1a36442fb803f0612088415384ff04fa18a47af8cf9063a122c6a482a51dcd017601582471ef500d60158f7b1b1a36441288247049a3a247a18f39007e13fc11d403180563dec0108f5304a2091c1268e891e863ce40188ec10fda21540438ee68063028c7c5802b1ef600847a98d8d1b222dac11d8f870c0600d2014c02b1ef600c47448251005200847a980311d1200b402bc02b194a3dea014c0211ea600ac7bd85dd21fe18d47af802b1ef6182401440319ee600c40158f7b00ae3d7c30380211ea62e0c27291851e3100c60158f7b006201661268f388063015c0188f43004200fc7b980a32436191427884e1088a1424624403d80563dec0108f53007600f401f8ec11e323ce42608c9280af00c4014405585b64c3a018c02b1ef6091c018403582e23dca018c0311f0200ac7bd80211ea6177401a8f5f00a63da430484671d8200cc8f3405380563dec30480211ea6177466588431992352c760403580a600d4773405380423d4c0158f7b0bba330c02e8f6910ca019201ac02b1ef618240108f530bba495c7c388650002479a018c0311e7200ac7bd860900423d4c2ee8633108a40c42028ec1006a3d7c0158f7b00423d4c75d8531023e3da46618ee6806b00847a9802b1ef618242ee8633108a40c42028ec11a96210a018c02b1ef6090c0188845006900c60108f53007200ac0188f7a806b00846588f52806340c4655402f80de01fc9d7402b8e023e3a010c02100563a240178f7b087a00d4010802f1ef60094018402f80a601547af802f1e72015c3fd88490bbe100c303862e80af00bc79c802b1d12014c21d8f691ee6100c02a8f5f0c0e00848ba84831e4e3b9c0bb811f1a063b0202ac02b1d1208e421880531ef500ae01080551ef600ac018d23f1e7100ae02a8f7b005609ac7af402b849601547bd8f73082a016401580251e86015c79380850eea1dcc83390b722ea18347c3807b00623b9a03dc2a923a221ac7c04057804a3d0c02a91391ef5015602b8f6900aa00bc79c405580aa241c7af405780a6100c23184611d823e040178f39049e2e82017c02f004101561288053085a3da42018cc680a70084029802f1e71014e02b8f4300aa3a2403d805300f23dca03dc5d1066e207c7af405780aa3a240158053004213647c585db00ae3dcc215911722ad01e62158a6280ab008432280251e85014e010802f1e72093c1218e89006b19147a1402f8bfa1fc2014d0531e8500860108f7b00a63b9c01480551ebe00bc2738f7300f210ec7b4803504223d0a01ac413048e468c870402f80aa00a401a8f39009a014c773802100f210ec7b4802f1ef6) (ReplayFast.packedGroup 6 0x33c44ae833311990ca619485d7065a14c2194c321061a14bc19481170bb614444c188c911a90c8629883290976117c08b832112ee0da419f84a686d30c841f083290aa20f2c1e8841906d10f86298832908be052c462833912810da61b4832108be14c418689a1212a19942eb87ff079a0f3c248857b01be46ec47c43698642117c298830d13424ae44ce90950cca06f42eb832907a20f341e789930ffe1232190c30d06d20f841f988cd0a620c341b483e107e615dc190818506662572190c3290aa206f429883cb07a20f3427b841d10221c1c40489b50642131a1f9c577065215440de853107960f441e692b9122a1b1427a846f10221c1c40488cb09920ce40a5894c87c314c419481170a22260c46083390dc224f489f895086d314c408b8369067e23021b4c329061a175c298851106d2175c2988329079a0f3c4f885d10bd10da6481832da12a172c48a430d8a620ca41e583d10e12176c2ba830d037a15441f9880706d20f8428885b508de13240be86cd029617a4478832d11dd0f862ba8709054e2044298811711ea17a40be83e112a24aa446043698bb615d43848329061a15440de82a70f3614c408b83691182341c199895086d30c342ed83290aa206f41f98807039214c41e583d10a2216d42648185067e1752186c5db0aea1c2429785d70a620c342ec85dd037e0a9c87887ff094a0da22eec11711aa14c41e788cf0bba27c44aa881501be223c3b68cec8bb3155c18685db0aea14c419481170406177c47a85110bb222d22efc5310aae469c0a292f3061a176c2eb8329022e0f2c1e881bf07e6201c264851106ce22822eec5310652045c1e883cd11aa233c2888c850bd10c362ed85750bae14c41e683cf061a201c3fe848f01be27c447088fd25e60da2186c5db0bba0ca42a78531061a26b22eec3290a9e14bc08b85110b4e25fc98988d48bb7117c4cc45d98a620ca41e583d1079a469c0a283330992201c40783f309ea06fc36688f08baf125c87885308bab14c419488b31176052c19688b88b97199436285ca8ba305f406f85d487e70f441e787090aea1f5a194c5d106520fcc4b98b5f12c917461f9898d0ba20cfc46645d18b0249fa2e5c3d1079a0f3c2b9848d268a13d2237c3d1079a11ba1f9c5310b961d441f98583040649d446c43f38b960fcc47b88cf08b622d21f9d0f1092e0ec41f984a51155172e298833f0a62230c3a893a124ea160c45a85a7092e174495985cb0aa622ba2e8c3b10212172c2a9847e8b9706f445a870907a20f3c2be87d30f364b2c44645c38e96242a2dac7090aea10722d8d2f311490da62bd836886cf0f441e683cf07e6038c2bd834d06cd16ae9838485890a428a22fc32908be25b22d2c75110e514de47e85371155117e3a8845e8a871aa42a991c088bf15fc1e58f550b46117c2d3453787620fca298c32912d914be194875112d910761e883cd08391176387845c8a0346ec92b850088bb1174993451b81de026c4f945199f9e1e443548c7d1fb114362bf911e899b029401183eb09b90ca62668329118d01fe9ce807e86530ca42c087450b490ca62ab84a5221a43ac4d8899911fa433419444ff8aee13ee0c28d07212213da272c4a521d50f7e1ef84d389da22a2268c74b0d09133608b897b1156155c46392ed1362126c1d284cd07e623f2266c11712f6126c1e785831072255c6868937077e250c9a180df133233b4400889a894f230c28888c4890f06fc197447f87e62402216c70907a20f3c216447d87960f4463d8699217d11ee88585050dc644421f9c0e307e511be15392508873489c26444338e120f441e78575251a226a08bc4a1022e328c47e42a587c60a943488cff0a5a1944398909c885f02d4952442d9ca215e4946441d854e204427b441b8d221c643288cfe8833202426444059206080c47343ff8e9e156448543f3879a0f3c2bd905703cd045e08b874b11250f861e883cd0d9a13ea1efc1bf07a20f3c29387a303c90f761d189a487b31f7c5b443d78ab6168208bc4a121e225b408b889286df155c8254117935a045c2bf857b06f606fc1e883cf029a264c881898c829b1f7c9b741178e8a26b408b836f1332100c2c6800700060f5c2a7851b103220743c38849029a0f64463898d02c623821ecc403079616cc2d783cd1e1a3c2c217862f1e250f5e2bb83a30e0e06fc1e883cf0fa622043cd81e51a0e13b4970832911990dbe1bd8707037e0f441e78553133215dc197c7d71ae9045e4d688c7022e0f5c19788e1263e0dbc2bd83d886df0dbc4c243d98e0e06fc1e583d1079e153c402880b098e1a644a5432f865e26621ebc8c707ae0e8c2a98707037e0f441e7857b0a4e1e8c3cb81e70eee037c05a83d9094e025c09443d98aa606fc1e883cf0e0e15ec29383a30f46351c45543d7894243c44b6436f8ab62e021b4c3cd079e123c07188aa86cf499c401432f87960f347ac8f4b085a443a08bc8c7022e26b42bb81bf07a20f341e78707100a1dac27b818506530cdc4ab4117822e26b42a9854f131a20d44704117935a077c2a783cb079a3d647a5842d08623d8c741811707c6229208bc11702223af48b38ee0861b0f2c17d8691061a051494188e0864b4a2c40243218d220bea18ec58725690c36266851f09a10bde07280e316610b3e1678fad08163ee2167c423082e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x404197823f0f2a24bc1628916847f04044c68101065e143c11f8795124a0b14488423f82020cbc28a854b13f615b41bd870707960f441e683cf06c623d48f688ef18f621c43eb8d691ac610c411f432f82be0cbc4fd83450ae2337c479434593f6152c38383d1079e337c4b288f30f2a47b40df891f12761f5c1c2869910e21c5a197c33f12e50bae4d0850f1329040622d896d03b20dcc2a5870707a20f3c08081bf0ae20cba080c1d906a604049a1845d120504062b681630a9604040ec8353264e4e7406283e305d623e44d0858902a207ca175c51312f5040638383cb07a20f3c6b184e10fae21fa032c01300ca04020fcc9990a1e26320b0c1d9264e0d541a980c9017e07e2080c9990a26143c0b08101069e0d3446341019332143c289816106961e5408082eb114a0b2449142eb8f2a0f2c6b183e311420b244904101820222aa0b0c7070a9615bc4cc82eb0a260f2c1a2816111ea03441f188911ac60402175c3d1079e06fc94682ea869f409c8cf896502c622fa1a6c0c501ae05441a6815f867e057a1a6c45b03b2058c4b0835321c648b21a5c75906a6034419688c311820ca4251869f21390cb64f980d10aca0cb21a2c161264e22d2196d39d02a60cb2175c3b107bd058647c850f11ed057e4b3850f12c904062b7854b0e0e0f441e787d7105e3262032c8c70ade152c38383d1079e01940ec93271bc60d4c1b9869126861c5c43888790fae1f6c0df80d119322242032c8c70ade004c4c6815f03264d0c9a4806506a60e741df833d02c201cc08080a903b614ac88586c50e5a22044438fcf0fb631ec64c889c82c315bc1e883cd079e1424362872d110235a44c9415f82be0cf42b7854b0e0e0bac41788710b2a31ec1a6415f8a2a05840af42eb87a20f3c242415f8a960f2c1e6815f037e35a46b1823f086223d20afc56f0a961c1c1e883cf0fae057a0b0c16102aa4c0c1008197011606ea11fc3cb07a20d2c1a281bf069e23bc63d869910e221dc3e587c91016133c0a281bb066e05f417588f111d608fc18844858fae06fc47e415f90e231ec4a5406580ca4d240af81530871107624c859486c70f441e7848683e30c642ca40ad8b0e12bc2b081c103e23f4c42f80a706c602b218cc4850e5d004e18c830d083a004a032c19326864d24032835d06a603cc7e089ff04011076384854b0ade1072009c013118d0d3624e889c8097012c26c92d51a4d004e00988e106320c341a6856f0e1214c426485490922129c0a2900f120224644b844c991c20c64009830d069a15bc29885cb1322259428e84c911ed1476470830d063216c41d88cd8869b0c64186856f11c2004c298851d201e172c4c885490699172e6f186fd1ee914762b7814502c612443ca8923059214744c8449187960f44248453187960f444ce900f25d6051424889848a5f11b4693451da6322292264c5870f7a0ed4814900f091b010c0f9447d873e334a18cc8e100260c644d8848d08f9129e1e883cf037e15c48ec448d935a045c4d3854b0ada0d3223fc4b7033a05648d04319864a0c621a4c70d095e1acc1a49096863326c44cc892b25de33d418c447d9332337c4b6445f930a259411cc58504710f863a6873f12e50c9639f89b086331a942f983cb079a0c641158fa28027004c47041f99bd610e40a881ee8027231c08b856508fa20d40688fdd03b640a44f9939d06a6054c196801311f626ac2b98989128a06fc1924013828a0f840fc8012865b076c1a9843903de217c0c7832d02a110e607980ef004507e61e888f703f223ba009c9011322004c2a489b50e12117c366833712b50f862b58145037e0f844c88d77087111f6463848d0a5e15ac253847d07c306fc1f0447d894e077c23e845b0a5e22bc4b883a3093a11fa253c47d2092116c253848f11e60b24476448f82c6123a253c1631122123e0ec939d0a3911f6297856b0a62123c23e88a523da129c44e447d8a62159423e88f70f2a4e7449182c912ca469c8128153018a054428d82bd126911f6297856b0a62123c2b585650f2a47b423e854b099235cc19244c987960f4449d91a7028a132424e918088fb152c23e82c91239123e4808991115e1e54496848f059225c2247d39d0a9215941e583d1079a0f3c8d39025028a03142648151093a201c8d287fd01be123a298c52f0a6226b227dc3d1079a13ea2dace27105d14c60df856b07c30f3c1e887070a961f4c41883e08a5f045c45389ab0ae614bc47d81bf0a62262419291ed128914c608b845b209225a416489268a5f045c8f6939d128a129c4c4816303b214769938355018a37ac0a8802306a6392c0f7451b877e03b40f744a78a9e11f2192c70707960f441e7854f0d320c9221cc3cb07a20f3c2a484388923152426488092175123608b89a7052a15ac1e583d1131a15242c98d9d10610a5697588c6833711bc1dd856103de3f4c0cd853504020a541b4446f81e64d0222fc56b07a20f349da846f0ed60d2c98e434d87a20f3c2c9834d105e0d1c1a287d6883b0f441e78d7323b110661d28d570fc61f6c24e851c880b1a447f8434d87a20f3c669834b069a47621f9c32923750f862a5859286d3026c8a8432d8a6a0a52194c0f30a350c861e883cd276a40b44ba430d934e045e2ed8321061a175c2988117079e0ca44c188e7080a0e2c3ac88b101c6) (ReplayFast.packedGroup 6 0x31821e8c38f0515000e00187888013000c00443cf80061d921e6c00310410f2e00185b8876f000c411436780061d821acc003174d0d3e08c90d6869b426c5ee43478aae12849614345a14604763c2811c86870e845f8433981da48da192c83119310c8605a938280a337ec028938905bd0c7624e82928633106c38b430d8a963612185c59d021a04649dd42eb8e8e4a1a16ed00510610a9e7fc828507a60b7401342398e8e4e3a116c5590b8507e643e9018830f0efc4a181f3031203b20bdc3b712f9057e3cd879d0eba1f3c9cc414fa68e1a1209ec13d00ea06b2094c61f22821e0a088c3b10e1206fc7e5887d06161e2a040c5530f1e21c44c58e1280a73f2c025c87d0631004e2ae81ed07d64672003c6250639000e04088c7000627ec00986c5000e0c344cc898d0a1e0c82009c0070006004c186854d037a0f441e787bf0e7e26b43838387068a012a003c007135a07ac0014007861a15b400983870e0e0c342a681bd07a20f3c3eb81f90f1e20bc43881450eee16547ec8719016a001624b86910ca24142001c8fd00260c342a68005061a15c4009854d037a0f441e7800700061c1c1c3804b8a4e1f54153879710f220c47ec886d1319001e00387070007000c4d6400780060c342b880130a9a06f41e883cf0faa21e402580070d223f644d6404b802606f418685710a9a0f3c1e885270f2e000c0a281f9264a25340b388ca800f004c001800706f20dfc1c38971129a0ce4465400789c2004c0de83cf07a20c342a685710faa21e400180070ca2384c1f1916512fe12bc289899c800f004c186854d0ae20f3c1e881bd0a4e1e5c0e880b5279e0a9c4188595092e41e2001c04b000612bc2af800701021614088935f02521c8c355814f0e6a1d54029414f82f608ac28141298b0a0d4c1ac873b26b608b2088c585095e157c386871f20661aec1a98359045a192c39d4081869a26c2003c34d0649000e00980030222001c1bc80808223000c1d18080800f000c040830d0ae2004c2a681bd07a20f3c1e387dd0fbe1f5c3c881cf0006001c1a6873f0dfa26542618d8681030d341f04007861a004c2a680059aee129a001c30d002615340018d93094d000e1e68f6107963d541868571002615340de8d93054e20c42ca8497079e0f4429387a30096057c218800306860de40f380df1d160444097814e80070c342b880130a9a06f46c983cf07a2149c3f2936f00260c342a68571079e0f440de8d930a4e1e5c0e880b502be10c420182a71062165424b87a30096139c001830d0ae2004c2a681bd1b260a9c4188595009635340a74003821204a41868571000e001400180df03ce078c74583a9030e02020a7c14f19be227a0afc013061a15342b883cf07a206f46c985270fca012c342815f07064dbc273834d061a08e428a845f132908e61a68983047225820afc30d12461454490414f869a0d3c458404b829e0d1c175873f1b260d9c1868571002615340de83d1079e149c3f2936f061a053c1a3815f00950d9e0a7830d068e012c009837902bd0bae1a682eb06190d1e1868571069a004c2a681bd07a20f3c9d083470a4e1f943cb83671bb625ca1b3c6b30abe004c186854d0e7e339c97c835306e6073c0a284e109be17d429987390e76191c0574347869a26c439f8d92829f0c341a680130a9a129c1ef814f0976004c186854d094e15c42c9882f101e1c541a685b707a216cc2d783cd09f64ed4368886310b61a6c235414f80260c342a684a7068e15c42c988310f22073c404882f101e1c541a685b707a216cc1e6840109f64ed436888630f0e216c0a7929706ce26520a7c013061a15342db83cb000e000c1e885af029e1a742634401869a0f7e4d083678e7e39121a7c013061a15340de849d06cd0d361a6833f118d0d361a6834f117d0d8e35c91f4869f0c3400983d1079e4d4c3ef8d34869b0d341a788fd061a004c2a687090ade0de41b1434f861a15bc009854d07a20f3c9a988310b2a1e6c44085ab11e50d36009830d07a20f3c9a987df07be06441a689a91a6a004c186854d037a0d3a1a6c30d002615341e883cf26a620c41a685c9113d0d36186856f002615341e883cf26a620c42ca834d0f2e4f0c08c88aa87bf0c34009854d07a20f3c9a988310fbe0f7c2e48d35113d0f7e4ab830d002615340de842d08660f7c4988d3f12cd0f7e009830d07560f441e793530fbe42e21a7c42d12610d36009830d0a9a06f41e883cf0e1215bc293434b8ac61a8a1a2c56d06190c7681f840100e611a214ac6e30db6021a11fc145164507e600981bd07a20f3c2a140c186f206142bb89a480a71c3c39d805306a603042a28649206507760c98a6883a70ed42c3848d0f7902b61ca80cf03b9010e0e9816b015a010c05e80730639045e2c380a703ed004e08b8013134d019636292da8027238400988c6809708fc461401380260a540fc8065052a0d344d683450096042408b83cb093a12a47a4434580ca0d2c1a689ad068a12740848536868b403c0c9902926ae4d240a980a900460fdc9748344869b01944d6931911550d2e4d88065135a1cfc81492ef08da0f2c7aa4345a5de0f2c1e6902908da3d1a025c399009617e42978a0a81af031406b8022852b019414a89ac865f0f8c251852d08e5019603288c6847f143c46241018a02140a032c01300ca)) (q (ReplayFast.packedGroup 6 0x4f5c516814b0527242451b425b8f2a02dc11a89df048b181c5164235942602de03080b70a6e151c2a685c910621e449928145245d02de29b82350f2a02dc2b6849d04b615342e4882f10623f2c3fe8791252e091425a80e323c230f49de8c110b0a05f41ac425b8ada12745818ac70a92038c4c385c90be64ef4585882f075205f42c287fd06b22bd205bc795046a14dc2b6849d04d2151c0de854d06fe172441788310ffa1e447e79325252e07444b18a9f016e1134249862518760a4c38b86950d2e0b9412d83371821096e38483ab195e1e2c333866904b5151e3ca8235160d14de11a8c0086b31bac29b9022846b1274030879506b208d42a3854d0616172441888370f221f942cc92970a8605149178a57066e2ce22dad1f50ebe48ba2a3c547072e12542a48b0f0cc2425a2b0c5850e7e46aa2a3c4950a962c7224ad3f305962b0a11ac35900c208d4249854d0b9220c43c88599028a48bc2a685c910621e4441b87e50a864a5c41787fd0ada12542268561066e307a24ad351152508d62c381c300c21e5424a85470a9208d41cb8349161d08d62a3858703862c4425791f50b6e16d411a8180892b0d642e488370fca150c9a88afa86b31e541ac84950a9a0c2c59b4495958a4fcc2a5854915e64d3c577435986b2124e9b4868486b318dc2a685c9105e1ff42b68359089a30349f18c0e889b46ec06f861486b315342e488370fca0de49a8835920b22fea1acc54d0b9220c47e7882f0ffa15b481e939b0bc24f8c45b8a8f09ce1ca436f91bb1a62000406f86650cfa124c24a844d0c220d6231bc79515e118560c986df1a6214de284866507de1252030c79500c24f5c29b8a1f1422276424c856d0b2a20c43c8929714420dfc9a78a250aba241229bc0610df61e54030853727ae15c42ca88370fca18541ba936e8c2b376c4ea45378f2a0184509853727ae15b42ca8831106e1e443f285990a8618544dc833713cd18562a18791252e185425786e51382077469a8a1c8c2b180c19b8a168a6f4f5c4ea89cf0ada165441b87e50a864f62122cb3f16664a5c563406180c24d3c24e80610b1a091429b45e98a9615345844537895e12a47b587530b0a1b7c534850300ee0b546cf85e880c312740308795048a16342548f6b1ec61cfc29b932f27961854319c54d0a922c0a30ac595096a20c428a87910c2914de29b86330c6b15342a48b0e8c6715bc2ca882f1f9618cc28a93f3169518ce1d28d47168d14de62c85490a2a4fcc5a44061893a018225ac987167d01862c68795048a12a47b587530dbe1614394863300c2421c33786310a6e14ac29d84b5096e065c2e5847721ce036412f40618b1a12a40818061031a065c12f80d9214918ce2c684a90c5e3d8a29bc50905aa4e0429b46318a0e140c0cb82d48c5f16349f545e9820617a2030c58d09520cdc03040a788a6029c316d3a30b6b1b8c2da4625987a300c94b8b0a8c3f052c4844615985e2c0494b8bfc8b6312a47b1447b8326161c23d4245893a163425485870f2a09142d88f6a848b0914342849d0b1a12a47b182450bfa12742c684a903864d447f882830d4a256416f8615006b097401a4615820a3d9c451851518b219ac5f545fd8e7e31aa122c49d0b1a12a43ca82450ea63daa122c9fb0bfa05d478782451ec61454558461393661652307c7dd16d118263048a2e8b63183c0ee81930b621d4a307c4af02021d4c30785b1872e16c2080c6df0201183e3a9918d0abe23fa306c9d9252e2842304c9e3142a401c51c4607a00e28d2232c4650c0e10244df46079eb6108c73f44659e8e3d3420b8e7c861f071465f42838dbe1bbc141422f88ca1512030cf2109ce0004284903b1e7a0184309830f0da621a43d7822f058245e2302c9cf13ca27a480389ec84bf097c06380228c0724344e345fd893e2aaa2fdc70f04ba33022fcc9cb13720dec64a45f58b7616fc2de82df215117ce2b893b88bd712742f4c2f71dbd17961618a828bbf0e949f045dd874a15bc66941f19f9621f43ed81f08bb7175c45e45d9874a15bc1bd89a48baf22243f285d5874a35c2297c39f0a5d17462c687ee8b9f14ac91145cb8cbe1964043425f84be008a2dcc63b0c7a021a2d8d3a30b62425a167c2cf0b9d16de9ad8d0e8b6b12bc0c082950b670fa49f4425f84be44da2d8c65d0cae0a522d7cc7b187116768299257201915861d282cb078e0dd41bd8b768a870dd482c427d832e09f229bc06d037514c62b885b50b2914be2b68cd28a4f0d7c880825e8a3b161c1df8fd303e60674076450185862cc227dc4af0aba1ed226cc06d0a1109f60c6802280870e542b0827d00863f02070c5710ee20382118c2311ffd133e35880ae86cf15349f9420f815e4f72106c20d041e0d9a264c73f213e1efc8ee8490898f1cfc358909f09221efa253c3990e7e24ac8ee81370d4a129a109c73f0d62084c64384a782661b749ee44918db204ca246c0b521d1121e1d18e2e890b197432b808680c720dc1ba8062885b2adc19f842c88d7154c3d088a8885b28c42168c3e88bf358464c40298312054c0144317862e220a22ec37f03a10f2e3288e1686870e941a1436786ce0f2a14dc29b1a310f363cc909a84b7096c1e644338ca24e0a216c2cb17190ede2f086a110ba0eda20dc1430045100642883cc87c3394458c43df9ca2) (ReplayFast.packedGroup 6 0x3e428e809b008e0da2324c43715450c4e33582d30625172e5b487dd0b961f7a320c38711a518ae328821a87f318ac1fc46379a0e2ada315c80d0a19188e1f8929e8c2b291454f814b150d14363109053056104d6224861b0885000e09a800287b340141ec4211872a0842263c74526510ede36f8272840305f4286419ba19a2ada0b8c641076d04a613180228193131c1e1909f0f7e44bc0948d21064e37ea05ec46f033603bc05e836901360d54064820102e24b02308c2c31469181e59582c5164d18161648bcc8bff0e3c12e8cdb1a3517e607b91e5135117de44d8e5115c517b69ab90f7201d0446040837b1c1e04441368e128bd71d3435145db86ee0dd450045d990fa3f2c9268c8d02fa38f20b5c25d1979056e0b5815b0baf03c407a802287730b145ba42a7877207041ca825d019e0a9c84c45cb9c1616de1a990048b67099433840378a2a00da2d8c3af0e124ec22d4c66b093233922cec66b16a901e61c3807881830ea4060432f8aba0cba147c1b7051d02162fb80848b3315fc5574049a76e01222bcc49d0df5133e39f84ce8a8f143c4ba406186ea0182226c3a30899047e016842c80cf019c08f426f870609ba29ec5790e5514de1c389048a4f143c4454501870e4fc20cac555032913ee1cf8a6489ab0c0484d44b58a960dec66944958a9a0de46694485906e0dec6884437857629e2111c6bd1ca101265ef82bd176500be1118049008a282a016c02f067e00b44e44295852a066211bc337046d0fa67ce8f2e87a30fd431d86e30c550ed6128824b1f350dae2ae83e909b90bde23185fe852b03f485a42478e1e1c72117c5ed255d08ae29491268397385c9f4419f80d201b495a4055833e0152016c02f005a4a1c0e542219d4e045476442179eda091c79f41cb805a072c017802d06d5072e08182f71dd102c6709871900f30e04578402d805e337c1c4807904ba0cec1d9802d052a4cdc058925d21ce4024039806f044214249bf8286816309741c492bd203d00b60178079090a03e42c381c307660cec12e8cdf07120cd437b82170a0607cc0e5802d01b234bc80f8245201608aa03cc3d100f2040a04fcb531c262b2a03cc3d1005e24648dc918f07a200bc03c840323724e2466f8105076a161c0e18389066a0cec38081cb1ab6149c0588b5b013e085c117828a87a300bc19f802f07a20cd49358237090a436421b80fd00da4ba2080c10116610f46017874d066a08dc3de803307a112163de802e886f00bc3a687bd07a201e421b85090dea121221bc437090b0bdc6bd43d1893a0f42063c53f042d01e6017833f005e031c1d9833b04ba0e242c680a1052a0cd437b8701090a12a45ad807900660aa492e407993023d8c74080791ec9121612e81c30b0e085c2ce8502852b16a43c68623066a1bdc149d0811c79031e0178293052a031a1f3c79b1f961e447e7882f26c9031e2c684a901420a4c0178b5b01b2031c0e5810287a3335c59380e116dd0c2e5978f71098a3d2a149c58d095200bc14989190bd50a4e2c680a105250a6e7b28f491e7a33a476f42959232040a149c4a91f750a362dc8446848b0a2c2fb8284842f14f49bd837082030c745aa40a78fa24a5a030c38106fe2c22017c061005e0cf4551402f80c245640178245265201843478101042e029c14686590cbe172c14a83f50a120cf40be89b9139617644e6428d8d1e3e0c1468665067a4f444dc89cb139a0e8c2eb872e851b100c1348f891a1e16e414d8f7c842f0184017825d071e085a122c24500c216348ac8752848b00bc030868f1b3e04cc10c825d0cbe3f1a053c58d0df64daa017c061067a00bc03091590f2a04042c68753014e040c2278ee8814f3dd40828d0f22b21a3c9a880a717ae0a344e289cb0b720dec38186911922277a017c061067a018436f8585005e12bc05386b914d206cc1229164805f1b7c2c2870f00c245643478101052600bc081830b02fa17e2185c5cf266a1424283830f07ee0fd412f85cb01b20f9470b402f80c21614387838f03864d448dd83c3225e00bc6ad8365071e0bc41424293820216344e286fb0b610a3634786c50dc61b7c14689cd0bb6272a146c4850f050a0e7b68f4b199a3d6212dc6c10b6506ce257850300ee447a080c1010366018435c84af0b1a13ec8b2915904b60a0c3a9858514d2140c03b824586624132053c58703861ae425791f522ca15749f48829003a13542db80a6820301840d9934f0b1a091414683bf0b0e12bc38791bb1ba603b408083e72419091603081b3269e1634122828d8ea6096e03086b90b1a47d424e936a848b0cc42c381c3095e0e3c38781dd14d21b7c8dd83c31a62140c310802f1ab645041b283d083670a4c12281b30a9a0c2c1bc806104b60a3419883c7089b0e941cf8b3c851b1a3c12e854d071e367c09982190cbe0a3405a8cb327850a4e12281b30a9a0c2c280425b8a9a31ca122c1b30a9a17244188791278602d411a825d00c20e3c9b3851c846b0b0c1658b6e83671e540d98b0f0a9212520d9c061071e06cc12e82178a3a085c06c828483671e541618aea816f158c0d94061816e288c05b8061046a09142da934f146909163ca80b713bd08d63ca80b7046a096c12289df27ae28b40a58c7105250916302824506ea27744f08c7b1a8221ea12dc25b0bfa1e5405b823513be))) (q (q (ReplayFast.packedGroup 6 0x70c1a440fd91362a5a04cc9c914f24cfc52540678ad61654417887d058a1b52019c4111f69007e17085410066162400d80fd00661efc1708541213e1be463590750b1246ec89781f51efa0aa46928099003e29aa019c33101fa0b842a0833b0066280c1e98d3f00ce01de69f801b135201dc7be9139033101de128824d1d163cec1478309137a128c11540678b1a2b541ea8a611aca29b2019c0fd06760b842a0834b0536019c019839102d2159487e8cf3085a3a2c17e86d31e76092c0d44067880636541708541077e070c148826904ba3f8c6e9802d05f20bcc17a8f3b1e363e3410a87a50f5619dc83585e71eaa0f94076851b04be1c8403b813d12723d846418f44806703f4170854105360efc1418a6b052a0c1431e863b077e161c347851d03e60f9489c85b900660db46bf864700ce10fc23a429581f60efc0e18f7d052a093414f82f91e750c1621686d31ee90a6e2c684a90af23daa141cfd303de3ba42c38d531a4a0374761810d139108f61df91e503dd06a62b58cd70b2620bc43e8b7d0ec606761648b60833303dc1df8277055a185c2d94177876a3a3a08bc0f7077e461c0d1819d022e07b423f41138b2615bc55f40fd86620b842a080fd0b1223a48dd81f50e021d8414a8a6a81fb0b842a0858d01fa26a400d8a0307a634fc692852921420cec37e87010ea60e4c9e69301060a0b5c09e862723522dcc6d383d525aa0a0a07ec2e10a820efc2c6833b0dfa1c0437b87531fe2158c9e6817703de07cc07d85350b0e044c21681992292463c05080fd008211cc21a8a6b09e20d920ccc323047a066453541778676158c9e6865b0caa0e4c7f882e10a820a6c07d81a9231e03f40bb804114d60d9422283d105964fd21e8ca21058e2ec21b2cf6d049a3cc20d4c2e10a820a6c07d833b077e0c8c3bf902f03520abc1b283d11a4a41dc980830487a31a3c1e880868eff163482984a90af206648af8f62864716346d384a90af20c8c7b18ff527a50a6e1708541077e16347e981730b0e3494390875b2602369c18284a90af24b5483b8f6300ea0a6a3bcca49157215344844775a78a291c54e8d6515591dce538889b14f91b5636a8aa689eb1b1427a41298252475a3b8d0e309c51d961c1854d039d1d6e8bd875b05611d8e4fa889b13f91d861548ed71ad51d7e22981168eb70ab480590090c420db21e9c0f7077e070c12e838f1b5e034c6af83d28eaf09741c7936688ff098c89b444f895e492a0b4c3bf08fe05a40769237022d0396072844e8eab152c55e474395224334553473b95621cde3588aaa890b12145a94735893230c2396c5490a1e1cb2398c185152d1cb65ca818507b51cae0d28b1e81c3127407042238ade126411147278aba14dc3fc4725a1360f9e1c383e68e3f15342a48ac88e3b0694622470589322d1a381cb4305762caa37ac49d13d51b963728bce80b3025c02c46ef830a0f72375c4890fad1b9e2a589868dcb0cf454146e38006079a35ec3a30ae21252001c05b0006073a029c57100a51a3644d86cd11061dac27a43998b12070c1cc45418dc6150435e833f1801098634682de80a31c3c0e18d3b04c20142371c54115151b7624e8a1285070a0c79843cb8eee384c05a83ca8a7b292c8158a788a4f226c60944f58a9a06f4255850f0a4e14f427a46db8d9a2de22c7c50f2055150619e854083b71264289858e83a715948d381d303b5150635e833b1545099e2a082668daf30e461f869518851b5644d8a908da7143c55846d18a1e2ad224fc49f26791af635e86d1179d0e6639f856307311b4635e82bf16e9004e07980ef1bd6029400984388d7b0cf435e46cf97ee226c5ea46bd8d7a2a0a360c2bf15a91af619e86bb857e29aa358c4a305491ab615d8bca85ab0b5486546ab8ad6334a352c2bb15bd0f862fb83e08d471ae40aec4b302ba4592350c55d1a111a7e7e783188d3b2b8444d8ada8d370a94515469786622a5a34ac55d0a6d1a2e2a58c73129d04de2c28d9f0dbe048409b44cd8aba13320c5c18b05b607b2136c3b10afa06fc383872f18f22204136875c883702440dc841a841f441c10742ef98f61a640a582ee8d1345042dd901084930924775468185a6089c6838185241519f61f1867d213919fe3288dfe8cfb114423a9215065d19d633a8e8d1f3209247c8467b86aa050a33ac6750486093c74946759f3e090475740939d523ebc2098e9e811b024c04680228b8b124c2e2467197e60afc5c7466786fa095433342db85b6055c960464f84a60ab22e2c5c5274e3102318c5b1110117ae2518cfe8a3f158c2f544f78a3e13da1a4c587069117165e482c5171d0e663df909f0db2348405790b2841f24a497d8478815f1cfc8ee8ce70d664be41aa8353211a195405780870e6e185c3814137a3ea18c2099c3c10e7e4774107813706aa0e64099864f010d0e6639f86a52119083e2e2866f041d02de32d80b6805f0e642b392f5005d11ee84881e085b311ec9a4417386ca0b640b946678cd61f622fcc25d1079133e12e84ce8bb3041465d41f983f21762267cd9b077e17e2109c6f9088d07fe1e0873f03fd032639f8397038603220ffc2130a524c8439c866d099d07f60fe81ff0f1519762bf85a481cb03940718a508caf038c0f0464b87020e1c520436991363f240f04047895e15542c181f51286) (ReplayFast.packedGroup 6 0xb3c99f8ba2859f15bc042850f20561a345ce4295852a28c2166c085085a28442c78b9e851f021414787911062152416689190b92289a166c085051e1e44418854708590a6e12f854902520a6c2a48085051e1e4441885c9140d0a6e30f808505360a461648ba4851f4a5c50a88971751097e147825f02520a4419f82cc85530f842fb8ae885230cfc4ec428f84be0f140948ad713a20aec4e9428398e6150a12fc12910a610b42a488530ada04a41488593106e1f94417887d066e021434e825f04cb0cfc115425f84be150c16489d684bf0b244ea412984be04a41e282a88253097c0948c3911d22fac15d8bbe84bf04a412f833f11d2150494b87910fbe371c4fd88310a8e0b3c61f425f867e04a44fd8b15025246ec89789fb031205f41e18dc711d21c3c0e180850a8e20bc40784f90d8a34c415185c705be0dc41cc839a82530cdc12f812904ca0cfc0de8541051e0b9c61e828317b50b9e173934306ba064c9a4854d1212051498782d703750b9e5f682bb17850a3e2a081bd05ce30f45ed828f17610b9e1738bbd05762fa2173cc5905a22eac15d8bd085a3226c7e2854284cb2c3c12fc12904be0cfc2a092970f221f7c1bf82d104ca4d0c1ce83c685af024421c42d18a824a5c3c888310a8e1f7c1bf826506860f1a167c54317a60aec5d6425f867e04a412f42cd95ca2b72154c33f18710a7616990ee8537021450942958ad628543468a0e8523143c216406580ca13e2094c129135203dc0c7818903da049a0fdc50f03f50a0e1418bba851f30dc3338c10851b171c32642658ada06f42a0826526964d440c883bb01be2f7c6228709075e19ac3978881110622143b587bb176609549c8829d05a230fc61c822509ea0caa132c56d0a8206f45ef826526860e74622866b051a1cba132cc4517be06f4132828d91022ecc2d88c1285072ec42d88c1084cb149c1ef425f960e096e3528aea848f226c57d4245862e226a11ec87d0467226c1ed40fd905e21f407e40f5816603d2115c5271615000e43888791f961dbc00141f5858a2b52001c1e51f961c1c0df81e703fa000a0d8c82f1f96304c6838c3e835b10b44178fcb1a0e0f6a0d4c54b0a922f020cdcb4b0a1e2d3a029c5710a9a177c2ca83a300a506661c387911f9e41bc0e741738ada40aa0b7c6350b2505b624e853082d3207c430861d088d00f624b803d089226044fc41299352063c0c48d9b01ee0efc048812882bb3f4c13190f2804b16544188791105e21f43b1802516c6226c5ac40c3983a226c62d4085867a007a012d34d05922b4a00fc331004a0b842a08085071e0974069828b0ca2057419d801f14b2030c5518cdd1579057601282e10a8202140acc25d19a10216012833b003e1e5452c8aa313920d9c52540118e1e0f046e9838f01a6021400885fa810b0e3c12e80d301661d5c1458245010a008a08bc6d11571044e2a58549156501de56689ef26622cb2012c077067605a40128abd0a962a8c9f98a03139101de012801f0676296453c8a4b157a2a8c1c280811f96165c03b8abf06622a5c31b817d0ae229a4558850126dd01de0888696804b1ad41c989330a3e01dc01286550662045c5b68169022605640cd83da82b305741d18ab90e5a2ad2089c5710b1a47ac0ac8b6d05c215043478087154629e455f8ab106ee15244c385df022616544e493eb092e02cc04683f5051905a600f8a5882bb1d0c5504117803e24cc28f8a5915460e8c2b88a7914962afc1bb854d0bbe165402980f18fba34d2061c3a307522a42059c26301e2114c06180b281eb128c046812f026203d40f640b789464272042c0f502e501de2dd85bd016d019e2c285070a06091c0be83ef089619ca00fc2e10a82019c00f83bf0d720cc403b825d047a057407640778aba0fac0b7903709c634948714075a4de20c2033c07505c21504474833105c2150400f8075022e03dc1df875b02d2019c0cc861d227218fc0fb853304b5019e1708541003e01d419883bf022e03dc3ad816900ce0a3c4d4406785c2150400f807506620efc08b80f70eb605a42c6833b00ce1d4c35c816d038601dc24b808502ee126453140858aba0bc417e8085137a1b0c271407785c2150400f807506620efc08b80f70eb605a42c6833b00ce1d4c0d480771f663aac7de841704a2298a03bc463059e01dc53141a985c2150403a80f7024d05b62ae83eb02de349492084e282d30f8c25184410886017c0cc406786620b842a0801f00ea045c501833b01ee1ae41df81c30e2a1c341c9882b0d7e339c17386550d461bdc380875b02e620a409486af06e202140438a090c0208cc0a2856d00ce26a209ec4991899019e25d86271b4e019c23684670ba6298c0d8867507d216b4671885b108a120c8c48f9480cf369c095849708c21dd409e8513148e298c2a68595105e21f40338772827b1de45504117889e045a03ac01f16da01d400f86b905c215041df858d06620574414851b01da04f46a98fd3047a0374299853504ca096c3319382827b1ae41df81c30b0e0d8c0ae801d01da1d7c8384075803e01d40b682cc80eb007c35f882b07261c3435c82e10a820efc0e18331027a05a4351837104c61c0441480ed0a36008c98080dd23ee01d485a8e61137505a61c982e70abe1afc1df82d702e603ec07681ad07d605bc3b8413d8abe)) (q (ReplayFast.packedGroup 6 0x7d60c8813903ae1af40fa82c5171507c61d1857126de1f740f887e283eb15341d18571252e401c287878f0f221f7c41882bb058a150c2ca81f5041e2fd45ea856117dd083e0998b9083eb15c47e581e710fa48e45c941d7810a075a0eec379135d075e1dc8ba4827304e456f41b58e562baa09cc2c5027106460038606831f1c0c59841779f9621f42d5415d874615c41ba8cd2827307d45674121816a1172063c179038a135a032c139024234c2003c33f00ca031c0058589078605740ee800682bb4c9c0148d5a8273048443340ab9c2e4102003c007001602ac04281390736031c89783c30e1e070c1938dc2800f002c0558007027202141cd80c700160f0c2c4870f00ca1634897855d0386063c0c48327008a43541b8853b04c602940a883eb09c21bc490a938308e200ec8fd40ab8272031c0058065010a16340ae8d3107360f0c38781c30d12171c055817708d24e2419b82de82ef064494040ab86e2099c055938282bb002c69880650242076c0eb4139801607ac03240458aba151422984cc8017019400580c7085a15740e18587032612bc282911f0c5a1c4c22884fc807b0df43fb40398b2a329c24b869a80170194247800a804b009457d400f8a7610ca005c00f0016031c19b802594324cfc5d7400f801604a2006d2d102724102005c33f018e0ae403280c7077e002c0f981ef0a6603ec07c80a5099a06ec916800f0139002e042806500721acc1cd858d231a002c2a683070ad6031c00683eb036e31fc37f8177007a009201cc0c7036a0ae2005c0c700162bac4ef82bd15bd002e19f8065060e031c042858d036a1acc8c6839b0016003428d801702ae12cc0dd922d013900361df81c303120544076868702b9002e04280650d660e6c35b86a7077e157406381c30b1a0034007800b02ca0fac266868722e614cc29d90d506e23f4c331829f08e2385c2548045007616e401c8ad4836b019418384e703b6083c0da851b02ae12cc8b241b5877e06240da80ed22ca14cc7e9420f80ca076c107851b02ae06ea107c06503b60efc183818f03120544076826323ad076e0b283eb09c10586474816103b5031e06388e900ca058404281dba25e06241e18dc723761c3c0e1833f03b60e6c146913483b71cfc84f8d3b0c8e4be20c5c337175d04a619b8afa818f0214032818b0252004c61081db065a019406385410252004c63083af115a31d44408bc50b6206f458a41db80ca004c09480c717dd004e14a84a3002504a60ed820f010a01940638541031604a41c0832d05420a3c03280850316088c3588c188447144c2a58222851f01941968085018e062c09485410702083c0ed82a1037a152c44d88811f9e16c47ec87190d2219442f5828f04462ee2150c4e70a960aa44408fcf0e321c5c32886910bd60a6c58641db80ca0cb404280c7031604a42a08381041e0a84367854b1102221c7e787db1fb21c6434886510bd615ac0ed8be4854315ac273854b055222044438fcf0fb61c6438b86510d2217ac0ed8ae6841f0214032818b18560194042818b0252083c063854105422f341d382d3037a15ac1c0854b0e0e09549c8878b106221c47ec87190d2219442f581db18a50a861968b1e841f01940638bf68317157441c934b08de064429a80ef03160b6c1078023014a02449c34013a6864d241ae80128253019409482a1018e150419682a30d5a0b347288881059e06f417385b11846246460a42e7978e24645da42cf9612246458b42cd98c2246462242a380ca031c09482a10a820cb41518c291136220458e81bd0b622f2a151c12918cd0a860638bf482530194063854127421acc12f8129052a22b461f856d06ea483c6304295895e0b62094c065018e04142a0832d0ad604a414a82a10a42153457f8af71ca219ac24c8622854330ac60c829b8a26088a14ac2950a4615343528b0b045618c456e4295852a2ecc14d8513160230d40de8666853709541be8c450cd638d43ec4295874e15ac1ba82bb19a60a3e2898bb8825301940638bd500ca031c19681290a9a2baa094c065018e15041968bdf02520b445cd425f8d66025c2f583e3094604d432d82a082532f5c094851315d643a416880b5065e2f9a094cbd706fa1aaa063c01b135202cc299818f03121332032c065018e00a419f82b880534e74014818906720542014c3bf0a3607cc0a980290a6619ea063c32d00cb031c032833f176204a40328a2d267e2c3a063c065025228b41648bbe80cb019412f91bb010a24641e185fd0dbe01741cd910b05460cdc063406584be0f0c2c48129051e0a54216856b0a8e20bc418880f0f224a5c03282cc852b0a3c19f8b06851f0a3c094842d0ad6143c2a388310f220a5494b902b010a2e9214ac129085a151c41b87e510623f3c147825f052a150463d854305862b8c96f8aec852b04a42168547106e1f944188fcf052a31ec2a1825f066e132457e4295851e02141648ad8851f097c1e18589025202145188547105e20c44078791051e1834032c1f302fa0192147c1291462151c41b87e510621e44042828f252e284a147c9d50a860cdc4eb425f851e097c14a933f177d0a5612f812914590a3e587825f8252152412f829b051e4a5c3c888310a8e10b448c85c914450a3e147856f059e0b341998294859f021448c8a11267e2e7a14ac085052a) (q (ReplayFast.packedGroup 6 0x4d242c38013036a14ac29d84b706a60d7c07980c701124e7a113c0450a9a165424b848d0261083e1bf93e0836b064c0dd401982a200620cbc7330a0d03a62b7854d0b81039e24480e901ce1f5c1e784ef0d0612b2022c33f008a05963ca8006809f0f3463d4045960e01140278acb02ca2c740da819680930dd402441b58ae20dd40da8b0f004e2c543778128836b152c34c82970251065e0278acb008a059458e8b1f0a9615c41ba85df0b2a125c2a5849902ee2c34438831918f62c3a0b2c04f1596001c63881590369013e1078007099e2bac022804f225e371c0be8afb0fc2089c56a404f800e133c575858d0ea6176458f4045867a2bc2013c70f0b0a12bc534818d032e0114266400d82ca0fac0ed804f0156003401342458d9a09120ccc5530331097e1bf82ee84b7153c13d42118b060842065c0cb0ead074e1c581d2806b070c01a423f84d2001a10fc2e10a8105060a0826082bf0e9c0af407f894a01fa107c493000d0836267854083eb125c2ca88310f223f3c0fa400f816a003a0fac3cb0c81078e24b82a483bb0dfc2a4814b00e906b6071881280eb15c403a8592800f0cfc0034191829607ea0aec23f1871041e2b8830c80cf0df49784049935e1652004cb53169606a459b400783ba1c3c0c88107001215940e0800700921614511815d02c648bc25790710af20dac2288b4301c6087c033415d820e06441078a2302ba07d2024c19102ba041c024820d144501260ae8107085a07740c880090092151c9758a2082bb20bc0ee8191000e06b40ae87fd1f9612742b68b4301c647840f1817d182616141ac41ad800e06440838b4300120cdc0d6423f8352310a107c15d03ba0126099804883eb4b342e441dd82ba06440ee81f5041b326462141dd83ba05740c8800925d630e44c78c4483eb07740ae8191105e3f2c9658c4483bb001c5a18191832207741658b6083bb06440838a0483634dcc364820c8353237c2a34191859205720c5c1330571057608393f482a7118c26e412786a64c52083c009263220d408392cd0ada03440428c391886300463d88790fb6164c28a8059186100de62180371871041e004875906ae27cc0a9939d2632034441a8565000e062c1d1815d0352049c06f85d70be6125c02c813101164b64083415d8eb20d5c1b989f302a64e7498c80d1106a0e8c2b8815d0a96049c06f85d703ce1e6c7e7871705762fac34c86e482bb057415d8bf4824f44dc093418b800e00244f98153273a03440c7815d8166175c093c0230116049a09ecc47187a401c60140af866e304a03bc3371675014e57e8c7b15f100f60ee8594804b1e3c3c88177278100260048025007a2c1c012c025001204f40298367140a02141b382bb141a284c03b8a2d06ce15c42a680af146a26cc2ca8497054a1bea03bd007026628d2029c00716564cfc4f5402580120094583803d97664cfc5114025801204f401e8367010a28dc5098053066e009201ec54d000e021437a8b370ada165441888370f221f9403b803d165504f656f82c913bd04e616983511a0d029e5f080a7186503ae0d28bd881732f8c0538c3480970ebc2d44009801204e4075804b01722c1c5ef805b0a9a30fc0ab813d014e30c20abc71d17bd02e600481390ae203ac0ab854d0b2620bc7e5909b17bd002609c857101d6012c0ab80091766153425d80b300b630fc0ae8c310932165441887910dae08fc3b2405b8a2630c412f86b11885002600481570a9a04e42b8859301d6012c09b8337036100260ab813901d6012c25d854d0ae2164c4188791105e3f2c0428c0112d62ecc622845d264a05240a383b1258a1f0c92690a30172016c004848926a613bc341870a82af03ac5834139800e2d0c075c04b01d6064409c825b02ae2e640c58bcd0a9a07d45e2813d014e2ee20fac513177202bc3588bca831706945cc4157809603ac0c8813904b6055c0fa820f031604f415d8bee841f0aec2a68571093202bc2ca89b317e907d6289818b0d620aec0578bf483170aec5f2415785761b945fb833700a62f5209ec09709460f8c221870f095e1614917815d07ee055c022c1c7008904e60c88571009604e42a6813d03162f2c35889b3083a2ee20c5c085174a02bc5e68053031504f609c819101d6012c0fa80af041e04dc62f86b10279083e060820f0d62088e19b8c28841f0304289820e83eb02cc111826703ea1ac40ae8c5e83eb098c13380b303ea0a7c02983370a9a15c41478c28827b15342b88c5f027a184a14fc54d0ae2319c147c9b30839099e11180b303ea02cc1338053051a0cdc59181450eca07e43c7428d866e3082133c3790746318459180a501163202111c0b303ea15341d185130446098c251848d0cf9098e1628b848447097c2898c5300a6083e19b8c1883eb15342b8808503ba16540fa8c0902ba126460241f58a263014358825f1819057604b83e3094648bc22183f7014905365918145121104de257813681d70644075854d027103ae2b8859302ba02140ee8af0814f0eb407584990be5012e025814d000e30e40428b07168630040538bde809705340258c3883af3f2c43e84d32499012e0a68633000e2c1c5a18571010a300494b90070f1e1e446218fcb106204cc2ca8c450762012a029c3790a86014c3ee414d832204e40eb81f5177e0de494b87910299) (ReplayFast.packedGroup 6 0x1b7c2c281c10e1e12bc838850308a2114c0d980310136188439e8a7683df128c33e415b82b6011405c41eb808a2a8a0adc0451546056c0cdd049000d056e022815b005a05ee0038aa282b701140ad815d0859056e02284a7027b31c415c41398f2225ba085c9c9059229e2056c00714e640ac5224099815a056c1534045813200740988cdf0132007455b874701324bcc00e810b008a292a04cc10b0e8e4a1c09c833f0472026209cc13d0272129c085413d82160bac0da800719be10b455e89c919320cd40cd413982160bac04c810b05d6001a085c17b0272042c09e40518b12014209ec33f15060cfc10f8a8b19be0cd409e8ab6801300742c682e12536002209cc139047207440f581390a82001c042864b14f2292c0f789c9006e337c55b41ef837a0954383934d0f1e49ec3a39075152d07ae0038abc8273337c0038085036a074455e81eb04aa0e1455b833502722a2a0f5c00714f107460038a8282732af438383ad02722a5a0dac00714b1066e41788311f961e446838afb269a2eba0c8c33717f10476071811d23c103de58580f71879057e99892971785055e19b89c8827306fc09c415586fe0b841048793223a029e1749324808b23a44cf833514b22a5c1bf854d227e0ea40c28d0715621e6c3ce87910ed6074405a8045014e2aaa09eca9714d602f452c413b95061a1432440f78a1e132a05ec3ad0d0102de1fd90c700e607ba058cd07030a06fc1ba82d302bd029e289856b09320fc427b8590808b02dc1f18451030214b201bc01d026200740228027014e0fcc4f98145006d029e01388e9014e009c1e185890e1e0114273801d1546292c0c88ab10aba466468284510e8e34ea053c02711d201142a5856b003a292c5419007014e2ac424c8736804f011405889f3028a07ec273801d017a009c4d440bd808a02c44f9814503f61d641a9879525e6139c00e813d03de009e0be81c9156202f401340b1827601141c087070ad600740aa81bd016226a40be80f7077e2a8c55f8335152e0b4c1d5889b0d9a0c6c44082250c9e1d72058c045027605540de83810a960b8400e8aa3157e2a0c3358e5111023f3c058865102ae29e4333813482af0e2419a80d305162a5c12987d882ab0074525413b808a007452581a9003a2afc55883a5041e329c39b40cd94962afc1d28e431ca22a0a022c04502a216240e184e70ac604cc0f5873f1a76427c2e6845126b61ea425c4045803a011498c8abc808b007455f801d157a033400e80450a1e04ea022c045019b007455e82e1003a158c0aa8aa7149e055c28986d1019a2ab20abc01d0fea20c43c89297156a4d3c53e82c514d905562b182e109ce00740aa85130a1e055c9df8a9d019b1acc066415785a2055c07b801d152e08ec53c82c514d5055e00e8ab115064d3c21b4155803a2a8c00e8d651495054600e8abc82774e8455840458e120b842b5801d0e9a4e8419a8d33071a4a9c9368175008a3c741d78e5102a239047cb82e31101033619783e319ee033409d84da82a329c41898a5e827b0ca453a8a9f05762a0209ac335152d04c600f8a8a81e7433454b40eb83ae1772074d3a114ad032654f81a9154902e600e8aa2814f16541d0820e808b28fc5428a810d1a29fa01ec01d14b100de0fd8ab0804f2adc55f829d15f5007619f8010802716745984011803a001c013825d007a011400980d319a200dc04b84a30256037c0538011188630e48038c00814f310c622857121460f9c61c4037800e009c12e8cd1003a00f40098571008a1cd40538011006d029e2b8854d0b2a20c462180a71c0604f2053c25d0ae215342ca80e90b6e20c200ec007014e034c00e40a7800e009c01e80130ae201142a680a7019220c439a8594814f001c013825d19a200f4621405b9872143c61f4027804e00f4009804500b6310c2b88bdf0e4a30e202dc00718e2055a013c00701a600740038013269e157401e80450a9a029c07580b9004e016c41780f3066e3f2c6838c1280b700f40098571008a15342c9805b187d03ae2a68007269e029c2ae857101d60cdc60990cd083a03ce41788311f9614dc1a64037806e3002065c6e5200e2faa03dd34f000d00f6009803d092e0e8c02283790ae215344fb932b21d100f62b880450a9a00f200ec09709460f8c19780b708ea04d4353807a8027004c098800704ba334400e80d3008a133c2a6856d036a025c251812b02a2164c079819b166e032c0aa85d682a3001c02284cf02a106d62b68045000e133c2a687050b2a05464189005071e2cdc0228007099e401c5a54131800e0974668801d008a133c2a686b10e0a32dc064c55d01a61e447e790051bbe1904140858b0795007600384cf16a5004e009801d168615b40038c71008a2cc406487050a8203ce5a990070d622d2a064c3a10a9a12142ca40c78a9a02261078594803b001c0e1820d237644bc1e18dc705c2032407780f30312054404480910262125c00e856d001a016401bc037186100760488045000e08341bf856d09f64f84113401380262d0c009856d008a0de4598859d241e2d52009c00701a601140e4858d041a0b8402c801d0026124c3a980c717be3114003804503920834170801d00261534618829b187d031e2b68105008a0cdc5eb8f89114622b4289849480270b649a48013096e0b5a009c2d92686))))) (q (q (q (ReplayFast.packedGroup 6 0x30aa022c00501c20074022804914b234fc55b4049818e038400e875501920124070801d003e2a2c1ba81f0808b038400e803714b2031c07080490aca007400f80d1000a012c06480f3013206bc0f78aab0a261d5402240c981c200749798aa28097031c07080490aca007400f92f30226032463681af00962ac2064c01f01922a1a063d31901c1017600e8513065e2aaa022c04510dd012e022854680930024070801d157d0116075882e80170dd42ee4005801600f40028a82807b001c00e811e80170014541833f007a00dc02480450ad600142a0800b074a012c24e80c715d5012e0028a0c809300140b28a82808b0014022400b97be00162a080490702152c00580f700ba012c2b78e511496220444387911f9e1f6c22e93250e2e1c642ca80b5028a0012024c04900ba012c9d08abc8097017402540cd949a4a5c559405d867e0126005831d00ba002c00480f70a82040402480cc80bb150400580f70202012402e843702722af202ec541001603dc08080490097012c00585411ca222043c892971561012e07b8a4a809315041ba800b000e007408f812b035204cc02e93d7075e19ac728804b19ca220402489da826701744ee412b8a820074099800682030ebc1708101148a19ac728854d19ca220402584970f222a74992845d028a10bc30a4101875e007408093d713b219ac0258ce5143e125c152812a827300242c6814e8267047c51a89df01964d3c516412b803a001c512934f02030074003811f13b2032c51040f780160c7407b92f301c103de070801d0f2a1922070c165139100e699f8a7c8017018c19f800a801f002462c400b8a820384005800f07420b0c00e8007023e15ac2a5871505c2002430489e3041e00e2007c0e1001600242a08b0b0e2a003a070c00900162afc2a08007003a03dc07082c300124d3c51c40e1823e0b0c07040f781ee0cfc0038009269e311a07bc541067e0074003811f0012311c20280f681c3002451789e3019704e494b400b8016066c031400b807a1504005800902ca2ad40d48ab903a62a9c15d879514f9002e004800b03362afa005c03d0012002c0b28ac105864c644e6400b8a820b84004879500162b04553938d0bda4c649c491a48093125c34f403d8092032c01e40d580122d52065c0cb0092007454140cb834a0194024408d8012303a044c009163d019600e806380122afa02ec66b1a3d0146004854d0a922c4a024c009009204044f580498092014402e898f17d6018c3738bf480c701ec541405d808a0146024831d0092002407085490a96316463382c327423112027c00918b22afc003850f023d012650681a5003501160048bf6803728dc004c085001200440048a13003600c61658b74803700240228c00802300745454009802200c447480088023006c00889c9059629aa018c011001216240e1870f009200dc0278031200e2ac455b86df00ba29a483885b503460b52027c009009200dc00881510bfa2ada024c01b0022179400889c880630044027401b83d600460228011000e047c2b5800905c2163402483750062006c2a68063066e02340d4808901aa0194028859510621e447e7932508ba1c640a280b50195035660d8c9901670e7c1074089800e047c0d4854d0ad628b450c839f0111023651a82831851018e00d854d05c2001c022801100620dd408f856b0b1a018c04680b300a2165441887911f9e4c9422e87170e32051405a86910197194494d40b381960e841078c98811b001c08f81a90a9a15ac5168a0d07420226028808880c718445fa405183c615e200dc0450022006c028833713be2bec0318c9880a30b840038045002200c400d8b1c8093011400880070012006c170803100920144007c0610bd200442c6808d1446157464c88310f223f3c320845d001e1c62046c011000e057408f4051808a006c5834049808a0b840038011188600c61e1873f25be0e5c0ff87bf0db20142004c009003a2964024854b001200c42b8808d200e26cc2ca84990137007439d408d803a013e00d8a4a809300240a88133003a011455e873f02750026018804f0a96002408f800713924fcc0da4009809e00c400482b314b2152c2b58048801315ac2a5871506ea023437a859510621e447e787170e321a44328809b264a11740a280b50011026e00d8aca811b152c9f9856b0352152c04689b30b2a15e40f18a2c811b006c4ef404f803600c40278b53146a0d9c58e404f808a31c40c54031808a00c405c811f02f500c602280b9008a2d0c02280310702152c38a815d1546288c64c816d10620ea47e792b70a961e442ae801b008a163419b8af50c82117429d83208063011405c8045006204cc6214031808a310c022813c8037026c00e80450062162400d87950c920742018c09b003a03540278031156d013e06a81fb0a96026c2b280d1003a056c387804f016631b40da8ab70ae20e8c2c286df1b3e2ac43378c7b10e221e47e587db03ca342c2ca817d01be125c99a850902560c3c04683fc809f2964558804f150503560fd87150136034400e815b05c215ac0d9820901aa07bc0da83a31556144c25a40d581a20e5406a816b25763fe2104c09b02b6007435d8a82836707ec0d4809b0aca31b40d941fb8136007455e9319013507061648b2a8367001c558409b82b61e54003810a8063) (ReplayFast.packedGroup 6 0xdc52c854d03ae00bc02e4039803a2ada01ac027003a002c00f8175006a2adc02a862f01ea001201ac01d0da500be3c78120804f0cdc013810b066e009c09c800b02161b4c08f4027866e2a8a00dc01f066e292a007c0650012003c01e811f154e030c4e6400f8016006c04480090a1e009c0078aa7139a1b4409c80c2801f002c287856b003602241bf854d000a001c06a80350282003c2af86b309be05140e7802f2675009e0228007269e00240248c3c8037002400d8027007a2ae49a88a5c804f002c013800909ce0cdc4e68117027200e200dc00b004e0114003803d0a1e019c1b3801a80cf002409c8c3c808b002455383671399009e00f8009066e293a005c005001602cc03a80450e1215bc03381bd0a9a0dfc2c9882f015a026401383ab05a64b143c5866504a6355403d4027803a002452980271a7e2a5204cc56f0a9a164c4188791252e3f3c00e8009013203240138d65153e1a8455040ad80ce1534022856f0b2620c43c89297105e0dfc0de870900ea02cc005801d000a02b406683ab05a64b143c5866504a6355407440cda7422a4a056c0670a9a01142b7859310621e449928145252e20dc3f2882f10fa02cc005801d015a226c2a18a9f16462a82056c01d152d01d602280670ae206fc2a6837f03ba01d42c98149028e02b4417407b803a001452d82290ca201ec0da40c99ac22952059c00b008a15bc03381bd0a9a0dfc2c9882f10621e4494b93250292051c056801d000a002452c8027199e2ada056c87d1f961c241d890a3249a4c1c45481fd01cd01ee069901e80cf002c030c01d01950116032800b808a002c03d80eb00c215bc033854d0b2620bc418887d0f2202b405980e101921a5421640c98012226c3b9934d138102ce2b7854d0b2620bc43e89cb153240ac44d811f14f502b62b7854d0b2620dc3f2882f10fa007c00480c91aca02b436a811e813335945524067808a002c03d80eb01950186022800b00f603ac03080890a9a033407080670e4e10b2030c045001601ec075800900c202cc08f8098816700243fa8a9b01662a9a030c01f00c200245908b0b0a9603da075c03d01d61fd42a688310f224c947e78101007a03ac3fa882f10fa03f444d8c2881fb0cfc075854d007a1fd44188791264a20dc3f28fcf01fa040667e8fd90d220b940aa8f3081fb00246238543185903ae19f80eb007a15ac00f80fd0a96164c417887d048d03f658482d115f903ae01e856b003e002457f8b210a96164c417883710fa1f942a1826481c3001408f838905ba1fd2066c0091581031e00f89de80f70cd400580090ba1002e02293a1018e01ec2b78045003e014c005854d0b2620dc3f280c9205604e4056854314e103264e185431381031e02293a1066e01ec2b7801f018e002c29e8d651385002e03d80c90015032e00f8a4a8193106402840c782720112005c01f27ae002c4ec407b808a4e84022807b001204e404cc0eb0132030e1648a7c813300244e64067801215ac4e6902b14f9014e09c8006808b007c0028009008a2c4404c80670ade164c4178831106e21f43c887e500a60dfc080845d252e226c05a8a930186001c11486511a6a407c6084053803e011458880670ade164c4188fcf0132014c587801f162215bc2c9882f10fa226c01e80c68133007c0228b11000a019c2b78593106220dc3c887e501320dfc22e9325252e02d419b80cd0c0608a467d86511a6a29d480f86148133007c5878045003e2c4403380990ade164c063c8310f221da40664099803e2c44005801f01320ccc5814099803e1da41998b0880cf01140048067013200f40658c588133011403380c70ada0402033c01f00122c4c59081a9007a293a022c01f008a03f400f8635008a032404c803d0ade040408f85630ade164c41887c7003e290c5228a3d071a1d343918a3b0d22019a04cc09905a203840658c1a81c30b4457d4099800a03842a680cb0fea20bc418887d0f22226c22e8c11152602d404c800681c315bc00f8107105e21f4070889b1485041e00f816e81c3001c00f800910fa34cc11540c9808a15bc00f80c9020203841d2800b085a4f5c9a88cd90e3d040608f803d003e15342c988310f224c9494b8603205629d2070c0c9066a00f407040c9808a032400f80fd801610649eb40f3800a097493140e1803e2912064c04b0192032c61c40c98096014600f8b06808b007c004805101920dd40798045007a03dc07087910fbe150c54d40f7803e00242978afe808b0dd400f80510ad611f402240f38192007c028800901e6047c216935101ee03843c888310b2615c49e882c9165903de00489e305922b82063c009018d03ce04480cb001d022600f808881d7007c0048b0b144e05cc5db40c9803e01444a380c9003e002458f80e1823e00f400f80510012057c4e640c9803e0144004856b0b2620c43c8804b0c49031e0658ab480970e3400283b30791011600f800915fe032c60f402f8012127451b401f803e0594022802f00962a5c3458abc809701140b281090566007c0b28abd0a960114025856f154600bc08481070b2a296407e81d3085900be0b28045021200bc3ca810a805f059419a8aa2803f059400f8045021233ac085401f82ca007c675802f15162a8c53c874d041629aa04cc661203d012e0b28062809315ac00483750dde)) (q (ReplayFast.packedGroup 6 0x1d2c2cf40558e221c4c04340198e8a0064028c3c124b100662489322801b001402885c518c60014028800d163631745a8800501822342006c00500aa014458d8c5d000a302c0028dc7184e0b4c2b9912f11d246ec0778019012206240be8589078644040e181ed00b2313c1f8806118ae00340b0406189560bb428893930f89015600280510b8a318c002805500a22c6c605900718ad015600280510b8a318c002805100aa0cdc62e8c0b18ca2e3c613829d057e05f44d48bf280ab001402880530b8a2d4462e875318ca1ac403083f90ce1014e0028b1a80a34c3400dc055003601441628b9280a3006c029805118be019c64d8b4e80cf0444146405180a209a403392770c0d019e02882691936063a02ecc9b166d014602880c1044501462ba8709037a154c0408fcb10fa493485188a9260e13bc375401b80a6017402a8bc518be318460480510aa60cdc61082d3052e006c5ae4065a18e0fec8cb9381037501867ba8f6109d613a4868924c80bb014c2528c9b0b4e1d2c02e8bcd18ce2d5406983a30c5618e202ec4a50b4e1d2c64d806117962cac02e84d51731018606986390ca212942ab85a10ad2169c3a58c9b00c2027c438887d113601da030c3a506f20184907821b2521018e1bc8b37181a154c0018e1280c30304111805d81820cdc5d7825d0b95014e02992770d822baa029cb1500a62b2a02ac74b2565014e5788b1f196a04a2028cb1518aa154430f403980a6003c21680550ab6265c02587950bb6284c01c8051066e28dc1ed82d313d628b412d854f057209b40a286652006049c7e0405380a6012c51a4055800a012c51940538096003c216856711ba007a025c795007a2ecc0298051007a012c5a14051801e10b42bf856500a2168a025c00f085a00e40298337132e00f402581bf18020df46218707188a0ec41ed82d301c630e44b5869918f621c443b8fcb10fa1e2c3e481e911524c1c12b8259030605fc30581b08073058c6f184af03b24c9c01c8355018a06dc98784cd0de61362029c03d0011012e00288db188100f6007842d007a15fc2ad85a3009601469a481932686214c9c48353228a035c03992e880971e540e0803d132e0cdc226879503920b247178ba50a862bea01ec795000a34f201cd39d0376467c062827c805316140cb400f867a0cfc007879518020a44509400f867e00e44cb855b066e003c48588730b4e14cc3ca93131126012c01480510079012e2ad816302a64c9a014cc4507b6288c61c8b4318624a14071847a801f00e400793270ab6058c37e916509c214cc23185a0801f00e43ca800f00521d2c19b8997007a012c028c05d001e00a43ca805100a5012e01c8997066e1d2c3ca8055007b00f43028a36807b003c60b8c47187a289c025803d18f50146028823280a7014c02ec3db196a070202ac0551885016e2c1818680ab16bc11e887080a7286c65a89ec80a322047e78c7b1459013e23382f6809700a45a24039800a302c19f80388093001468e4039866e0024002800f005200e45a84045800a2f2201ec8711f96195a01cc00506ea15dc3778c26806f31a45fc4035800a318a017d0e50e2d00b60028c0a804f00145c74025800a2d42010c1bf07021c1c169835103c1003e19f800e803f0014519401d800a2fca008c00518ad003e3ca82b8801700146324009800a3102003c25d071e17fc0108284800b02140028011000a001c00780090ade002c012801d174a127c0138c04803b0024005800f003e007400384bb023e00d4070401f867e0076002802500623002007c005181a001c9d08007000a003c012801d174a04e4546401d85923002007c007000a014c6064007800a0074005800f0a9600242b78005003e164c41887910d5200b407080070c0640ac537402d800a04c4007800b0a9600242b7859310621e441c382290d523f3c7ec8005180e12f49a986430d26178411f86dd1292300432993c70cd21002012c0051425007660380050a1e00f4545400f801e0014545400f800e00140798c0c8017001400f8af080130234002c00f000a401c2a68009003a002c012855d0d6200b425786411062026c031856f083900b600e802d0a262ada016c01d155500960078005200e002400e8ab0800b00240028150801f0184004c005001600240078025157a00b4017842d006e157429b8324806f00bc08f9007267e29d2017c5130ade00bc36940358a2615bc558802f9556009e2ae854d004d00b600489c8804b0024065400f80c6002619f800b000a003c0048007005a0094017845f007a144c02d8035186100be01e8c4305a2088a012c03d0a26143c51a8a2d006a28a2004c025001e002c01e8513001200bc62980358aba153401e856b004d00be027800a804f0f8c0fa82a4804b00140048c6680371a440aa400f800a022419f800f018e014424e93e2801f007c58e40058096002c002800f003600940ac8027005e00d42a68039029a15341d28375003a1c2453c8a9715620b4c2a1814b04de029a01ac061004900be00e801f0a1e0b445218a930d6600ba013c0b9004b006c007800b004a009c01a811f021500d601382d1152d009e003803d0a1e0b449a78c1a804b2a8c0058007005a4d3c02d401b801e15bc0058005003615341bf8027003a00d4359802f0072333c591814514b200940e7402f803a) (q (ReplayFast.packedGroup 6 0x161403a86df052502ce0498077019623a401283a9044a0224067833f067a000c05982d306221f347e780b88197089404980770016032c04480cd048a033e049807702fa06144d48024819b007419f8009057e009a065c23701930cfc0058009006a0dec4298025012601dc1d583c703f21f7204fc035012601dc06793b3072a075404f8010817300d463d8835002102ce004800d0109024e19b8084811714341fe403f811600fa019c093016600cc05c8ea0818f417c83040c58aaa473c93a402d898200b2030c57f00c1030e55f8a83034a2962060c0c11cea3bc41208eec8183030473682431cd503061278248817302cc2078eac8167024c0198425081a3a8a019c429084e00ca049c0931f5e10ac20a8fb081630cc400140ad8a564842023cc45182632d461f40438b9e443201cc33d000500d60028034803f010c51a801f0e96007c0218a350ab200e448589ea808702c401c89eb003e02cc3ef8fcf0172000c63d8a2d0182277c0568a31008e010c15c40ad8162288c00f803913d6160c05987df1f9e02e40018c7b145a03044ef80ad146e0b4450c83bb04224fd2060c01f01661f7c7e780b9000631ec51685550f221f7443e803913d6160c68489c914624aa450c80ad113628da059c0b114460dec00f80b3146e1b8482c8a18816702c42ea8a2281630cfc4e4403993920cfc01c409b8ab6003c04d4039803e00e451a874b003e00e451a8559018202c451b8157143232d404d40398072277c0598a228073288c4e480c105c21e5401c8a048163030400f8581016228c43a284c7076e1b7c4cb82b513be0d8406280c3146a401c5168555095e46449ad8c24816302c451140c5940a288c15d8a0c8163272400789df003e160406086e10e8a286418a913f0d8a28b439c805106a6283494480b10e0e28d2061c01f0e821a12059c0b30183000c05cc33d139102ce05c801f200e28b40598a370b0246ac50c854301821f7c28c842c8173007c05c8745146d02e600f8751016628b4803800314464fd41c78b6907b21f7414c8a0c8167007c0408a31219a055c50c40ad8e8a49d2053d35b0301028e3a586b325f2169c230927c813f051412d409ba4f228c2046cb7f16e22dec8038ad280f7071429c853f038e008c13e80730a0901e60e992f3085a003c101808480bb00341a0403f836e106a018c43d00820fb2017cf6f005e3ddc128824d1d0e3cdc01f80a30f6e191490d8f8500023c5479284ed0986023482988171eba42dc2098832805f3dbc6c08c971efe00bc7438d131e6e09d489c87b70dfe191479280011f0a3c5427684c3042a41a4046402f992e3dfc7b7824b0cf23cdc7a785f10fe210842f1809b1e2900b620f901d0fcd000e0168003181a156401785c3166d000e545802f166e00c450980791802000c604885305862f3a001c02d005e2cdc0188a13006e2bc402e81bd0006301c2a792a917f21c1c27384ab0e8a303c2ba86cd11360004440888323961f4c0cc876b12be3dba03cc07900bb00b40178b89166d00de101804a800700bc59b802d000646c2018c02d00ba00be01b8c01005e01ec545803d006100be016802f27de3022017c09f142600dc6008e21014e303c01b8c01005e2bc47e580f0814f027c509802d0b0202b47fe879d0ed61e7c3b6802d0b02128460280e3014e199469b83bd0d8a14945fc40ad813e284c01b8e211801029e3cf876d0359027e959802c806f00b401b8b971425001600285c4813700143be4099800a1faa046c0050a2d02260028c5c810b001455d4077800a309a01bc005181600dc6078749123500de002802f15e2302c1d88a8b010a302404485550006168c2d385331a8e1e6c3c88077028a13740468ba5250e00da046c005181633ec6068461136d02260468089179d02361608b748113301c0178af100f215441d89287174a3b649984085800a302c2bf807927d901de0028c0b0d5230343a78685174a0e0c0e6402f951601dc60480051816003c01792b280ef0014605855b0afe168c2d28076806f0ccc01b8bce81030ec42be851911021e6c45481e50d8a080203dcc0100f600c60188a1280f7001460580638afe4b7201ec02f00f20212017c00518161d4403b40038006020422d80768007001425d8c0b1292284c0178b37007a10b42bb800f15e201e460083a306f21d2c3a28c0d00c6303c2a9846b00061e8436586c71fb205c49834079800a1d44605403d800a00bc59b8c0b0aaa12ec4a4857f095e00f4600874f0e92116c6068c0f15e201e42a9857d07621904487879b0f1e1b8c0f2403d800a12bc605857f005e2cdc509855509760e8c01e8af106f21d2c3a28c0d181e154c2be807a805f00bc0448294805f0014605842d001e2bc40178751180100be0448295005d02260028c0b0aaa2e1a017c005085a284c1bc8c0b25522fe43a58745181a303c2a9802f0d220b0c0ed805b179d02060028c0b0aaa02042728b36810b00346004081800a302c3a88005181615542bd84bb15e2300400683a306f215fc46e84af0e8a3034607855300f7000c487878f1a1101de03d883500ed01ee0028c0b0096284a03bc00518161d2c6068c070a9e1d146078c0100ee15fc2cd8c0900f621c49cd80d10cfd01ee43e889b032101de00292dd1815012e2ad8fdd009501d6374901480cf15fc1b740618ab2) (ReplayFast.packedGroup 6 0x43ec037803b08c6119c035866f0cda1604155845904ba155c02886f900da0154038827f0de6013a038cc77050e08642fa406d8016042403d842d16f22c9c0c280351a8501ae938802880d30cfc0058009009600ec2338497002a042487d90e7002e01cc081825d00de01c406f80b5040a212c1e0805300b649847f8405b821200fc21685090d8a2df45c98ad5172211ac5934053859601f45a18345188900ee004803b0b4d00fe5c98b79219a2c9a01dc0150016042401890e700e61c040164031807637ca00ac009067e012c005810900b600ec00a809d00d6023401880531e0500c6036808900d204240298ed11df602142758ef5085a00fc018408981120244782809f1dfd024603c80b91df502267818efd01663c1a035c10900760274036806b08c600dc046825d0562422c1e0927101223bdc77e80891e0d02460488ef301923bfa048c08501723be202dc05b067e002c046c08d01c62d0a046c2cb01c62c9a041ce7f010a39f202dc009067e011e734811b006e011c7818025017a01fc77a8efb04d63c12023c46300ae3bdc06580931e0e011c77e4057804a02f403f8ef31df2011e40f86f90562013493840399d06045475e400b80160cfc01bc109046a00e2005c00912860efc2c1934300b64aa401b8109067e08b4216836f016e002c0238b6700be00ec02b806580ca0b2c1638bb280cb06745be4057a01a20ec14440478df20004023804d0db62e4a026c74500a1011e03e804680170cfc05f800b067a01342ab83eb25da010402b80c70c31015e0468b9300060b445bc4047806a39fa020cc3905962e2a01fc57f033d00f62bf90708037465c406812e801f003c1d8857d01a61294180812d03cd003e5cb8aa2801b0cfc005c009036e06e402b800b233602440668df28017015c005800f001206dc19b833d001a010400d83ed0aae16fc2dd92ed07fa00fc376804680370cf419b800b001e00240db81b90b32465c01e8b570dee02ba006c0090372003427086fd0189003602b800d017e0cf4005800f001206dc0dc80650106169c40d8b4b00ce1bcc1398097085a006c5a040978b9e49e2041c6fd1696019e222830a80cb015c00680bf067a003c273806480af025c0db800900ce10b400681b900ae1bdc5ab8435194600240dc800d00ae1bf40db809700ce10b437b8b570862138419b881f00021d14005833d01063c447b88f4b042e13145924083888a13b459c8b35053a2d3202bc5a71efa3dd478d843b01323d52006c009001a10fc8e6400d8016003c00481b703720cdc19e87010df2015c2d185cf04e22d5c21680910019015e2c1857f27b6011e5ab803d885a003602e8b40801700240dc800d00161bfc01887010329002e0db809b0016465c0048057007a10b40238b5680af026c00680410012118401e940101aa118c22a8533019e0a2402b87930432020a067c9bd019d035604d800b232e00240db842d0aae2d5c37b85a2801b0354005800f036e06e413886ff09c20cf437c8b57085a003461b8b0518de2ffa06ac00b0136465c05f40cf94ce42d45b040bf817e3d6c7b680851e99002e0db8009007e06e42cc84e70136077c1fe91f10b76142c01e8fef0016038c00f40bf817e02e40648f46817f3d640448f4a815f1bcc0ca40ad9dc23b740428eda8137025c04d842d001e02b40578b1f219a04a2057c0af012e007c2438dda815f025c04d80ad085a311486680ae815b0d1c004409b801206dc033c0670afe00fc47184350159019e2bf85a70b4610d476940478dee169a01fc57f0a0a14ac9749278807b002425285a725ba15fc2c0800f066e0cf402e80470079003e00481b70372012c801803b007e003c04d842d00ce4914974403f8372156c7e083552006049405f80ad007d00e65be8039003d03360dc81b7001202442c181f3077e46e48cd40918b0607cc1ae919b0122048c21c80ad0285009621080248197108c01240c9883e009203ec07d0049031e2888024817b105401240b988260092059c40f0049027e20680248127102c012408988120092042c407004901fe215802480f31094012400d878a003201bc109006d012e084804a806317bc0184077a5ca002202ac055034101d62d3800880af155c144940308ed012602b807914b2038c0248135232a034432e83690859015e8ca80d1003d014e24d802480934c2c55f40458aae002201cc2cb05822f7a002c74b000900d61f8802480670efc82f80c707f244448a1402d888e00cc012402988ca0096012833f155500966188009261a314c0128ff31709009600484a5004a314498b8008804b2aac0048025189a0f140138b47219a306403f83310019009e64d8008804b002402b910f161a312c8038038804302b4004401d8b420022008c57f0011002e7708edb1dc606e40168eca801302140048049003d00260498077067a000c16980350012014c01480752526004406682770562002c01280df07820ea41578253004204dc044400980724bcc013801d013e002415d80448053024c03b833d00060b4c01a833f00120dec066800b11d200942bd802700a6003480383dd265200440be84af0051009e013833f001217e416280448017024c03b800b0192022406790ee80eb01d40598237011102ce03a8093004e032c4268025003a01dc19e80bd000501d606580930166)))) (q (q (ReplayFast.packedGroup 5 0x10b406f80090096002c00b933701520d1c06e84d1003100560058109002a02a400b401980160064004804b007e0b2c6098c4518862c1c0c281e10d9a1e6c1a78f28802b38dc07f40078012001c0198065006e097400a8341071e487c142846105fe0bf427080670081001e01c8015000e042401990c5034e023424b806509a200dc01280b501b6118c873807300521be4026805300b500e6003808d004a011c730400780ca00dc12e80150b0600ec07c80fb00720364003403b877e47940fb4039806e019400a80f901f6001c01b80ed006601941df85830aae11642338c77027d00ce032803704ba155c01280151f7600e40e180f9077e03ec019800701b20d041c782070bf600ec0164007800e0d0201dd271253a403201cc01502124b0c886842d007e00c61658aa2804b042400a80a080332d0c1658b26802f002c19f801700ca00dc00c8b7d16f22c9c5c8830123c1005e0058009067e012c00a84a10596019401b8b43182647843cd8019160e005c621401984ba498c330921e802f3f3c3c8803700ca00242a983870eee1aa408c81451346010494b8003243e194438d84c3001a088200ac019002e005400581091fde429200cc01516b6005e018800b00120cfc02580150032005c01d8065045e18fc30d80390106045401280bd1d8900ee084808d006e006401d90c5266e00e4032803704ba010401e804f004a130425f8e771d5e05e41818fe8809f3a6c08a8ec6807b01fc0648e7c807739cc02b8e6f019239d2018c00b067e005400c81091fde00dc046808b0159006600c806508c20a2200cc9bd0f26118490f8036802f006400a804f002e00f40878030802f005c027805f017d00c6739803d017a045475a4017809e00640048555002a0cfc025800b00ca00dc158825d00620ab434283530782005c1428051056e00ea028c33f021212bc216853b0012155400a804b001611e40328661002e00fa01ece73007a043473880851cdd013e00c801500120cfc01b881f0aaa09e41fc850d056215fc25780a7252900f67318e65010a399a00cc009067e0194967833f00ca0054004804b0016042499b80170076059c00c8289244a072a00cc065006e097413c81090cbe115c95d828506b600f42168019007d00ee032803704ba042405591bf0cbe196429984af0962021c216803f078219bc7779086802f0b2c5a18b071826310c8f08553070e1e6c3c88fcf039e0514055936309c10056084801500164cdc0848015016a002419f800b21ce01cc01d849708c601a40188017059601f45a1811d182500c684180be802f00540058109001200c4873801700e6040c034833f0096) (ReplayFast.packedGroup 4 0x5e0098aa314b20c04965401580262a8c004806109a212940854001801200542508a5900262a8c00c83470b4e1d2c0618abd06f600048bd8c9e8003002400a84a100322adc52c801700021b14654848b090638742758f6280032d5c000817d09d238742408f62802f005400c80090942169c3a58abd00262a8c52c8f5702ee183a00acab714b2004c5518009006a006400b8ab101462af48668a97002a3d640eb860e802f2adc01a8a590956031c27f8a971eb2005600c8729101a431c8c992a107f608c4061401380121d4400c80090092292c00b8a592566007c00992cb14f21e6c05d87910eee005455e401797120022009c557002e49e4216800b250e041408180e5066a06ac772913d0e62004a005c00b003d006655f8017a61a002200ac00914d6005455184d1058a29e200ac74b0b4e1d2c17d86ff0de629ac8ee807709a2087425084a501421d2c95c83ff066a00ac2b1877b1652168c1d981ab012a039408180c10c5200bc4568029002a13b42798efc802b1d9c767400b806229aa003c0250032005400580070212005c86280330152023c03982128067002c08480328033009400c4015804a006400a800b021201bc019d0e7002d00a67808f0909d63b5200ac015004b00242508006802b005400cc00d1f7500560848007002a)) (q (ReplayFast.packedGroup 3 0xcfc621801519c6000a00ac33f16f9004600780130016003400b812f005a01cc0108075014a1bf48b2400f8022003c8cb800b00260054008800f232e3d6400580131eda02cc7b1401180260114008801900590046009801d0022006a00cc70100e9005e02c80a9025d000e0018b0704be30e2004c0430011005600a8f5700f23d6a00ac09f01723d92009c4a50011003e03180088017002425291cc8003004c005802700120004594800f14b2000400c801300162af4004857f094a00541eb8a4a802b00240408ab1200e02c2007ca5900020064004857f00262a8c54b8015157a005c00f84a507ae003c525811114f1) (q (ReplayFast.packedGroup 1 0x4bc03a8017001600b418f80730046034419e83370dee000c02e818d0011000e009800d00160cf4007812f005a01cc19b816900ea001402c801101a2) (ReplayFast.packedGroup 0 0x2000c19f8337000e007a001c001067e004c006800f00b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31785 : (runProg 6 (evenMask 217) (s31785,get4 s31785 0) p31785).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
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
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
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
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 57] [60] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 54] [12] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  intro h12 h16 h24 h39 h56 h64 h80 h84 h92 h102 h103 h108 h120 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u38 := (R u102 Z1924 102)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s31785 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4800,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z5604 u56 56) u120 120),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2575,Z6572,Z2575,Z2575⟩⟩,⟨⟨(R Z163 u12 12),Z3882,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1139,(R Z4972 u12 12),Z1139,Z1139⟩,⟨(R u39 Z1983 39),Z5976,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u49 Z2902 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z349 u103 103),Z4247,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u92 Z1349 92),Z5138,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2235,Z6148,Z2235,Z2235⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7143,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z528,Z4584,Z528,Z528⟩,⟨(R u29 Z1507 29),(R Z5375 u84 84),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2411 109),(R (R Z6334 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3375,(R (R Z7481 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z933 u84 84),Z4852,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1833,(R (R Z5694 u56 56) u120 120),Z1833,Z1833⟩,⟨(R u113 Z2613 113),Z6606,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4011,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1187,(R Z5006 u12 12),Z1187,Z1187⟩,⟨(R u102 Z2067 102),Z6018,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R Z2970 u60 60),(R Z6849 u108 108),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z383,Z4331,Z383,Z383⟩,⟨(R u92 Z1394 92),Z5192,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2299 45),Z6198,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3206,(R (R Z7299 u16 16) u80 80),Z3206,Z3206⟩⟩,⟨⟨Z555,Z4691,Z555,Z555⟩,⟨(R u29 Z1555 29),Z5436,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6368,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,⟨Z3465,(R Z7622 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z992,(R Z4908 u12 12),Z992,Z992⟩,⟨(R Z1865 u108 108),(R (R Z5743 u56 56) u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2682 49),(R (R Z6649 u64 64) u108 108),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z276,(R Z4083 u12 12),Z276,Z276⟩,⟨(R u24 Z1207 24),(R Z5056 u12 12),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2151,Z6064,Z2151,Z2151⟩,⟨Z2992,(R (R Z6944 u16 16) u80 80),Z2992,Z2992⟩⟩,⟨⟨(R u65 Z452 65),Z4447,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 (R Z1460 u84 84) 92),Z5262,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u109 Z2325 109),Z6256,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3293,(R (R Z7417 u16 16) u80 80),Z3293,Z3293⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4739 u12 12),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1594 93),Z5492,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2509 113),Z6416,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3850,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1077 93),(R (R Z4941 u12 12) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u102 Z1962 102),(R (R Z5859 u56 56) u120 120),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u102 Z2780 102),(R (R Z6716 u16 16) u80 80),(R u102 Z2780 102),(R u102 Z2780 102)⟩⟩,⟨⟨Z308,(R (R Z4175 u56 56) u120 120),Z308,Z308⟩,⟨Z1307,Z5101,Z1307,Z1307⟩,⟨(R Z2186 u108 108),Z6102,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z3032 124),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z497,Z4515,Z497,Z497⟩,⟨(R u93 Z1491 93),(R (R (R Z5323 u56 56) u84 84) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3325,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R Z745 u16 16),Z4766,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1736,Z5540,Z1736,Z1736⟩,⟨(R u49 Z2527 49),Z6536,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3708,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z883,Z4815,Z883,Z883⟩,⟨Z1821,(R (R Z5639 u56 56) u120 120),Z1821,Z1821⟩,⟨(R u49 Z2579 49),Z6580,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z167 u12 12),Z3886,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1144 u88 88),(R Z4981 u12 12),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1993 39),Z5992,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2933 113),(R (R Z6791 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z353,(R Z4256 u84 84),Z353,Z353⟩,⟨Z1374,Z5146,Z1374,Z1374⟩,⟨(R Z2239 u108 108),Z6156,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7156 u108 108),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z539,Z4655,Z539,Z539⟩,⟨(R u93 Z1528 93),(R Z5381 u84 84),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2424 109),(R (R Z6340 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3417,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3739,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z957,(R (R Z4864 u56 56) u120 120),Z957,Z957⟩,⟨Z1837,(R (R Z5703 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u113 Z2617 113),Z6616,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4034 u56 56) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1193,(R Z5014 u12 12),Z1193,Z1193⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z6026 u64 64),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u124 Z2976 124),Z6857,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4354 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1406,Z5212,Z1406,Z1406⟩,⟨(R u109 Z2313 109),(R Z6208 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3211,Z7375,Z3211,Z3211⟩⟩,⟨⟨Z560,(R (R Z4696 u56 56) u120 120),Z560,Z560⟩,⟨(R u29 Z1565 29),Z5442,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6380,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,⟨Z3491,(R Z7747 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z999,(R Z4915 u12 12),Z999,Z999⟩,⟨(R Z1870 u108 108),Z5768,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),Z6656,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z284,(R (R (R Z4108 u12 12) u56 56) u120 120),Z284,Z284⟩,⟨(R u24 Z1215 24),Z5066,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2158,(R Z6074 u108 108),Z2158,Z2158⟩,⟨Z3012,(R Z7009 u108 108),Z3012,Z3012⟩⟩,⟨⟨Z476,(R (R Z4453 u56 56) u120 120),Z476,Z476⟩,⟨(R u29 Z1473 29),Z5276,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R Z6266 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3300,(R (R Z7445 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z671,(R (R (R Z4747 u12 12) u56 56) u120 120),Z671,Z671⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z5499 u56 56) u120 120),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),(R Z6424 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3857,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1095,(R (R Z4947 u12 12) u84 84),Z1095,Z1095⟩,⟨(R u102 Z1967 102),Z5874,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u39 Z2804 39),(R (R Z6733 u16 16) u80 80),(R u39 Z2804 39),(R u39 Z2804 39)⟩⟩,⟨⟨(R u39 Z318 39),Z4188,(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R Z1328 u28 28),Z5109,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2197,Z6114,Z2197,Z2197⟩,⟨Z3042,(R (R (R Z7081 u16 16) u64 64) u80 80),Z3042,Z3042⟩⟩,⟨⟨Z502,Z4535,Z502,Z502⟩,⟨(R u93 Z1495 93),(R Z5330 u84 84),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R (R Z6313 u16 16) u80 80),Z2382,Z2382⟩,⟨Z3331,(R (R Z7466 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z750,Z4777,Z750,Z750⟩,⟨(R u102 Z1755 102),Z5566,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u49 Z2531 49),(R Z6544 u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z906,Z4827,Z906,Z906⟩,⟨Z1825,Z5656,Z1825,Z1825⟩,⟨(R u49 Z2589 49),Z6588,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z178,Z3983,Z178,Z178⟩,⟨Z1148,(R Z4991 u12 12),Z1148,Z1148⟩,⟨(R u39 Z2000 39),Z6000,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨Z2946,Z6812,Z2946,Z2946⟩⟩,⟨⟨Z360,(R Z4291 u84 84),Z360,Z360⟩,⟨(R Z1381 u28 28),Z5176,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2244,(R (R Z6174 u16 16) u80 80),Z2244,Z2244⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z544,Z4667,Z544,Z544⟩,⟨(R u93 Z1532 93),(R (R (R Z5413 u56 56) u84 84) u120 120),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R Z2457 u16 16),(R (R Z6344 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3452,Z7498,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3759,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z979,(R (R Z4890 u56 56) u120 120),Z979,Z979⟩,⟨Z1848,(R (R Z5713 u56 56) u120 120),Z1848,Z1848⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6632 u108 108),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4047,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1197 u88 88),(R (R (R Z5038 u12 12) u56 56) u120 120),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2115 109),Z6038,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u124 Z2983 124),(R Z6873 u64 64),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4379,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5231 u56 56) u120 120),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u109 Z2317 109),Z6218,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R (R (R Z7404 u16 16) u80 80) u108 108),Z3237,Z3237⟩⟩,⟨⟨Z564,(R (R Z4719 u56 56) u120 120),Z564,Z564⟩,⟨(R u29 Z1569 29),Z5457,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2496 49),Z6388,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3500,Z7770,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨(R u24 Z1008 24),(R Z4923 u12 12),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u102 Z1905 102) 109),(R (R Z5784 u56 56) u120 120),(R u109 (R u102 Z1905 102) 109),(R u109 (R u102 Z1905 102) 109)⟩,⟨Z2734,Z6666,Z2734,Z2734⟩⟩,⟨⟨(R u102 Z288 102),(R Z4126 u84 84),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1254,(R Z5074 u84 84),Z1254,Z1254⟩,⟨Z2162,Z6082,Z2162,Z2162⟩,⟨(R Z3021 u60 60),Z7060,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z484,Z4475,Z484,Z484⟩,⟨(R u29 Z1483 29),(R (R Z5303 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2336 45),Z6276,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u124 Z3309 124),(R (R Z7450 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4753,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5525,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),Z6432,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1106 24),(R Z4954 u12 12),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u102 Z1971 102),Z5958,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6739,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z329,Z4207,Z329,Z329⟩,⟨(R u92 Z1335 92),(R (R Z5123 u56 56) u120 120),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2206,Z6130,Z2206,Z2206⟩,⟨(R u124 Z3080 124),Z7101,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z506,Z4547,Z506,Z506⟩,⟨(R u93 Z1499 93),(R Z5341 u84 84),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2386 45),(R (R Z6320 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3339,(R (R (R Z7471 u16 16) u80 80) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R Z772 u80 80),(R Z4784 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u39 Z1770 39),Z5576,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2552 113),Z6552,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3726,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z927,(R (R Z4845 u56 56) u120 120),Z927,Z927⟩,⟨Z1829,(R (R Z5668 u56 56) u120 120),Z1829,Z1829⟩,⟨(R u113 Z2603 113),Z6596,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3994,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u24 Z1158 24),(R Z5000 u12 12),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u39 Z2035 39),Z6008,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2965,(R Z6841 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u24 Z369 24),Z4314,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1385 u28 28),Z5182,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6182,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z3182 u64 64),(R (R Z7200 u16 16) u80 80),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z548,(R (R Z4679 u56 56) u120 120),Z548,Z548⟩,⟨(R u93 Z1536 93),(R (R Z5427 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6352,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3460,Z7554,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3765,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z985 u84 84),Z4903,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1856,(R (R Z5734 u56 56) u120 120),Z1856,Z1856⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6640 u108 108),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z255,(R Z4071 u12 12),Z255,Z255⟩,⟨(R u24 Z1202 24),(R Z5046 u12 12),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2133,Z6048,Z2133,Z2133⟩,⟨(R u124 Z2988 124),(R (R Z6932 u16 16) u80 80),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4424,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1451 92),Z5251,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u109 Z2321 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3260,(R (R Z7409 u16 16) u80 80),Z3260,Z3260⟩⟩,⟨⟨(R u92 Z605 92),(R Z4734 u12 12),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u93 Z1590 93),(R (R Z5469 u56 56) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2505 49),(R Z6398 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3521,(R Z7786 u64 64),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3830,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1051 29),(R (R (R Z4933 u12 12) u56 56) u120 120),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u102 Z1954 102),(R (R Z5849 u56 56) u120 120),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u102 Z2770 102),Z6680,(R u102 Z2770 102),(R u102 Z2770 102)⟩⟩,⟨⟨(R u102 Z292 102),Z4163,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1287 93),Z5089,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2182,Z6090,Z2182,Z2182⟩,⟨(R u124 Z3026 124),(R (R Z7069 u16 16) u80 80),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z491,(R (R Z4500 u56 56) u120 120),Z491,Z491⟩,⟨(R u93 Z1487 93),(R Z5315 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),Z6288,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3319,(R (R (R Z7454 u16 16) u80 80) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R Z720 u80 80),Z4757,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5532,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z6444,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3878,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1114,(R (R (R Z4962 u12 12) u56 56) u120 120),Z1114,Z1114⟩,⟨(R u102 Z1975 102),Z5968,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R Z6779 u16 16) u80 80),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z340,Z4231,Z340,Z340⟩,⟨(R u92 Z1344 92),Z5131,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2212,Z6140,Z2212,Z2212⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7131,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z510,(R (R Z4574 u56 56) u120 120),Z510,Z510⟩,⟨(R u29 Z1503 29),(R (R (R Z5359 u56 56) u84 84) u120 120),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3357,(R (R Z7476 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4789 u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1812 u103 103),(R (R Z5594 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2556 113),Z6560,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3703,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4802,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,Z5607,Z1818,Z1818⟩,⟨(R u49 Z2576 49),(R Z6574 u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z164,Z3883,Z164,Z164⟩,⟨Z1140,(R (R (R Z4975 u12 12) u56 56) u120 120),Z1140,Z1140⟩,⟨(R u39 Z1984 39),Z5978,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2907 49),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R Z350 u103 103),Z4251,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1353,Z5141,Z1353,Z1353⟩,⟨(R Z2236 u108 108),Z6150,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u124 (R Z3099 u108 108) 124),(R Z7145 u108 108),(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨Z529,Z4587,Z529,Z529⟩,⟨(R u29 Z1508 29),(R Z5376 u84 84),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2412 109),(R (R Z6336 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3382,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z934,(R (R Z4855 u56 56) u120 120),Z934,Z934⟩,⟨Z1834,Z5696,Z1834,Z1834⟩,⟨(R u113 Z2614 113),Z6608,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4012,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1190,(R (R (R Z5008 u12 12) u56 56) u120 120),Z1190,Z1190⟩,⟨(R u102 Z2069 102),Z6020,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R Z2972 u60 60),Z6850,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z386,Z4343,Z386,Z386⟩,⟨(R u92 Z1395 92),(R Z5198 u84 84),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u45 Z2301 45),Z6200,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3207,(R (R (R Z7300 u16 16) u80 80) u108 108),Z3207,Z3207⟩⟩,⟨⟨Z556,Z4692,Z556,Z556⟩,⟨(R u29 Z1556 29),Z5437,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R Z6374 u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,⟨Z3467,(R Z7734 u108 108),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z993,(R Z4909 u12 12),Z993,Z993⟩,⟨(R Z1866 u108 108),(R (R Z5748 u56 56) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2687 49),(R (R Z6650 u64 64) u108 108),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4095 u12 12),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u24 Z1209 24),(R Z5057 u84 84),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2152,Z6066,Z2152,Z2152⟩,⟨Z2997,(R (R (R Z6945 u16 16) u64 64) u80 80),Z2997,Z2997⟩⟩,⟨⟨Z455,Z4448,Z455,Z455⟩,⟨(R u29 Z1468 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2326 109),Z6258,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3294,(R (R Z7421 u16 16) u80 80),Z3294,Z3294⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4740 u12 12),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1595 93),Z5493,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2510 113),Z6418,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3852,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1082 93),(R (R Z4942 u12 12) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u102 Z1963 102),(R (R Z5864 u56 56) u120 120),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2782 u120 120),Z6721,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4176 u56 56) u120 120),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1315,Z5103,Z1315,Z1315⟩,⟨Z2187,Z6106,Z2187,Z2187⟩,⟨(R u124 Z3033 124),(R (R Z7076 u16 16) u80 80),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z498,Z4525,Z498,Z498⟩,⟨(R u93 Z1492 93),(R Z5326 u84 84),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6309 u16 16) u80 80),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨Z3326,(R (R (R Z7461 u16 16) u80 80) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z746 u16 16),Z4767,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1749 102),Z5541,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨(R u49 Z2528 49),Z6538,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3710,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z894,Z4816,Z894,Z894⟩,⟨Z1822,(R (R Z5643 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u49 Z2586 49),Z6582,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z172,(R (R Z3958 u56 56) u120 120),Z172,Z172⟩,⟨(R Z1145 u88 88),(R (R (R Z4987 u12 12) u56 56) u120 120),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1996 39),Z5994,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R u113 Z2934 113),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z354,(R Z4258 u84 84),Z354,Z354⟩,⟨Z1376,Z5147,Z1376,Z1376⟩,⟨(R Z2240 u108 108),Z6158,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R Z7192 u16 16) u80 80),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z541,Z4656,Z541,Z541⟩,⟨(R u93 Z1529 93),(R (R (R Z5399 u56 56) u84 84) u120 120),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2433 u103 103),(R (R Z6341 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3427,(R (R Z7486 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z959,Z4867,Z959,Z959⟩,⟨Z1838,(R (R Z5704 u56 56) u120 120),Z1838,Z1838⟩,⟨Z2626,Z6620,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4035 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1194,(R (R (R Z5017 u12 12) u56 56) u120 120),Z1194,Z1194⟩,⟨(R u45 Z2084 45),Z6030,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2978,(R Z6862 u64 64),Z2978,Z2978⟩⟩,⟨⟨(R Z402 u88 88),(R (R Z4356 u56 56) u120 120),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1412,(R (R Z5218 u56 56) u120 120),Z1412,Z1412⟩,⟨(R u109 Z2314 109),Z6210,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3232 u64 64),(R (R Z7398 u16 16) u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z561,Z4703,Z561,Z561⟩,⟨(R u29 Z1566 29),Z5447,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2490 49),Z6382,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3495,(R Z7748 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u24 Z1001 24),(R (R (R Z4917 u12 12) u56 56) u120 120),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1871,(R (R Z5770 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z6658,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z285,(R Z4115 u12 12),Z285,Z285⟩,⟨(R u24 Z1218 24),(R (R Z5069 u56 56) u120 120),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2159,(R Z6076 u108 108),Z2159,Z2159⟩,⟨Z3016,(R (R Z7038 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z478,(R (R Z4455 u56 56) u120 120),Z478,Z478⟩,⟨(R u29 Z1475 29),(R (R Z5294 u56 56) u120 120),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2332 45),(R Z6268 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u124 Z3302 124),(R (R (R Z7446 u16 16) u80 80) u108 108),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z689,(R Z4749 u12 12),Z689,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5504 u56 56) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),Z6426,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1096 24),(R (R (R (R Z4948 u12 12) u56 56) u84 84) u120 120),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u102 Z1968 102),Z5938,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u39 Z2807 39),Z6734,(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨(R u39 Z320 39),(R Z4191 u84 84),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1329 u28 28),(R (R Z5111 u56 56) u120 120),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2198,Z6116,Z2198,Z2198⟩,⟨Z3044,Z7082,Z3044,Z3044⟩⟩,⟨⟨Z503,(R (R Z4537 u56 56) u120 120),Z503,Z503⟩,⟨(R u93 Z1496 93),(R Z5333 u84 84),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3333,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z767,(R (R Z4780 u56 56) u120 120),Z767,Z767⟩,⟨(R u102 Z1756 102),(R (R Z5568 u56 56) u120 120),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u49 Z2532 49),Z6546,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3719,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z907,(R (R Z4834 u56 56) u120 120),Z907,Z907⟩,⟨Z1826,(R (R Z5659 u56 56) u120 120),Z1826,Z1826⟩,⟨(R u49 Z2590 49),Z6590,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z180,Z3984,Z180,Z180⟩,⟨(R u24 Z1149 24),(R Z4995 u12 12),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨(R u39 Z2001 39),(R Z6002 u108 108),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2952,Z6815,Z2952,Z2952⟩⟩,⟨⟨(R u24 Z363 24),(R (R (R Z4298 u56 56) u84 84) u120 120),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1382 u28 28),Z5177,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2247,(R (R Z6176 u16 16) u80 80),Z2247,Z2247⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7196 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z545,Z4668,Z545,Z545⟩,⟨(R u93 Z1533 93),(R (R (R Z5414 u56 56) u84 84) u120 120),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6347 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3454,(R Z7500 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3762,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z981,(R (R Z4894 u56 56) u120 120),Z981,Z981⟩,⟨Z1850,Z5715,Z1850,Z1850⟩,⟨(R Z2651 u56 56),(R Z6636 u108 108),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z244,(R Z4051 u12 12),Z244,Z244⟩,⟨(R Z1198 u88 88),(R Z5040 u12 12),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2116 109),(R (R Z6042 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u124 Z2984 124),(R (R Z6886 u16 16) u80 80),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z406,Z4382,Z406,Z406⟩,⟨(R u92 Z1445 92),Z5236,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 Z2318 109),Z6220,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3242,(R (R Z7405 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z593,(R (R Z4720 u56 56) u120 120),Z593,Z593⟩,⟨(R u93 Z1581 93),(R (R Z5460 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2497 49),Z6392,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3501,(R Z7775 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3814,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1042,(R Z4925 u12 12),Z1042,Z1042⟩,⟨(R u109 (R u102 Z1906 102) 109),(R (R Z5785 u56 56) u120 120),(R u109 (R u102 Z1906 102) 109),(R u109 (R u102 Z1906 102) 109)⟩,⟨(R (R Z2757 u38 38) u56 56),Z6668,(R (R Z2757 u38 38) u56 56),(R (R Z2757 u38 38) u56 56)⟩⟩,⟨⟨(R u102 Z289 102),Z4144,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u29 Z1255 29),(R Z5077 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2170,Z6084,Z2170,Z2170⟩,⟨(R Z3022 u60 60),(R Z7061 u108 108),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z486,Z4488,Z486,Z486⟩,⟨(R u93 Z1484 93),(R (R Z5308 u56 56) u120 120),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),Z6278,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3314 u120 120),(R (R Z7451 u16 16) u80 80),(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩,⟨⟨Z714,Z4754,Z714,Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5526,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2518 113),Z6434,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 Z1107 24),(R Z4955 u12 12),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u102 Z1972 102),Z5960,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R Z2835 u120 120),(R Z6741 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z331,Z4211,Z331,Z331⟩,⟨(R u92 Z1336 92),Z5125,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2209,Z6134,Z2209,Z2209⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7128,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨Z507,Z4551,Z507,Z507⟩,⟨Z1500,(R Z5342 u84 84),Z1500,Z1500⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3351,(R (R (R Z7472 u16 16) u80 80) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z773 u80 80),(R Z4785 u84 84),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1789,(R (R Z5577 u56 56) u120 120),Z1789,Z1789⟩,⟨(R u113 Z2553 113),Z6554,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3729,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z930 u84 84),Z4847,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1830,(R (R Z5689 u56 56) u120 120),Z1830,Z1830⟩,⟨(R u113 Z2604 113),(R Z6600 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z189,Z3996,Z189,Z189⟩,⟨Z1167,(R Z5001 u12 12),Z1167,Z1167⟩,⟨(R u39 Z2037 39),Z6012,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R Z2967 u60 60),Z6842,(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨(R u24 Z372 24),Z4315,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1386,(R (R Z5183 u56 56) u120 120),Z1386,Z1386⟩,⟨(R (R Z2268 u12 12) u60 60),Z6184,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨Z3183,(R (R (R Z7201 u16 16) u64 64) u80 80),Z3183,Z3183⟩⟩,⟨⟨Z550,(R (R Z4680 u56 56) u120 120),Z550,Z550⟩,⟨Z1552,Z5430,Z1552,Z1552⟩,⟨Z2469,Z6362,Z2469,Z2469⟩,⟨Z3462,(R Z7556 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3767,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z986 u84 84),(R (R Z4905 u12 12) u84 84),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1857,Z5736,Z1857,Z1857⟩,⟨(R u124 Z2662 124),(R Z6644 u108 108),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z261,(R Z4075 u12 12),Z261,Z261⟩,⟨(R u24 Z1203 24),(R (R (R Z5047 u12 12) u56 56) u120 120),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2136,Z6050,Z2136,Z2136⟩,⟨Z2989,(R (R Z6938 u16 16) u80 80),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z441 65),Z4427,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u124 (R u92 Z1452 92) 124),(R (R Z5254 u56 56) u120 120),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u109 Z2322 109),Z6238,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3261,(R (R (R Z7410 u16 16) u64 64) u80 80),Z3261,Z3261⟩⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z4735 u12 12) u84 84),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1591 93),Z5472,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2506 113),Z6410,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3540,(R Z7797 u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3843,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1065,(R Z4935 u12 12),Z1065,Z1065⟩,⟨(R u102 Z1956 102),Z5852,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u102 Z2777 102),Z6692,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨(R u102 Z293 102),Z4164,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u93 Z1292 93),Z5090,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2183 u108 108),Z6092,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z3028 124),(R (R Z7072 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z492,Z4507,Z492,Z492⟩,⟨(R u93 Z1488 93),(R Z5316 u84 84),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3320,(R (R Z7455 u16 16) u80 80),Z3320,Z3320⟩⟩,⟨⟨(R Z721 u80 80),Z4758,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1712,Z5535,Z1712,Z1712⟩,⟨(R u49 Z2524 49),(R Z6446 u64 64),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3613⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨Z1127,(R Z4964 u12 12),Z1127,Z1127⟩,⟨(R u102 Z1976 102),(R (R Z5970 u16 16) u80 80),(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2839 u103 103),(R (R Z6780 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z343,Z4235,Z343,Z343⟩,⟨(R u92 Z1345 92),(R (R Z5134 u56 56) u120 120),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2215,(R Z6142 u108 108),Z2215,Z2215⟩,⟨(R u124 Z3089 124),Z7137,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z511,(R (R Z4575 u56 56) u120 120),Z511,Z511⟩,⟨(R u29 Z1504 29),(R Z5366 u84 84),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z6326 u16 16) u80 80),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3359,(R (R Z7477 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4795 u56 56) u84 84) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1813 u103 103),Z5596,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2557 113),Z6562,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3706,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4809 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,(R (R Z5613 u56 56) u120 120),Z1819,Z1819⟩,⟨(R u49 Z2577 49),(R Z6576 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3884,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1142 u88 88),(R Z4978 u12 12),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1987 39),Z5980,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2921 113),(R (R Z6787 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z351 u103 103),Z4252,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1358,Z5142,Z1358,Z1358⟩,⟨(R Z2237 u108 108),Z6152,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3105,Z7146,Z3105,Z3105⟩⟩,⟨⟨Z531,Z4651,Z531,Z531⟩,⟨(R u29 Z1509 29),(R (R (R Z5378 u56 56) u84 84) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2420 109),(R (R Z6338 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3395,(R (R Z7483 u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z35,Z35⟩,⟨Z936,Z4857,Z936,Z936⟩,⟨Z1835,Z5697,Z1835,Z1835⟩,⟨(R u113 Z2615 113),Z6612,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u1 Z195 1),Z4023,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1191,(R Z5010 u12 12),Z1191,Z1191⟩,⟨(R u102 Z2071 102),Z6022,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u124 Z2973 124),(R Z6855 u64 64),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z392,Z4347,Z392,Z392⟩,⟨(R u92 Z1396 92),(R Z5201 u84 84),(R u92 Z1396 92),(R u92 Z1396 92)⟩,⟨(R u45 Z2306 45),Z6202,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3208,(R (R Z7303 u16 16) u80 80),Z3208,Z3208⟩⟩,⟨⟨Z557,(R (R Z4694 u56 56) u120 120),Z557,Z557⟩,⟨(R u29 Z1557 29),(R (R Z5439 u56 56) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2485 u80 80),(R Z6376 u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3488,Z7735,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z995 24),(R Z4910 u12 12),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R Z1868 u108 108),(R (R Z5749 u56 56) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2705,(R (R Z6651 u64 64) u108 108),Z2705,Z2705⟩⟩,⟨⟨(R u102 Z282 102),(R Z4099 u12 12),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u24 Z1212 24),Z5060,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2156,Z6068,Z2156,Z2156⟩,⟨Z2999,Z6992,Z2999,Z2999⟩⟩,⟨⟨Z459,Z4451,Z459,Z459⟩,⟨(R u29 Z1471 29),Z5267,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z6260,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 Z3296 124),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4741 u12 12),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1606,(R (R Z5495 u56 56) u120 120),Z1606,Z1606⟩,⟨(R u113 Z2511 113),Z6420,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3854,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1083 93),(R (R Z4945 u12 12) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u102 Z1964 102),(R (R Z5865 u56 56) u120 120),(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨Z2787,Z6722,Z2787,Z2787⟩⟩,⟨⟨(R u39 Z310 39),Z4184,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1317,Z5104,Z1317,Z1317⟩,⟨(R Z2188 u108 108),(R (R Z6110 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z3035 124),(R (R Z7078 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z500,Z4527,Z500,Z500⟩,⟨(R u93 Z1493 93),(R Z5327 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 (R u102 Z2364 102) 109),(R (R Z6310 u16 16) u80 80),(R u109 (R u102 Z2364 102) 109),(R u109 (R u102 Z2364 102) 109)⟩,⟨Z3327,(R (R Z7462 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z747 u16 16),Z4771,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u102 Z1751 102),(R (R Z5547 u56 56) u120 120),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u49 Z2529 49),Z6540,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z900,(R (R Z4822 u56 56) u120 120),Z900,Z900⟩,⟨Z1823,(R (R Z5648 u56 56) u120 120),Z1823,Z1823⟩,⟨(R u49 Z2587 49),Z6584,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z174,(R Z3975 u12 12),Z174,Z174⟩,⟨Z1146,(R Z4989 u12 12),Z1146,Z1146⟩,⟨(R u39 Z1998 39),Z5996,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u113 Z2939 113),Z6803,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4260 u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1377,(R (R Z5153 u56 56) u120 120),Z1377,Z1377⟩,⟨Z2241,Z6162,Z2241,Z2241⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7193 u16 16) u80 80),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z542,(R (R Z4659 u56 56) u120 120),Z542,Z542⟩,⟨(R u93 Z1530 93),(R (R (R Z5404 u56 56) u84 84) u120 120),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2435,(R (R Z6342 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3430,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z960,(R (R Z4885 u56 56) u120 120),Z960,Z960⟩,⟨Z1845,Z5707,Z1845,Z1845⟩,⟨Z2628,Z6624,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4036 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1195 u88 88),(R Z5020 u12 12),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2107,Z6034,Z2107,Z2107⟩,⟨Z2979,(R Z6863 u108 108),Z2979,Z2979⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4363,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u92 Z1440 92),Z5221,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2315 109),Z6212,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3234 u64 64),(R (R Z7402 u16 16) u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z562,(R (R Z4715 u56 56) u120 120),Z562,Z562⟩,⟨(R u29 Z1567 29),Z5448,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2492 49),Z6384,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3496,(R Z7758 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u24 Z1002 24),(R Z4919 u12 12),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u45 (R u39 Z1885 39) 45),(R (R Z5775 u56 56) u120 120),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2720 113),Z6660,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4119 u12 12),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R u24 Z1224 24) u56 56),Z5072,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2160,Z6078,Z2160,Z2160⟩,⟨Z3018,(R (R Z7053 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z481 u12 12),Z4463,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1476 29),Z5297,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2333 45),Z6270,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u124 Z3303 124),(R (R Z7447 u16 16) u80 80),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩,⟨⟨(R Z692 u16 16),(R Z4750 u12 12),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5505 u56 56) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z6428,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1099 24),(R (R Z4951 u12 12) u84 84),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R u102 Z1969 102),Z5954,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2828,Z6735,Z2828,Z2828⟩⟩,⟨⟨Z321,Z4195,Z321,Z321⟩,⟨(R Z1330 u28 28),Z5113,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2199,Z6118,Z2199,Z2199⟩,⟨Z3051,Z7089,Z3051,Z3051⟩⟩,⟨⟨Z504,(R (R Z4539 u56 56) u120 120),Z504,Z504⟩,⟨(R u93 Z1497 93),(R Z5334 u84 84),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R (R Z6316 u16 16) u80 80),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3335,(R (R (R Z7468 u16 16) u80 80) u108 108),Z3335,Z3335⟩⟩,⟨⟨Z768,Z4782,Z768,Z768⟩,⟨Z1762,Z5571,Z1762,Z1762⟩,⟨(R u113 Z2549 113),Z6548,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3721,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z908,Z4837,Z908,Z908⟩,⟨Z1827,Z5661,Z1827,Z1827⟩,⟨(R u49 Z2591 49),Z6592,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z182,(R Z3986 u84 84),Z182,Z182⟩,⟨(R u24 Z1154 24),(R Z4996 u12 12),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u39 Z2002 39),(R Z6004 u108 108),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨Z2953,(R Z6817 u64 64),Z2953,Z2953⟩⟩,⟨⟨(R u24 Z365 24),(R (R (R Z4300 u56 56) u84 84) u120 120),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1383 u28 28),(R (R Z5179 u56 56) u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2253,Z6178,Z2253,Z2253⟩,⟨Z3158,(R (R Z7198 u16 16) u80 80),Z3158,Z3158⟩⟩,⟨⟨Z546,Z4671,Z546,Z546⟩,⟨(R u93 Z1534 93),Z5420,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3456,Z7533,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3763,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z983 u84 84),(R (R Z4899 u56 56) u120 120),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1851,Z5716,Z1851,Z1851⟩,⟨(R Z2652 u60 60),(R Z6637 u108 108),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z247,(R Z4055 u12 12),Z247,Z247⟩,⟨(R Z1199 u88 88),(R Z5041 u12 12),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2121 109),(R (R Z6044 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u124 Z2985 124),Z6892,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u1 Z408 1),Z4395,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u124 (R u92 Z1446 92) 124),Z5240,(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u109 Z2319 109),Z6224,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3258,(R (R Z7406 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨(R u92 Z594 92),Z4731,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u93 Z1582 93),Z5462,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2498 49),Z6394,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3505,(R Z7776 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3816,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1044 29),(R Z4926 u12 12),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u102 Z1951 102),(R (R Z5839 u56 56) u120 120),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u102 Z2768 102),(R Z6672 u64 64),(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z290,Z4151,Z290,Z290⟩,⟨(R u93 Z1281 93),(R (R (R Z5084 u56 56) u84 84) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2171,Z6086,Z2171,Z2171⟩,⟨(R Z3023 u60 60),Z7066,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z488,(R (R Z4498 u56 56) u120 120),Z488,Z488⟩,⟨(R u93 Z1485 93),(R (R Z5309 u56 56) u120 120),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z6284,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3317,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R Z718 u80 80),Z4755,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5528 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2519 113),Z6436,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 Z1108 24),(R Z4959 u12 12),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u102 Z1973 102),Z5962,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6742,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z332,Z4215,Z332,Z332⟩,⟨(R u92 Z1337 92),Z5127,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2210,Z6136,Z2210,Z2210⟩,⟨(R u124 Z3083 124),Z7129,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z508,Z4564,Z508,Z508⟩,⟨(R u29 Z1501 29),(R (R (R Z5348 u56 56) u84 84) u120 120),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3352,(R (R (R (R Z7473 u16 16) u64 64) u80 80) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R Z774 u80 80),(R Z4787 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1799,(R (R Z5582 u56 56) u120 120),Z1799,Z1799⟩,⟨(R u113 Z2554 113),Z6556,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3730,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z931 u84 84),Z4848,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1831,Z5691,Z1831,Z1831⟩,⟨(R u113 Z2605 113),(R Z6602 u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3999,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1174,(R Z5002 u12 12),Z1174,Z1174⟩,⟨(R u39 Z2039 39),Z6014,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z2968 u60 60),(R Z6847 u64 64),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z375 u16 16),Z4319,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u92 Z1388 92),(R (R Z5188 u56 56) u120 120),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2297 45),Z6194,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3195,(R (R Z7277 u64 64) u108 108),Z3195,Z3195⟩⟩,⟨⟨Z551,Z4687,Z551,Z551⟩,⟨Z1553,Z5431,Z1553,Z1553⟩,⟨Z2475,Z6364,Z2475,Z2475⟩,⟨Z3463,Z7606,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3769,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z988,(R Z4906 u12 12),Z988,Z988⟩,⟨Z1860,Z5737,Z1860,Z1860⟩,⟨(R u124 Z2668 124),(R Z6646 u108 108),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4076 u12 12),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u24 Z1204 24),(R (R (R Z5052 u12 12) u56 56) u120 120),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2146,Z6052,Z2146,Z2146⟩,⟨Z2990,(R (R (R Z6939 u16 16) u80 80) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z446 65),Z4431,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u124 (R u92 Z1455 92) 124),Z5257,(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u109 Z2323 109),Z6242,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3263,(R (R Z7415 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4737 u12 12),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1592 93),Z5488,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2507 113),Z6412,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3545,(R Z7807 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3847,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1070 93),(R Z4936 u12 12),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u102 Z1957 102),(R (R Z5853 u56 56) u120 120),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2778,Z6696,Z2778,Z2778⟩⟩,⟨⟨Z294,Z4168,Z294,Z294⟩,⟨(R u93 Z1293 93),Z5091,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2184 u108 108),Z6094,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z3030 124),(R (R Z7073 u16 16) u80 80),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z495,Z4511,Z495,Z495⟩,⟨(R u93 Z1489 93),(R Z5317 u84 84),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6296 u16 16) u80 80),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨Z3323,(R (R Z7457 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z722,Z4761,Z722,Z722⟩,⟨(R Z1733 u38 38),Z5536,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2525 49),(R Z6448 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3614⟩⟩,⟨⟨⟨Z160,Z3880,Z160,Z160⟩,⟨Z1128,(R Z4965 u12 12),Z1128,Z1128⟩,⟨(R u39 Z1978 39),(R (R Z5972 u16 16) u80 80),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u49 Z2895 49),(R (R Z6783 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z347,(R (R Z4239 u56 56) u120 120),Z347,Z347⟩,⟨(R u92 Z1347 92),Z5136,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2229,(R Z6144 u108 108),Z2229,Z2229⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z7138 u108 108),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨Z512,(R (R Z4576 u56 56) u120 120),Z512,Z512⟩,⟨(R u29 Z1505 29),(R (R (R Z5369 u56 56) u84 84) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2398 45),(R (R Z6328 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3366,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3366,Z3366⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4798 u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1814 u103 103),Z5598,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2558 113),Z6564,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3707,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4812,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,(R (R Z5634 u56 56) u120 120),Z1820,Z1820⟩,⟨(R u49 Z2578 49),Z6578,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z166 u12 12),Z3885,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1143 u88 88),(R Z4980 u12 12),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1989 39),Z5990,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2928 113),(R (R Z6789 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4254 u84 84),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1360,(R (R Z5144 u56 56) u120 120),Z1360,Z1360⟩,⟨(R Z2238 u108 108),Z6154,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7152 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z536 u12 12),Z4652,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1510 29),(R Z5380 u84 84),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2421 109),(R (R Z6339 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3413,(R (R Z7484 u16 16) u80 80),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3738,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,Z4858,Z941,Z941⟩,⟨Z1836,(R (R Z5698 u56 56) u120 120),Z1836,Z1836⟩,⟨(R u113 Z2616 113),Z6614,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z218,Z4031,Z218,Z218⟩,⟨Z1192,(R Z5011 u12 12),Z1192,Z1192⟩,⟨Z2074,Z6024,Z2074,Z2074⟩,⟨(R u124 Z2975 124),(R Z6856 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4351,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1402,(R (R (R Z5204 u56 56) u84 84) u120 120),Z1402,Z1402⟩,⟨(R u45 Z2312 45),(R Z6206 u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3209,(R (R Z7305 u16 16) u80 80),Z3209,Z3209⟩⟩,⟨⟨Z559,(R (R Z4695 u56 56) u120 120),Z559,Z559⟩,⟨(R u29 Z1564 29),Z5441,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6378,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,⟨Z3489,(R Z7740 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z996 24),(R Z4911 u12 12),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨(R Z1869 u108 108),Z5752,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2708 113),(R (R Z6652 u64 64) u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u102 Z283 102),(R (R (R Z4107 u12 12) u56 56) u120 120),(R u102 Z283 102),(R u102 Z283 102)⟩,⟨(R u24 Z1213 24),Z5062,(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2157,Z6070,Z2157,Z2157⟩,⟨Z3011,Z6995,Z3011,Z3011⟩⟩,⟨⟨Z465,Z4452,Z465,Z465⟩,⟨(R u29 Z1472 29),(R (R Z5273 u56 56) u120 120),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2329,Z6262,Z2329,Z2329⟩,⟨(R u124 Z3297 124),(R (R Z7444 u16 16) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4744 u12 12),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5497,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2512 113),(R Z6422 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3855,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1091,(R (R Z4946 u12 12) u84 84),Z1091,Z1091⟩,⟨(R u102 Z1966 102),(R (R Z5871 u56 56) u120 120),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u39 Z2801 39),(R Z6724 u108 108),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨(R u39 Z315 39),Z4187,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1327,Z5105,Z1327,Z1327⟩,⟨Z2189,(R (R Z6112 u16 16) u80 80),Z2189,Z2189⟩,⟨Z3037,(R (R Z7080 u16 16) u80 80),Z3037,Z3037⟩⟩,⟨⟨Z501,Z4531,Z501,Z501⟩,⟨(R u93 Z1494 93),(R Z5329 u84 84),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2365 109),(R (R Z6312 u16 16) u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3328,(R (R Z7464 u16 16) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z748 u16 16),Z4772,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1753,Z5550,Z1753,Z1753⟩,⟨(R u49 Z2530 49),(R Z6542 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3716,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z901,Z4826,Z901,Z901⟩,⟨Z1824,(R (R Z5649 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u49 Z2588 49),Z6586,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z176,Z3979,Z176,Z176⟩,⟨(R Z1147 u88 88),(R Z4990 u12 12),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1999 39),Z5998,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2942,(R Z6805 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u24 Z359 24),(R Z4274 u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1380,(R (R Z5174 u56 56) u120 120),Z1380,Z1380⟩,⟨Z2243,Z6164,Z2243,Z2243⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7194 u16 16) u80 80),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z543,(R (R Z4660 u56 56) u120 120),Z543,Z543⟩,⟨(R u93 Z1531 93),(R (R (R Z5408 u56 56) u84 84) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2456 u64 64),(R (R Z6343 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3451,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3758,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z962,Z4888,Z962,Z962⟩,⟨Z1847,Z5710,Z1847,Z1847⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6630 u108 108),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z4043,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1196 u88 88),(R Z5036 u12 12),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2110 109),Z6036,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2982,Z6871,Z2982,Z2982⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4367,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 Z1442 92),Z5225,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2316 109),Z6216,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3235 u64 64),(R (R Z7403 u16 16) u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z563,(R (R Z4716 u56 56) u120 120),Z563,Z563⟩,⟨(R u29 Z1568 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2493 49),Z6386,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3498,(R Z7769 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z87,Z3811,Z87,Z87⟩,⟨Z1005,(R Z4920 u12 12),Z1005,Z1005⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z5779 u56 56) u120 120),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨Z2731,Z6664,Z2731,Z2731⟩⟩,⟨⟨Z287,Z4123,Z287,Z287⟩,⟨(R (R u24 Z1227 24) u56 56),(R Z5073 u84 84),(R (R u24 Z1227 24) u56 56),(R (R u24 Z1227 24) u56 56)⟩,⟨Z2161,Z6080,Z2161,Z2161⟩,⟨(R Z3020 u60 60),Z7059,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z483 u12 12),Z4468,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1478 29),(R (R Z5299 u56 56) u120 120),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u45 Z2335 45),Z6272,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3306,(R (R Z7449 u16 16) u80 80),Z3306,Z3306⟩⟩,⟨⟨(R Z694 u16 16),Z4751,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5517 u56 56) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),Z6430,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1101,(R Z4953 u12 12),Z1101,Z1101⟩,⟨(R u102 Z1970 102),Z5956,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2831,Z6738,Z2831,Z2831⟩⟩,⟨⟨Z328,Z4203,Z328,Z328⟩,⟨(R Z1333 u28 28),Z5120,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2205,Z6120,Z2205,Z2205⟩,⟨(R u124 Z3079 124),Z7091,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z505,(R (R Z4540 u56 56) u120 120),Z505,Z505⟩,⟨(R u93 Z1498 93),(R (R (R Z5336 u56 56) u84 84) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2385 45),(R (R Z6318 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3337,(R (R (R Z7470 u16 16) u80 80) u108 108),Z3337,Z3337⟩⟩,⟨⟨(R Z771 u80 80),Z4783,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1765,(R (R Z5573 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2551 113),Z6550,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3725,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z926,Z4842,Z926,Z926⟩,⟨Z1828,Z5662,Z1828,Z1828⟩,⟨(R u113 Z2602 113),Z6594,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z185,(R Z3988 u84 84),Z185,Z185⟩,⟨(R u24 Z1155 24),(R (R (R Z4998 u12 12) u56 56) u120 120),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2030,Z6006,Z2030,Z2030⟩,⟨Z2964,Z6839,Z2964,Z2964⟩⟩,⟨⟨Z366,(R Z4311 u84 84),Z366,Z366⟩,⟨(R Z1384 u28 28),Z5181,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R (R Z2265 u12 12) u60 60),Z6180,(R (R Z2265 u12 12) u60 60),(R (R Z2265 u12 12) u60 60)⟩,⟨(R Z3181 u64 64),(R (R Z7199 u16 16) u80 80),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z547,Z4672,Z547,Z547⟩,⟨(R u93 Z1535 93),Z5421,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6350,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3458,(R (R Z7551 u64 64) u108 108),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3764,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z984 u84 84),(R (R Z4900 u56 56) u120 120),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1854,Z5732,Z1854,Z1854⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6638 u108 108),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z249,(R Z4069 u12 12),Z249,Z249⟩,⟨Z1200,(R (R (R Z5043 u12 12) u56 56) u120 120),Z1200,Z1200⟩,⟨(R u109 Z2122 109),Z6046,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u124 Z2986 124),(R Z6894 u108 108),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4407 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R Z5243 u56 56) u120 120),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2320 109),Z6228,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3259,(R (R Z7407 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨(R u92 Z599 92),(R Z4733 u12 12),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u93 Z1583 93),Z5463,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2502 49),Z6396,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3506,(R (R Z7781 u64 64) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3823,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1050 29),(R Z4930 u12 12),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u102 Z1953 102),(R (R Z5843 u56 56) u120 120),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2769,Z6676,Z2769,Z2769⟩⟩,⟨⟨(R u102 Z291 102),Z4152,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1286 93),Z5088,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2180,Z6088,Z2180,Z2180⟩,⟨(R Z3024 u60 60),(R (R Z7068 u16 16) u80 80),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z489,(R (R Z4499 u56 56) u120 120),Z489,Z489⟩,⟨(R u93 Z1486 93),(R Z5313 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u102 Z2357 102) 109),Z6286,(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨Z3318,(R (R Z7453 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R Z719 u80 80),Z4756,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5531,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2521 113),Z6440,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u24 Z1111 24),(R Z4960 u12 12),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u102 Z1974 102),Z5964,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6758,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z334,Z4227,Z334,Z334⟩,⟨Z1343,Z5128,Z1343,Z1343⟩,⟨Z2211,Z6138,Z2211,Z2211⟩,⟨(R u124 (R u92 Z3085 92) 124),(R Z7130 u108 108),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z509,Z4567,Z509,Z509⟩,⟨(R u29 Z1502 29),(R Z5350 u84 84),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2395 45),(R (R (R Z6323 u16 16) u80 80) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3355,(R (R Z7475 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z776,(R Z4788 u84 84),Z776,Z776⟩,⟨Z1800,(R (R Z5583 u56 56) u120 120),Z1800,Z1800⟩,⟨(R u113 Z2555 113),Z6558,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3732,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z932 u84 84),Z4849,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1832,Z5692,Z1832,Z1832⟩,⟨(R u113 Z2612 113),(R Z6604 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z191 u84 84),Z4007,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1186,(R Z5005 u12 12),Z1186,Z1186⟩,⟨Z2048,Z6016,Z2048,Z2048⟩,⟨(R Z2969 u60 60),Z6848,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z380,Z4327,Z380,Z380⟩,⟨(R u92 Z1391 92),(R (R Z5189 u56 56) u120 120),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2298 45),Z6196,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3205,(R (R Z7298 u16 16) u80 80),Z3205,Z3205⟩⟩,⟨⟨Z554,Z4688,Z554,Z554⟩,⟨(R u29 Z1554 29),Z5432,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2482 u108 108),Z6366,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3464,Z7620,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3771,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z990 24),(R Z4907 u12 12),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1863,(R (R Z5739 u56 56) u120 120),Z1863,Z1863⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z6648 u108 108),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z275,(R Z4079 u12 12),Z275,Z275⟩,⟨(R u24 Z1206 24),(R (R (R Z5053 u12 12) u56 56) u120 120),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2150,Z6062,Z2150,Z2150⟩,⟨Z2991,(R (R Z6941 u16 16) u80 80),Z2991,Z2991⟩⟩,⟨⟨(R u65 Z447 65),Z4444,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u124 (R u92 Z1458 92) 124),Z5261,(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u109 Z2324 109),Z6244,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z3291 124),(R (R (R Z7416 u16 16) u80 80) u108 108),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4738 u12 12),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1593 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2508 113),Z6414,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3848,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1076 93),(R (R Z4937 u12 12) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u102 Z1961 102),(R (R Z5858 u56 56) u120 120),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u102 Z2779 102),Z6704,(R u102 Z2779 102),(R u102 Z2779 102)⟩⟩,⟨⟨Z300,Z4172,Z300,Z300⟩,⟨Z1304,(R (R Z5098 u56 56) u120 120),Z1304,Z1304⟩,⟨(R Z2185 u108 108),Z6096,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z3031 124),(R (R Z7074 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z496,Z4512,Z496,Z496⟩,⟨(R u93 Z1490 93),(R Z5321 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3324,(R (R Z7459 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z724,(R (R Z4764 u56 56) u120 120),Z724,Z724⟩,⟨(R Z1735 u38 38),(R (R Z5538 u56 56) u120 120),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u49 Z2526 49),Z6534,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3615⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3881,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1138,(R Z4967 u12 12),Z1138,Z1138⟩,⟨(R u39 Z1982 39),Z5974,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨(R u49 Z2901 49),(R (R Z6784 u16 16) u80 80),(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z348 u103 103),(R (R Z4240 u56 56) u120 120),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u92 Z1348 92),Z5137,(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2232,Z6146,Z2232,Z2232⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7139,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨Z524,Z4583,Z524,Z524⟩,⟨(R u29 Z1506 29),(R Z5371 u84 84),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2409 109),(R (R Z6330 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3373,(R (R Z7479 u16 16) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4799,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1815,Z5602,Z1815,Z1815⟩,⟨Z2574,Z6570,Z2574,Z2574⟩,Z3682⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31785 ok31785)
