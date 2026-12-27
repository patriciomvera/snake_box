import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s28256 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244369) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 139650057355316) (lf 57728185999399) (lf 57728185999399)) (node (lf 1646665) (lf 9371954907919625748556) (lf 1646665) (lf 1646665)) (node (lf 9224444023324234301610) (lf 7231862345302922264590) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9740205152082650513412) (lf 89619861667856) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 8781442908838841073806) (lf 8264916051025648255006) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523123217) (lf 1130494775464869902) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 7674593214670058078230) (lf 16577880243) (lf 16577880243))) (node (node (lf 97316511015053) (lf 116557896908816) (lf 97316511015053) (lf 97316511015053)) (node (lf 105015777091751) (lf 954875276826345512) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 1130537658029604902) (lf 1810643) (lf 1810643)) (node (lf 2056315) (lf 9003056034351061729318) (lf 2056315) (lf 2056315))) (node (node (lf 101165137297544) (lf 10603528222) (lf 101165137297544) (lf 101165137297544)) (node (lf 4362592311) (lf 8265042163909842763828) (lf 4362592311) (lf 4362592311)) (node (lf 1990891) (lf 792723703497785352) (lf 1990891) (lf 1990891)) (lf 3522833))) (node (node (node (lf 1335435) (lf 3514795) (lf 1335435) (lf 1335435)) (node (lf 15772016811) (lf 123158187999296) (lf 15772016811) (lf 15772016811)) (node (lf 15638012041) (lf 9298167937122211463254) (lf 15638012041) (lf 15638012041)) (node (lf 16980484301) (lf 9076626824669780443150) (lf 16980484301) (lf 16980484301))) (node (node (lf 7453250302387237781643) (lf 12885450816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7717953587) (lf 1117004868377739294) (lf 7717953587) (lf 7717953587)) (node (lf 14430150867) (lf 1130511268542185492) (lf 14430150867) (lf 14430150867)) (node (lf 139104933028021) (lf 6789149506826970382372) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1543675923) (lf 900799095143464976) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813353) (lf 139654620758056) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321741) (lf 135251742646390) (lf 6510321741) (lf 6510321741)) (node (lf 2089087) (lf 1108015262517346412) (lf 2089087) (lf 2089087))) (node (node (lf 1302673) (lf 11677319208) (lf 1302673) (lf 1302673)) (node (lf 17114325167) (lf 7822284278442500816950) (lf 17114325167) (lf 17114325167)) (node (lf 15638241477) (lf 8560117987306438590472) (lf 15638241477) (lf 15638241477)) (lf 3260709))) (node (node (node (lf 13221568645) (lf 3162479) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577765) (lf 16644669516) (lf 130304007577765) (lf 130304007577765)) (node (lf 59929625468997) (lf 1130493675550572552) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943791) (lf 8560027921910960783380) (lf 16040943791) (lf 16040943791))) (node (node (lf 918828891648401546) (lf 2031779) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93091568025198314593337364) (lf 136350984929320) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 117112149942421) (lf 1130533258909286422) (lf 117112149942421) (lf 117112149942421)) (node (lf 69826975260727) (lf 8781478931584518651940) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 117110136283269) (lf 6715425569931664982032) (lf 117110136283269) (lf 117110136283269)) (node (lf 417835) (lf 1144050656337707052) (lf 417835) (lf 417835)) (node (lf 8523604055) (lf 1130533261996294212) (lf 8523604055) (lf 8523604055)) (node (lf 2072825) (lf 8781695128555888640080) (lf 2072825) (lf 2072825))) (node (node (lf 29140078370853) (lf 105564659515436) (lf 29140078370853) (lf 29140078370853)) (node (lf 614467) (lf 918839882334961728) (lf 614467) (lf 614467)) (node (lf 16040927463) (lf 6125057699778824273932) (lf 16040927463) (lf 16040927463)) (lf 3457327))) (node (node (node (lf 10134560903) (lf 3375485) (lf 10134560903) (lf 10134560903)) (node (lf 11142112669538808283150) (lf 138552827412566) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8117504253868195217548) (lf 1130537656016338952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906709681) (lf 7674728321559367811092) (lf 15906709681) (lf 15906709681))) (node (node (lf 6420178585566483398790) (lf 900815587817930787) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 9002857885867424759956) (lf 136351656099880) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967038103) (lf 1130533259848810532) (lf 14967038103) (lf 14967038103)) (node (lf 140204310192311) (lf 1071953479478394918) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 100615985488019) (lf 1117002668414926864) (lf 100615985488019) (lf 100615985488019)) (node (lf 2056347) (lf 918829986730311726) (lf 2056347) (lf 2056347)) (node (lf 827459) (lf 1130534364192292972) (lf 827459) (lf 827459)) (lf 3514795)) (node (node (lf 88858040197222780681601030) (lf 116559910174766) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 117111747289221) (lf 136352864256072) (lf 117111747289221) (lf 117111747289221)) (node (lf 1621353596925313064) (lf 6124985643284297842702) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3473729)))) (node (node (node (node (lf 155655) (lf 3227993) (lf 155655) (lf 155655)) (node (lf 57727112224777) (lf 12214452278) (lf 57727112224777) (lf 57727112224777)) (node (lf 7047028805) (lf 1135023662652096590) (lf 7047028805) (lf 7047028805)) (node (lf 68726792429613) (lf 6789149494732342476814) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 13490004103) (lf 10940039198) (lf 13490004103) (lf 13490004103)) (node (lf 106114751783085) (lf 1116988375703076894) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750363153) (lf 936833944174329870) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727329415253) (lf 1044931880640380950) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 114910844559503) (lf 138548129792016) (lf 114910844559503) (lf 114910844559503)) (node (lf 135801968418983) (lf 123151745400872) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827027) (lf 107763951951940) (lf 1827027) (lf 1827027)) (node (lf 2089211) (lf 1044936280431722552) (lf 2089211) (lf 2089211))) (node (node (lf 1269907) (lf 100066161770526) (lf 1269907) (lf 1269907)) (node (lf 4228309039) (lf 9371864822732938641460) (lf 4228309039) (lf 4228309039)) (node (lf 7315726437) (lf 8707601867903835865096) (lf 7315726437) (lf 7315726437)) (lf 3293461))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 112163608428616) (lf 24741897609229) (lf 24741897609229)) (node (lf 1663051) (lf 9372081014206750490710) (lf 1663051) (lf 1663051)) (node (lf 139104127590573) (lf 9002947934765865107470) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 9887797105876965343236) (lf 13690830883) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12282388627) (lf 136350045683742) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1062934734143586324) (lf 14430134419) (lf 14430134419)) (node (lf 139104664461525) (lf 8707610890496253411364) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1220629) (lf 1008885487810969616) (lf 1220629) (lf 1220629)) (node (lf 12416639157) (lf 7379508371979579588652) (lf 12416639157) (lf 12416639157)) (node (lf 8389369933) (lf 1130517868027969592) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529086) (lf 8560172056890246201400) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1843345) (lf 13422362664) (lf 1843345) (lf 1843345)) (node (lf 1441187619047702584) (lf 9371846809433940754486) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15906676901) (lf 8560226073697495678984) (lf 15906676901) (lf 15906676901)) (lf 3211559))) (node (node (node (lf 11074183301) (lf 3482023) (lf 11074183301) (lf 11074183301)) (node (lf 130303739076749) (lf 14362001486) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082885) (lf 138000521560072) (lf 114912724082885) (lf 114912724082885)) (node (lf 140203773452463) (lf 7231871355800711905300) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 17043571204107) (lf 17046986878) (lf 17043571204107) (lf 17043571204107)) (node (lf 134702322573477) (lf 95662746484776) (lf 134702322573477) (lf 134702322573477)) (node (lf 1098999269653364932) (lf 747687708499165220) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 136905775538391) (lf 8560226089090658467876) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 47832447049751) (lf 9297969740255699828752) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548459) (lf 8264961095818015064110) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 1130531063778312272) (lf 8523603999) (lf 8523603999)) (node (lf 2072769) (lf 9076897092324469669996) (lf 2072769) (lf 2072769))) (node (node (lf 99517413499013) (lf 116559775957036) (lf 99517413499013) (lf 99517413499013)) (node (lf 97926681115943860034904130) (lf 136352327385152) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577847527) (lf 8560027917512914272268) (lf 16577847527) (lf 16577847527)) (lf 3359031))) (node (node (node (lf 11208351879) (lf 3473789) (lf 11208351879) (lf 11208351879)) (node (lf 97318524510375) (lf 139653010145376) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898083468) (lf 1130494775330652172) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1908945) (lf 8560226080294565445652) (lf 1908945) (lf 1908945))) (node (node (lf 783713206245908614) (lf 136351521988660) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1499191) (lf 954868679756480552) (lf 1499191) (lf 1499191)) (node (lf 6510272585) (lf 96768164585510) (lf 6510272585) (lf 6510272585)) (node (lf 9150697582724241866934) (lf 8560118003799113007142) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118209782210711) (lf 9298077826646756917264) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575917) (lf 1144009971320078382) (lf 4362575917) (lf 4362575917)) (node (lf 843843) (lf 1130538762238869612) (lf 843843) (lf 843843)) (lf 3211529)) (node (node (lf 88859811120685952352403462) (lf 138550143057966) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1026932878649892996) (lf 9371900862525073948744) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241481) (lf 6051207674188580175886) (lf 15638241481) (lf 15638241481)) (lf 3178821)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 16644489270) (lf 3154485291) (lf 3154485291)) (node (lf 5436416009) (lf 1135030259721961550) (lf 5436416009) (lf 5436416009)) (node (lf 13429720636300764741676) (lf 8781397854696597929998) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 900799099506311300) (lf 11544059948) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702673) (lf 9371765731446508404766) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556937) (lf 1071941932995690510) (lf 123709085556937) (lf 123709085556937)) (node (lf 13724904574675183108148) (lf 1107982275423682582) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 11879456909) (lf 7084261372214724771856) (lf 11879456909) (lf 11879456909)) (node (lf 7010591510958326464662) (lf 136353669611560) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728715) (lf 127555161251944) (lf 1728715) (lf 1728715)) (node (lf 68727329366077) (lf 936856486444400708) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 52228882882575) (lf 10603839518) (lf 52228882882575) (lf 52228882882575)) (node (lf 8523341871) (lf 1117009267900710964) (lf 8523341871) (lf 8523341871)) (node (lf 7852630117) (lf 8560036922513145774088) (lf 7852630117) (lf 7852630117)) (lf 3293463))) (node (node (node (lf 2483134469) (lf 3211625) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 123158724870216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15772246155) (lf 138002668584987) (lf 15772246155) (lf 15772246155)) (node (lf 1957999) (lf 7231799298206673846292) (lf 1957999) (lf 1957999))) (node (node (lf 112711552835723) (lf 639043) (lf 112711552835723) (lf 112711552835723)) (node (lf 31339638579237) (lf 9371909846634584522782) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852433491) (lf 1130494776001740822) (lf 7852433491) (lf 7852433491)) (node (lf 9298276040563618513108) (lf 936845490522816548) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981059645083369476) (lf 1116987275251908624) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526453) (lf 8264961094718503436332) (lf 12953526453) (lf 12953526453)) (node (lf 16980353237) (lf 1130533261190987832) (lf 16980353237) (lf 16980353237)) (node (lf 9408965512754617893054) (lf 8560226100085774745656) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 319523) (lf 14362001448) (lf 319523) (lf 319523)) (node (lf 175926223028280) (lf 9298113876334496874550) (lf 175926223028280) (lf 175926223028280)) (node (lf 9003074085041038983332) (lf 9076861008551869251592) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3309941) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486540) (lf 17046683726) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301381) (lf 1130511267736879112) (lf 121510062301381) (lf 121510062301381)) (node (lf 1958121) (lf 828759098391986196) (lf 1958121) (lf 1958121))) (node (node (lf 43432789794827) (lf 98966985670696) (lf 43432789794827) (lf 43432789794827)) (node (lf 101716973625493) (lf 1144009971319816232) (lf 101716973625493) (lf 101716973625493)) (node (lf 9003002017000365523092) (lf 828752501791981604) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775440087) (lf 9076734923155465437220) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 12282159251) (lf 1116992772810129424) (lf 12282159251) (lf 12282159251)) (node (lf 1564843) (lf 7822284274044454305838) (lf 1564843) (lf 1564843)) (node (lf 17114587295) (lf 1130537660848177232) (lf 17114587295) (lf 17114587295)) (lf 3162371)) (node (node (lf 1026919682631049378) (lf 138550008840236) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 97926681115943859833552900) (lf 9298167925027583557696) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16577781927) (lf 936845488912203788) (lf 16577781927) (lf 16577781927)) (lf 3309881))) (node (node (node (lf 1368199) (lf 3383707) (lf 1368199) (lf 1368199)) (node (lf 131403519221927) (lf 783713199668396062) (lf 131403519221927) (lf 131403519221927)) (node (lf 12322848423588720623630) (lf 1130511268005314572) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1071986469257216176) (lf 9003056024455457079316) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 44531361898509) (lf 94567664025616) (lf 44531361898509) (lf 44531361898509)) (node (lf 65424633258007) (lf 918844280247222312) (lf 65424633258007) (lf 65424633258007)) (node (lf 189122443133012) (lf 1130511269750145062) (lf 189122443133012) (lf 189122443133012)) (node (lf 136905775554745) (lf 8707745999584586399782) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12416376981) (lf 1134986279256702992) (lf 12416376981) (lf 12416376981)) (node (lf 8389107757) (lf 9371954891426951331886) (lf 8389107757) (lf 8389107757)) (node (lf 106994141370981130044981282) (lf 792710509358055432) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3326221)) (node (node (lf 1035927981531652258) (lf 109963242962996) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14430052487) (lf 1008918473160114252) (lf 14430052487) (lf 14430052487)) (node (lf 1925227) (lf 7231799294908138962958) (lf 1925227) (lf 1925227)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 1138823) (lf 1138823)) (node (lf 11745468587) (lf 112163071557696) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 9298122900026426048596) (lf 15638012101) (lf 15638012101)) (node (lf 139104127639725) (lf 936845489046421518) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11476770955) (lf 12080144436) (lf 11476770955) (lf 11476770955)) (node (lf 864788446912544912) (lf 1116998271307874334) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206729) (lf 96767426330644) (lf 15101206729) (lf 15101206729)) (node (lf 139104664576181) (lf 8781532967083465801750) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 114910844559497) (lf 9297870661063897497616) (lf 114910844559497) (lf 114910844559497)) (node (lf 9076653869361651826838) (lf 136354475016232) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1663131) (lf 130853696135278) (lf 1663131) (lf 1663131)) (node (lf 114852565098911132447113276) (lf 1044949474571255888) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10671546511) (lf 16644292638) (lf 10671546511) (lf 10671546511)) (node (lf 12819292335) (lf 9371954894725486215220) (lf 12819292335) (lf 12819292335)) (node (lf 7852564517) (lf 882802293115224072) (lf 7852564517) (lf 7852564517)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3342697) (lf 4630814725) (lf 4630814725)) (node (lf 95119232770189) (lf 13690847308) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 1130481580922486792) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 792723704303091732) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 112711552835717) (lf 14362632278) (lf 112711552835717) (lf 112711552835717)) (node (lf 64325255864341) (lf 1144050655398182942) (lf 64325255864341) (lf 64325255864341)) (node (lf 7852433429) (lf 1130511268676403222) (lf 7852433429) (lf 7852433429)) (node (lf 9298262528114529304756) (lf 7231952429390097743908) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117110136283283) (lf 783705505234534416) (lf 117110136283283) (lf 117110136283283)) (node (lf 499755) (lf 8265060173910305767468) (lf 499755) (lf 499755)) (node (lf 6510338127) (lf 1130517868833275972) (lf 6510338127) (lf 6510338127)) (node (lf 2089209) (lf 8560226106682844512324) (lf 2089209) (lf 2089209))) (node (node (lf 1368227) (lf 17046683688) (lf 1368227) (lf 1368227)) (node (lf 12953526449) (lf 7527172407557188288576) (lf 12953526449) (lf 12953526449)) (node (lf 7047274535) (lf 792714907673067532) (lf 7047274535) (lf 7047274535)) (lf 3440941))) (node (node (node (lf 1543626759) (lf 3342711) (lf 1543626759) (lf 1543626759)) (node (lf 25841409253391) (lf 138552693194836) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 1130531058946473992) (lf 130306960629957) (lf 130306960629957)) (node (lf 1958065) (lf 7674674278363839266836) (lf 1958065) (lf 1958065))) (node (node (lf 96216999387275) (lf 16644333608) (lf 96216999387275) (lf 96216999387275)) (node (lf 134702859460757) (lf 1008905279020367912) (lf 134702859460757) (lf 134702859460757)) (node (lf 7986667543) (lf 1130517866685792292) (lf 7986667543) (lf 7986667543)) (node (lf 140204310421687) (lf 828759099599945766) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 14429708439) (lf 1116998270368350224) (lf 14429708439) (lf 14429708439)) (node (lf 1466523) (lf 7527172397661583638574) (lf 1466523) (lf 1466523)) (node (lf 1843421) (lf 1130534363923857512) (lf 1843421) (lf 1843421)) (lf 3260675)) (node (node (lf 1368103) (lf 105564793733166) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 7822338331533634011208) (lf 125908377215173) (lf 125908377215173)) (node (lf 1621353597059760168) (lf 8707691942095406694412) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3350935))) (node (node (node (lf 40134926016521) (lf 3506559) (lf 40134926016521) (lf 40134926016521)) (node (lf 131403384971407) (lf 1008893184392364062) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712209) (lf 1130533258238197772) (lf 1712209) (lf 1712209)) (node (lf 16577896691) (lf 7231862349700968775702) (lf 16577896691) (lf 16577896691))) (node (node (lf 1225023080250851340) (lf 105562780467216) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 93696104730989123407855654) (lf 136352864206888) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761931) (lf 1130531060959739942) (lf 761931) (lf 761931)) (node (lf 16712114361) (lf 8707800042780114944038) (lf 16712114361) (lf 16712114361))) (node (node (lf 1220745) (lf 9371900831738748370960) (lf 1220745) (lf 1220745)) (node (lf 16980091061) (lf 8265006135112823734324) (lf 16980091061) (lf 16980091061)) (node (lf 1876131) (lf 792711608869699592) (lf 1876131) (lf 1876131)) (lf 3326223)) (node (node (lf 31338833174565) (lf 117659824472116) (lf 31338833174565) (lf 31338833174565)) (node (lf 14362935430) (lf 9298113888429124780108) (lf 14362935430) (lf 14362935430)) (node (lf 15906726091) (lf 9002686725987477143566) (lf 15906726091) (lf 15906726091)) (lf 3359055))))) (node (node (node (node (node (lf 155653) (lf 3424597) (lf 155653) (lf 155653)) (node (lf 57727112241161) (lf 105565330604086) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436416069) (lf 1144050658485190732) (lf 5436416069) (lf 5436416069)) (node (lf 1941613) (lf 7674584203072756809742) (lf 1941613) (lf 1941613))) (node (node (lf 9740205152083120300038) (lf 810737552788455440) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 8781505959783715651726) (lf 9297933719155262193694) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 53331750412305) (lf 96767426281486) (lf 53331750412305) (lf 53331750412305)) (node (lf 16309182643) (lf 828759098526203926) (lf 16309182643) (lf 16309182643))) (node (node (lf 97316511015049) (lf 117657408552976) (lf 97316511015049) (lf 97316511015049)) (node (lf 101717107859607) (lf 1008918473160097832) (lf 101717107859607) (lf 101717107859607)) (node (lf 1810635) (lf 1130538757541249062) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 9076861025044543668262) (lf 1024123) (lf 1024123))) (node (node (lf 1269787) (lf 94568603549726) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 1117002670830846004) (lf 4362592303) (lf 4362592303)) (node (lf 1990819) (lf 6789140484234552836104) (lf 1990819) (lf 1990819)) (lf 3178773))) (node (node (node (lf 729663413244969092) (lf 3539297) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 15771984011) (lf 16644571200) (lf 15771984011) (lf 15771984011)) (node (lf 114912455598217) (lf 9371954913417183887446) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484269) (lf 8560172033800502018062) (lf 16980484269) (lf 16980484269))) (node (node (lf 1155085) (lf 13422362659) (lf 1155085) (lf 1155085)) (node (lf 12282405043) (lf 9298077834343338311710) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 1130517865612050452) (lf 16309199059) (lf 16309199059)) (node (lf 136905641205973) (lf 7231871364596804927524) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 12013723795) (lf 918813493921382416) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 1144052852273938472) (lf 35737953558569) (lf 35737953558569)) (node (lf 8389402717) (lf 138005219508342) (lf 8389402717) (lf 8389402717)) (node (lf 69826975227999) (lf 1099009162774216814) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 1581215) (lf 12080021544) (lf 1581215) (lf 1581215)) (node (lf 17114325151) (lf 8265006136212335362102) (lf 17114325151) (lf 17114325151)) (node (lf 15638241445) (lf 8707691939896383438856) (lf 15638241445) (lf 15638241445)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3211631) (lf 10000375941) (lf 10000375941)) (node (lf 130304007577741) (lf 138552156323916) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551661581) (lf 747682759421771784) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911023) (lf 8707601874500905631764) (lf 16040911023) (lf 16040911023))) (node (node (lf 918828891447050372) (lf 2031683) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101716973740197) (lf 810743593928343592) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 1130534358420930582) (lf 134705007206597) (lf 134705007206597)) (node (lf 69826975031351) (lf 7674728330355460833316) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 954862087049461892) (lf 7084360451406527102992) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124558540946620442) (lf 9372080991117006307372) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6376054815) (lf 1130534361507938372) (lf 6376054815) (lf 6376054815)) (node (lf 16980582625) (lf 9076861048134287851600) (lf 16980582625) (lf 16980582625))) (node (node (lf 88255274378863047984037892) (lf 109962706092076) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 680003) (lf 7822338327135587500096) (lf 680003) (lf 680003)) (node (lf 16577798375) (lf 6789140486433576091660) (lf 16577798375) (lf 16577798375)) (lf 3506479))) (node (node (node (lf 11208302727) (lf 3391869) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 139652339056726) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 8707800064226900869260) (lf 1130538755527983112) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941713) (lf 8560172037099036901396) (lf 1941713) (lf 1941713))) (node (node (lf 711647915559436422) (lf 1008901980485435427) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002839869819446395028) (lf 1144014369366392872) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16577650839) (lf 1130534359360454692) (lf 16577650839) (lf 16577650839)) (node (lf 135805189939383) (lf 1107982276497424422) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 118208171532435) (lf 9298059812248247402512) (lf 118208171532435) (lf 118208171532435)) (node (lf 9224227824150015983770) (lf 8265060175009817395246) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 827427) (lf 1099008061853302892) (lf 827427) (lf 827427)) (lf 3547567)) (node (node (lf 88859811120685952419553314) (lf 117659421818926) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377182341) (lf 1135017065582280776) (lf 125908377182341) (lf 125908377182341)) (node (lf 16712016103) (lf 6789068429939049660430) (lf 16712016103) (lf 16712016103)) (lf 3506497)))) (node (node (node (node (lf 286727) (lf 3277145) (lf 286727) (lf 286727)) (node (lf 57728185999369) (lf 116560447045686) (lf 57728185999369) (lf 57728185999369)) (node (lf 4899512329) (lf 136353803845710) (lf 4899512329) (lf 4899512329)) (node (lf 68726792233005) (lf 7231871352502177021966) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110510650499205) (lf 10603749406) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318524526737) (lf 9371729702649489375262) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396576851988690042896) (lf 1130531059349127182) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 68727329415221) (lf 1062946279149895702) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9731940489) (lf 139647641436176) (lf 9731940489) (lf 9731940489)) (node (lf 135801968418967) (lf 16643637288) (lf 135801968418967) (lf 135801968418967)) (node (lf 1827019) (lf 138001864065092) (lf 1827019) (lf 1827019)) (node (lf 2056435) (lf 1062950678941237304) (lf 2056435) (lf 2056435))) (node (node (lf 1269899) (lf 105563719991326) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 1008905279020580916) (lf 4228309023) (lf 4228309023)) (node (lf 7852597349) (lf 9002749773083725561864) (lf 7852597349) (lf 7852597349)) (lf 3162391))) (node (node (node (lf 2483101701) (lf 3309923) (lf 2483101701) (lf 2483101701)) (node (lf 59926403915789) (lf 13422411848) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302231115) (lf 1135043460572610656) (lf 5302231115) (lf 5302231115)) (node (lf 130307497500845) (lf 9003056021156922195982) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 81000834017446539126980612) (lf 13690830915) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16308953267) (lf 1144001175227056158) (lf 16308953267) (lf 16308953267)) (node (lf 1089988771796639890) (lf 1130533258775068692) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 139104664461493) (lf 9002758795676143108132) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1243022085866012676) (lf 136349105848336) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 136901614297269) (lf 7822230229749414133804) (lf 136901614297269) (lf 136901614297269)) (node (lf 15101305045) (lf 1044936279022436408) (lf 15101305045) (lf 15101305045)) (node (lf 14093884496544902398014) (lf 8707746009480191049784) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1843393) (lf 13690830888) (lf 1843393) (lf 1843393)) (node (lf 1441187619047702584) (lf 8265060179407863906358) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 8781587002582412951560) (lf 16443547845) (lf 16443547845)) (lf 3227943))) (node (node (node (lf 13221666949) (lf 3195253) (lf 13221666949) (lf 13221666949)) (node (lf 6936768500368374268044) (lf 15033172046) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130305886871749) (lf 828747552714588168) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712696983726) (lf 7674593213570546450452) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 25840603766799) (lf 17046683715) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702322573461) (lf 954858784151683112) (lf 134702322573461) (lf 134702322573461)) (node (lf 990909030104334484) (lf 1130494776941264932) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775538359) (lf 8707800041680603316260) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10256777031044682629126) (lf 9371756716550672252944) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1548443) (lf 1116992774823395374) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 1062963871671484496) (lf 15101321431) (lf 15101321431)) (lf 2040033)) (node (node (lf 125906229502117) (lf 117659287601196) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926090784102505085681668) (lf 1144019866924728384) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958119) (lf 7231871351402665394188) (lf 1958119) (lf 1958119)) (lf 3424567))) (node (node (node (lf 1171591) (lf 3506557) (lf 1171591) (lf 1171591)) (node (lf 97318524510351) (lf 16913465468) (lf 97318524510351) (lf 97318524510351)) (node (lf 44535523139599) (lf 96767426265100) (lf 44535523139599) (lf 44535523139599)) (node (lf 1908913) (lf 8707800032884510294036) (lf 1908913) (lf 1908913))) (node (node (lf 783713206178758790) (lf 1135006073083625524) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339772698647) (lf 963875879145439272) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510256201) (lf 138000521805862) (lf 6510256201) (lf 6510256201)) (node (lf 9372058511608756486326) (lf 8707691956389057855526) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 7896026205551422750854) (lf 9371864802941729341456) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8389140541) (lf 1117009267498057774) (lf 8389140541) (lf 8389140541)) (node (lf 843811) (lf 1130537662861443182) (lf 843811) (lf 843811)) (lf 3293449)) (node (node (lf 100617059360903) (lf 139649654702126) (lf 100617059360903) (lf 100617059360903)) (node (lf 1026937276696404100) (lf 9298122893429356281928) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 136904835899593) (lf 6124994650483552600078) (lf 136904835899593) (lf 136904835899593)) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 1106053) (lf 1106053)) (node (lf 3020251147) (lf 138550679928886) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874249) (lf 1144037459110920270) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726093) (lf 9076545759876487626766) (lf 15906726093) (lf 15906726093))) (node (node (lf 1006739467) (lf 11678277678) (lf 1006739467) (lf 1006739467)) (node (lf 106114751766673) (lf 864777995108745246) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027432137) (lf 738675560972320788) (lf 14027432137) (lf 14027432137)) (node (lf 136905641320661) (lf 7231952421693516349462) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14026940557) (lf 711647911196475408) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 1135023662652096552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056403) (lf 138004279984232) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347516) (lf 1044942877501489220) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10551960965571011592206) (lf 116558836432926) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8523341855) (lf 9371900851529957670964) (lf 8523341855) (lf 8523341855)) (node (lf 7315693637) (lf 8707610875103090622472) (lf 7315693637) (lf 7315693637)) (lf 3326231))) (node (node (node (lf 4630618117) (lf 3228009) (lf 4630618117) (lf 4630618117)) (node (lf 11068532865973856059404) (lf 16644636744) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 128656552321162) (lf 129752774959212) (lf 128656552321162) (lf 128656552321162)) (node (lf 69826438324271) (lf 7674521155976508391444) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 95117487743109) (lf 14228414548) (lf 95117487743109) (lf 95117487743109)) (node (lf 64324987412517) (lf 9298167906335885885470) (lf 64324987412517) (lf 64324987412517)) (node (lf 6241820693) (lf 96767426347030) (lf 6241820693) (lf 6241820693)) (node (lf 9298276040563618513076) (lf 1044931881579905060) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1243039680132456452) (lf 9297933711458680799248) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 16711622837) (lf 1116992774689177644) (lf 16711622837) (lf 16711622837)) (node (lf 16980353229) (lf 1130534360702631992) (lf 16980353229) (lf 16980353229)) (node (lf 17114833145) (lf 8707800052675719594040) (lf 17114833145) (lf 17114833145))) (node (node (lf 352291) (lf 15033172008) (lf 352291) (lf 352291)) (node (lf 175926223011896) (lf 9298167919530025418806) (lf 175926223011896) (lf 175926223011896)) (node (lf 1892455) (lf 792711609138135052) (lf 1892455) (lf 1892455)) (lf 3457321))) (node (node (node (lf 1006706695) (lf 3162487) (lf 1006706695) (lf 1006706695)) (node (lf 8707709974640019669132) (lf 117661971955796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 936833943771676680) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040927441) (lf 882802293920530452) (lf 16040927441) (lf 16040927441))) (node (node (lf 43433863667727) (lf 100066497314856) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702591025317) (lf 819754091852234792) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653250196) (lf 1130504672546062372) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 136905775440055) (lf 8707908128071660404772) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 14429642899) (lf 7527136352371890192400) (lf 14429642899) (lf 14429642899)) (node (lf 1564827) (lf 8265006131814288850990) (lf 1564827) (lf 1564827)) (node (lf 1843297) (lf 1130538760359821392) (lf 1843297) (lf 1843297)) (lf 3187075)) (node (node (lf 1026915284114751620) (lf 139649520484396) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 117111747322053) (lf 9371954901322555981888) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892519) (lf 1098975075497836556) (lf 1892519) (lf 1892519)) (lf 3359035))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 105015240155279) (lf 864777994169024542) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465358) (lf 1130517865075179532) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1990771) (lf 9003074038853966594068) (lf 1990771) (lf 1990771))) (node (node (lf 44531361898505) (lf 95667175669776) (lf 44531361898505) (lf 44531361898505)) (node (lf 65425170161703) (lf 109956397858856) (lf 65425170161703) (lf 65425170161703)) (node (lf 189121772027976) (lf 936839992360697894) (lf 189121772027976) (lf 189121772027976)) (node (lf 16712130793) (lf 8781532975879558823974) (lf 16712130793) (lf 16712130793))) (node (node (lf 1237129) (lf 1143993478645661712) (lf 1237129) (lf 1237129)) (node (lf 12953559221) (lf 1144050656471924782) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 6789032397843495747592) (lf 1892581) (lf 1892581)) (lf 3162383)) (node (node (lf 1035923583015338118) (lf 112162266251316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503794311) (lf 136353132691532) (lf 15503794311) (lf 15503794311)) (node (lf 7449976939) (lf 7674521152677973508110) (lf 7449976939) (lf 7449976939)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 12885540928) (lf 11611234443) (lf 11611234443)) (node (lf 13490495625) (lf 1117015867118059604) (lf 13490495625) (lf 13490495625)) (node (lf 130307900154029) (lf 7231952417295469838350) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 13624254603) (lf 12215148598) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 9371810767442782191646) (lf 1466419) (lf 1466419)) (node (lf 14027399313) (lf 138000521658388) (lf 14027399313) (lf 14027399313)) (node (lf 134706483601589) (lf 8707908120375079010326) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 14027202705) (lf 9371657637358869921808) (lf 14027202705) (lf 14027202705)) (node (lf 9076653868811560468630) (lf 1135030259721961512) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956932425629850) (lf 138004682637422) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 16980549869) (lf 1062963873080770640) (lf 16980549869) (lf 16980549869))) (node (node (lf 14966579351) (lf 138549069316126) (lf 14966579351) (lf 14966579351)) (node (lf 12819292319) (lf 1135043457619820596) (lf 12819292319) (lf 12819292319)) (node (lf 6778560549) (lf 936845488643768328) (lf 6778560549) (lf 6778560549)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3195245) (lf 9463472261) (lf 9463472261)) (node (lf 130303739125925) (lf 116561923440716) (lf 130303739125925) (lf 130303739125925)) (node (lf 59928820162629) (lf 1130484879457419272) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503584176538449985582) (lf 6789140490831622602772) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 774698310208405636) (lf 14362001475) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987297813) (lf 810742494416699432) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 1130517865746268182) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040562678857908) (lf 7674674287159932289060) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12147925125) (lf 1116988374763552784) (lf 12147925125) (lf 12147925125)) (node (lf 516147) (lf 1008900880974069804) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 1044942876092203076) (lf 8523620447) (lf 8523620447)) (node (lf 17114800321) (lf 9002947964452679057476) (lf 17114800321) (lf 17114800321))) (node (node (lf 1400995) (lf 95669054717996) (lf 1400995) (lf 1400995)) (node (lf 1581241) (lf 7822320312737077985344) (lf 1581241) (lf 1581241)) (node (lf 7986864231) (lf 6789068428839538032652) (lf 7986864231) (lf 7986864231)) (lf 3457325))) (node (node (node (lf 2617368583) (lf 3449251) (lf 2617368583) (lf 2617368583)) (node (lf 61026049810471) (lf 139652204838996) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 1062934733338279944) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040730801) (lf 8560117993903508357140) (lf 16040730801) (lf 16040730801))) (node (node (lf 96216999387271) (lf 783720904101576748) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322458773) (lf 136351521865768) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650899) (lf 1044925283906158628) (lf 16577650899) (lf 16577650899)) (node (lf 135805995245751) (lf 882802295128490022) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12282159239) (lf 9371810759746200797200) (lf 12282159239) (lf 12282159239)) (node (lf 2056371) (lf 900815588220796974) (lf 2056371) (lf 2056371)) (node (lf 1843409) (lf 1130537662458789992) (lf 1843409) (lf 1843409)) (lf 3318163)) (node (node (lf 30239724216359) (lf 109962840309806) (lf 30239724216359) (lf 30239724216359)) (node (lf 117111478853765) (lf 1117004871196311624) (lf 117111478853765) (lf 117111478853765)) (node (lf 13282128667113555558440) (lf 8560226075896518934540) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3375425))) (node (node (node (lf 9740061023700435124228) (lf 3539327) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 131403384938639) (lf 136350045372446) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412365) (lf 1130537656284774412) (lf 53331750412365) (lf 53331750412365)) (node (lf 16443662547) (lf 7674584207470803320854) (lf 16443662547) (lf 16443662547))) (node (node (lf 1225023080250851336) (lf 109960827043856) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 93696104730989123407855638) (lf 1135017065582231592) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761883) (lf 1062940781927301158) (lf 761883) (lf 761883)) (node (lf 136905641238713) (lf 8781587019075087368230) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1515669) (lf 1135043455203901456) (lf 1515669) (lf 1515669)) (node (lf 16980091053) (lf 1116998272784269364) (lf 16980091053) (lf 16980091053)) (node (lf 1925351) (lf 6789041405042750504968) (lf 1925351) (lf 1925351)) (lf 3375377)) (node (node (lf 22542605918217) (lf 123157382692916) (lf 22542605918217) (lf 22542605918217)) (node (lf 15436677254) (lf 9371900864724097204300) (lf 15436677254) (lf 15436677254)) (node (lf 15906726059) (lf 9076473702282449567758) (lf 15906726059) (lf 15906726059)) (lf 3457359))))) (node (node (node (node (node (lf 286725) (lf 3178841) (lf 286725) (lf 286725)) (node (lf 31338833158153) (lf 109963377180726) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 9372081008709192351820) (lf 57729796874309) (lf 57729796874309)) (node (lf 68726792478797) (lf 8560027918612425900046) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9740205152083120300036) (lf 918823943845543952) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 8781505959783715618958) (lf 7084333437505344225310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750395977) (lf 828747553117241358) (lf 53331750395977) (lf 53331750395977)) (node (lf 9224480056519836713138) (lf 882802294054748182) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 114908697059465) (lf 123154966773776) (lf 114908697059465) (lf 114908697059465)) (node (lf 135802102669479) (lf 136353132675112) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056413) (lf 101166882185272) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 882806693846089784) (lf 1040507) (lf 1040507))) (node (node (lf 253979) (lf 95668115193886) (lf 253979) (lf 253979)) (node (lf 4362592287) (lf 9371846808334429126708) (lf 4362592287) (lf 4362592287)) (node (lf 1089999768121016482) (lf 7674584199774221926408) (lf 1089999768121016482) (lf 1089999768121016482)) (lf 3195157))) (node (node (node (lf 1089541) (lf 3162467) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 138551351017536) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 128106595131529) (lf 1135043459901522006) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 8781532962685419290638) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217674763) (lf 13423108168) (lf 42334217674763) (lf 42334217674763)) (node (lf 12148170899) (lf 963857187447881758) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1044920335634071572) (lf 14295916691) (lf 14295916691)) (node (lf 136905641205941) (lf 7674593222366639472676) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14161207443) (lf 79170072018960) (lf 14161207443) (lf 14161207443)) (node (lf 35737953542185) (lf 8264925065921484406828) (lf 35737953542185) (lf 35737953542185)) (node (lf 6241820749) (lf 882806692436803640) (lf 6241820749) (lf 6241820749)) (node (lf 69826975227967) (lf 1108019660563857524) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1843359) (lf 12214255656) (lf 1843359) (lf 1843359)) (node (lf 9371810785588483047582) (lf 9371810780636921724982) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16443613413) (lf 7674728314962298044424) (lf 16443613413) (lf 16443613413)) (lf 3326245))) (node (node (node (lf 11074117765) (lf 3285391) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 139651667968076) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 1130494775062216712) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 17114718383) (lf 792724803814735892) (lf 17114718383) (lf 17114718383))) (node (node (lf 918828891648401540) (lf 16912769148) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 134702591025331) (lf 864786790262095912) (lf 134702591025331) (lf 134702591025331)) (node (lf 121510330671253) (lf 1130538756467507222) (lf 121510330671253) (lf 121510330671253)) (node (lf 13798732086116386390070) (lf 8707745998485074772004) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1237015) (lf 7379508356586416799760) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 8264952088618760306734) (lf 1564861) (lf 1564861)) (node (lf 8523604047) (lf 1130537660042870852) (lf 8523604047) (lf 8523604047)) (node (lf 16980582593) (lf 9076861061328427384936) (lf 16980582593) (lf 16980582593))) (node (node (lf 88255274414891845003001860) (lf 112161729380396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1613893) (lf 8265060184905422045248) (lf 1613893) (lf 1613893)) (node (lf 1908967) (lf 7231862344203410636812) (lf 1908967) (lf 1908967)) (lf 3391797))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 11142328850567594852366) (lf 16644833376) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8707854109071898132620) (lf 1130484879725854732) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1941681) (lf 8707745989688981749780) (lf 1941681) (lf 1941681))) (node (node (lf 783705509597364358) (lf 864790095440904244) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 9002857884217955877012) (lf 900825483422728232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 1130537657895387172) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 9372063017957968363734) (lf 7231952430489609371686) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 100615985488007) (lf 918813494055895056) (lf 100615985488007) (lf 100615985488007)) (node (lf 1548349) (lf 1008901980485697582) (lf 1548349) (lf 1548349)) (node (lf 876647) (lf 1130537662727225452) (lf 876647) (lf 876647)) (lf 3383707)) (node (node (lf 88859811084653856798556166) (lf 123156980039726) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1026937276964864197) (lf 1144024264971239496) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 15638257865) (lf 8707529813608332689422) (lf 15638257865) (lf 15638257865)) (lf 3522881)))) (node (node (node (node (lf 548871) (lf 3293529) (lf 548871) (lf 548871)) (node (lf 10920940896786378440740) (lf 117659958689846) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729259970569) (lf 1135024762163740750) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788191944845590604) (lf 7674593210272011567118) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 13490004101) (lf 1335336) (lf 13490004101) (lf 13490004101)) (node (lf 11879702701) (lf 8264952079822667284510) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632502292496) (lf 1062934733740933134) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 68727329300533) (lf 1071953478404653078) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 97316510998665) (lf 711647908646338576) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802505322663) (lf 138546787237928) (lf 135802505322663) (lf 135802505322663)) (node (lf 2056415) (lf 114361021718608) (lf 2056415) (lf 2056415)) (node (lf 2056427) (lf 1098979475960266808) (lf 2056427) (lf 2056427))) (node (node (lf 1302559) (lf 109961766567966) (lf 1302559) (lf 1302559)) (node (lf 8523341879) (lf 136351522078772) (lf 8523341879) (lf 8523341879)) (node (lf 7047258181) (lf 792724803009429512) (lf 7047258181) (lf 7047258181)) (lf 3211543))) (node (node (node (lf 4630585349) (lf 3342691) (lf 4630585349) (lf 4630585349)) (node (lf 11068316684945203691532) (lf 116561655005256) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 15772262603) (lf 9372081019704308629600) (lf 15772262603) (lf 15772262603)) (node (lf 139104127393965) (lf 9076861011850404134926) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95117487743115) (lf 639011) (lf 95117487743115) (lf 95117487743115)) (node (lf 8929043885775664726162) (lf 1117009266424315934) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 1130534358286712852) (lf 1744981) (lf 1744981)) (node (lf 139104664330421) (lf 828759099465728036) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1243039678052057092) (lf 1143993478645350416) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953526455) (lf 8264952087519248678956) (lf 12953526455) (lf 12953526455)) (node (lf 15101305037) (lf 1130531062167699512) (lf 15101305037) (lf 15101305037)) (node (lf 14093884496544365527102) (lf 8781532985775163473976) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 123158188507280) (lf 639016) (lf 123158188507280) (lf 123158188507280)) (node (lf 1441187619047702584) (lf 136351656296502) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547813) (lf 8707908112678497615880) (lf 16443547813) (lf 16443547813)) (lf 3260711))) (node (node (node (lf 13221798021) (lf 3228021) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486564) (lf 2031694) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 1130504670667014152) (lf 112713566560397) (lf 112713566560397)) (node (lf 1958125) (lf 8560036929110215540756) (lf 1958125) (lf 1958125))) (node (node (lf 43432789811215) (lf 810737553727979550) (lf 43432789811215) (lf 43432789811215)) (node (lf 103916265447589) (lf 1008901980485435432) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653364884) (lf 96768030367780) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 140204444672215) (lf 8781587017975575740452) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 10256777044238822162438) (lf 7379517363785671557136) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2056381) (lf 9371765740242601426990) (lf 2056381) (lf 2056381)) (node (lf 17114587351) (lf 1130533262801600592) (lf 17114587351) (lf 17114587351)) (lf 2040001)) (node (node (lf 125906229436549) (lf 123156845821996) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 1117009268706017344) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911015) (lf 7674593209172499939340) (lf 16040911015) (lf 16040911015)) (lf 3211577))) (node (node (node (lf 11208417415) (lf 3539325) (lf 11208417415) (lf 11208417415)) (node (lf 105015240155303) (lf 17047683198) (lf 105015240155303) (lf 105015240155303)) (node (lf 61028331806735) (lf 138000521592844) (lf 61028331806735) (lf 61028331806735)) (node (lf 15638077617) (lf 9002947938064399990804) (lf 15638077617) (lf 15638077617))) (node (node (lf 1187857) (lf 86871082516496) (lf 1187857) (lf 1187857)) (node (lf 65424767508519) (lf 1008911876090232872) (lf 65424767508519) (lf 65424767508519)) (node (lf 1549291054145634376) (lf 828753601303609382) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 16712130805) (lf 7674728331454972461094) (lf 16712130805) (lf 16712130805))) (node (node (lf 1237141) (lf 954842291477528592) (lf 1237141) (lf 1237141)) (node (lf 4094074925) (lf 9298113871936450363438) (lf 4094074925) (lf 4094074925)) (node (lf 942187) (lf 1130538762373087342) (lf 942187) (lf 942187)) (lf 3326217)) (node (node (lf 127005875364007) (lf 100067638165556) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026937276964839556) (lf 9298167929425630068808) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16712016073) (lf 792716007318929422) (lf 16712016073) (lf 16712016073)) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3490139) (lf 1138821) (lf 1138821)) (node (lf 7181017131) (lf 139650191573046) (lf 7181017131) (lf 7181017131)) (node (lf 7047028745) (lf 138555109113934) (lf 7047028745) (lf 7047028745)) (node (lf 15906726061) (lf 828759097989333006) (lf 15906726061) (lf 15906726061))) (node (node (lf 2885804043) (lf 11677491246) (lf 2885804043) (lf 2885804043)) (node (lf 11879686289) (lf 7896071241543333707806) (lf 11879686289) (lf 11879686289)) (node (lf 15101206733) (lf 1130493676355878932) (lf 15101206733) (lf 15101206733)) (node (lf 136905641320629) (lf 8560172038198548529174) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 11879456905) (lf 7822131135164449013776) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651925142) (lf 1144030862041055272) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728667) (lf 129754184507500) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675216444) (lf 1071964475265761348) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 10551960982613777399830) (lf 117658348077086) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12953575607) (lf 1117015864970575924) (lf 12953575607) (lf 12953575607)) (node (lf 7315693605) (lf 9002758780282980319240) (lf 7315693605) (lf 7315693605)) (lf 3359007))) (node (node (node (lf 2483200005) (lf 3260777) (lf 2483200005) (lf 2483200005)) (node (lf 11068532865973856010252) (lf 138551887888456) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 1679437) (lf 138004682096667) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 8559964871516177481748) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 112709673787525) (lf 14227767363) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638464533) (lf 9371954882630858309662) (lf 31339638464533) (lf 31339638464533)) (node (lf 7852433477) (lf 138000521674774) (lf 7852433477) (lf 7852433477)) (node (lf 9298276040563618382004) (lf 1062946280089419812) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12147925139) (lf 6715398548333900709904) (lf 12147925139) (lf 12147925139)) (node (lf 1116998273120780468) (lf 8265006130714777223212) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1135030266232471756) (lf 1130537659237564472) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 2089213) (lf 8707908139066776682552) (lf 2089213) (lf 2089213))) (node (node (lf 417827) (lf 2031656) (lf 417827) (lf 417827)) (node (lf 1581247) (lf 9371954895824997842998) (lf 1581247) (lf 1581247)) (node (lf 7449944167) (lf 6789041407241773760524) (lf 7449944167) (lf 7449944167)) (lf 3375405))) (node (node (node (lf 1543577607) (lf 3252619) (lf 1543577607) (lf 1543577607)) (node (lf 8707709976289488437388) (lf 123159530176596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 1130517864806744072) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040927409) (lf 1098975076034707476) (lf 16040927409) (lf 16040927409))) (node (node (lf 81604190059559036492267526) (lf 105564055535656) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915996881045) (lf 900818886352863272) (lf 103915996881045) (lf 103915996881045)) (node (lf 1761367) (lf 882795697320525860) (lf 1761367) (lf 1761367)) (node (lf 136905775308983) (lf 9003056033251550101540) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10671546503) (lf 864770298527350800) (lf 10671546503) (lf 10671546503)) (node (lf 2056383) (lf 1116998272381616174) (lf 2056383) (lf 2056383)) (node (lf 1585320401457348688) (lf 1062977065811017832) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3195139)) (node (node (lf 1026919682161262724) (lf 98967723868206) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125907840344261) (lf 1135043458425126976) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 7231952416195958210572) (lf 1908841) (lf 1908841)) (lf 3391803))) (node (node (node (lf 22541129293831) (lf 3441023) (lf 22541129293831) (lf 22541129293831)) (node (lf 131403519221903) (lf 900806791724859422) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920488879407095822) (lf 1130531059214909452) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 7986913395) (lf 9076861015148939018260) (lf 7986913395) (lf 7986913395))) (node (node (lf 44531361882121) (lf 98965710602256) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633159703) (lf 963880277192015912) (lf 65424633159703) (lf 65424633159703)) (node (lf 189122443133000) (lf 1130517866820010022) (lf 189122443133000) (lf 189122443133000)) (node (lf 16712130745) (lf 9002893904764476096550) (lf 16712130745) (lf 16712130745))) (node (node (lf 1515671) (lf 1117009265484791824) (lf 1515671) (lf 1515671)) (node (lf 12953559213) (lf 7896026217641687826484) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 6051171642093026263048) (lf 1925349) (lf 1925349)) (lf 3211535)) (node (node (lf 1035927981061849222) (lf 12080234548) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503908999) (lf 1144026463994495052) (lf 15503908999) (lf 15503908999)) (node (lf 7449960491) (lf 8559964868217642598414) (lf 7449960491) (lf 7449960491)) (lf 3391821)))) (node (node (node (node (lf 1335431) (lf 3473761) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 116561118134336) (lf 15772000427) (lf 15772000427)) (node (lf 15638077641) (lf 1144050659022061652) (lf 15638077641) (lf 15638077641)) (node (lf 15906676941) (lf 7674674275065304383502) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476787339) (lf 12214362166) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 8265042151815214858270) (lf 3691421747) (lf 3691421747)) (node (lf 1008921229187940496) (lf 828747553519894548) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 139104933028069) (lf 9076861016248450646038) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 7674638247921714299016) (lf 783705503087001616) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 1515577) (lf 1144037459110920232) (lf 1515577) (lf 1515577)) (node (lf 1810525) (lf 134152231018612) (lf 1810525) (lf 1810525)) (node (lf 16980549821) (lf 1099005864239333480) (lf 16980549821) (lf 16980549821))) (node (node (lf 12819095695) (lf 139648580960286) (lf 12819095695) (lf 12819095695)) (node (lf 17114325175) (lf 9372080995515052818484) (lf 17114325175) (lf 17114325175)) (node (lf 15906709733) (lf 1044931879700856840) (lf 15906709733) (lf 15906709733)) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3244397) (lf 10000343173) (lf 10000343173)) (node (lf 103915728511141) (lf 117661435084876) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 1130485978969063432) (lf 44535388872717) (lf 44535388872717)) (node (lf 13503584176538181550126) (lf 7231862348601457147924) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 918813498284261508) (lf 15033720928) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 93089501971846011145191444) (lf 954857684640038952) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 102762974726246480931749908) (lf 1130531059885998102) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023543) (lf 8560118002699601379364) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 9297942718657935556624) (lf 14295408773) (lf 14295408773)) (node (lf 516139) (lf 9298167914032467279916) (lf 516139) (lf 516139)) (node (lf 6510338079) (lf 1130531062973005892) (lf 6510338079) (lf 6510338079)) (node (lf 2089185) (lf 9003074065242245660740) (lf 2089185) (lf 2089185))) (node (node (lf 1466531) (lf 98967589650476) (lf 1466531) (lf 1466531)) (node (lf 1581233) (lf 8265042170506912530496) (lf 1581233) (lf 1581233)) (node (lf 7449927719) (lf 8707529812508821061644) (lf 7449927719) (lf 7449927719)) (lf 3359023))) (node (node (node (lf 2617434119) (lf 3187075) (lf 2617434119) (lf 2617434119)) (node (lf 34637770711055) (lf 123159664394326) (lf 34637770711055) (lf 34637770711055)) (node (lf 130305886822541) (lf 1130533257969762312) (lf 130305886822541) (lf 130305886822541)) (node (lf 1941737) (lf 8707691946493453205524) (lf 1941737) (lf 1941737))) (node (node (lf 96217938911371) (lf 810742501865848876) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936804533563976614036) (lf 900819985864507432) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430134423) (lf 1130531060825522212) (lf 14430134423) (lf 14430134423)) (node (lf 140204310323415) (lf 936845490657034278) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 14429642887) (lf 900799095546380304) (lf 14429642887) (lf 14429642887)) (node (lf 1400987) (lf 8265042160611307880494) (lf 1400987) (lf 1400987)) (node (lf 843877) (lf 1130538761970434152) (lf 843877) (lf 843877)) (lf 3350935)) (node (node (lf 56628003282983) (lf 112161863598126) (lf 56628003282983) (lf 56628003282983)) (node (lf 125907571875973) (lf 9298077857433082495048) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282128667113555558440) (lf 9076861010750892507148) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3408193))) (node (node (node (lf 9740205138888510980100) (lf 10939924496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7010555477762724118670) (lf 1144001175226744862) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523155985) (lf 1130538755796418572) (lf 44535523155985) (lf 44535523155985)) (node (lf 16443662515) (lf 792724803948953622) (lf 16443662515) (lf 16443662515))) (node (node (lf 79724190736521) (lf 112159850332176) (lf 79724190736521) (lf 79724190736521)) (node (lf 101717107957927) (lf 1144024264971190312) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608356753915930) (lf 1130533259983028262) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16712016057) (lf 9002947947960004640806) (lf 16712016057) (lf 16712016057))) (node (node (lf 12416360585) (lf 1144050654458658832) (lf 12416360585) (lf 12416360585)) (node (lf 1135012671898681516) (lf 9298023803242437673012) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990887) (lf 8559928836122088685576) (lf 1990887) (lf 1990887)) (lf 3457297)) (node (node (lf 57727112241189) (lf 16644472884) (lf 57727112241189) (lf 57727112241189)) (node (lf 126458200129670) (lf 8265105227498765598796) (lf 126458200129670) (lf 126458200129670)) (node (lf 16040943819) (lf 6125057700878335901710) (lf 16040943819) (lf 16040943819)) (lf 3539279))))) (node (node (node (node (node (lf 548869) (lf 3211609) (lf 548869) (lf 548869)) (node (lf 57728185999397) (lf 112162400469046) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 136353669611598) (lf 44535120437257) (lf 44535120437257)) (node (lf 68726792478765) (lf 792724803412082702) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 9731907719) (lf 918813493921603600) (lf 9731907719) (lf 9731907719)) (node (lf 8781505959233624260750) (lf 8264925058224903012382) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750395921) (lf 1130511268139532302) (lf 53331750395921) (lf 53331750395921)) (node (lf 2007157) (lf 936845489583292438) (lf 2007157) (lf 2007157))) (node (node (lf 11879456911) (lf 16644177936) (lf 11879456911) (lf 11879456911)) (node (lf 135802102669463) (lf 116553870327848) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810587) (lf 138001058758712) (lf 1810587) (lf 1810587)) (node (lf 2072827) (lf 936849889374634040) (lf 2072827) (lf 2072827))) (node (node (lf 1302683) (lf 98966650126366) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 8265060178308352278580) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 8560027915313891016712) (lf 1876069) (lf 1876069)) (lf 3277077))) (node (node (node (lf 872488965) (lf 3195235) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 139650862661696) (lf 1417261) (lf 1417261)) (node (lf 1044949476249731208) (lf 1144050659156279382) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 139104127590605) (lf 9002893891570336563214) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 42334217707533) (lf 13422362691) (lf 42334217707533) (lf 42334217707533)) (node (lf 16308936883) (lf 1008893184392675358) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 1130531059751780372) (lf 16309215443) (lf 16309215443)) (node (lf 136905641074869) (lf 8560036937906308562980) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7748434236364146507923) (lf 954842291477217296) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423445291048) (lf 7084360466799689891884) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 8389369941) (lf 1130511270958104632) (lf 8389369941) (lf 8389369941)) (node (lf 14093884496544902529118) (lf 7674728341350577111096) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1581201) (lf 12885426216) (lf 1581201) (lf 1581201)) (node (lf 1581121) (lf 8265042165009354391606) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 8560172030501967134728) (lf 15906676933) (lf 15906676933)) (lf 3162407))) (node (node (node (lf 13221601413) (lf 3342703) (lf 13221601413) (lf 13221601413)) (node (lf 130304812884133) (lf 14227767374) (lf 130304812884133) (lf 130304812884133)) (node (lf 100344827939109294114947084) (lf 96767426232328) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 6789149498030877360148) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1171471) (lf 16912449603) (lf 1171471) (lf 1171471)) (node (lf 99517816152213) (lf 900815587817930792) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 747687700647411739) (lf 134704470204565) (lf 134704470204565)) (node (lf 13798700558169410289718) (lf 8781532974780047196196) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 30238650327059) (lf 1116991673298485264) (lf 30238650327059) (lf 30238650327059)) (node (lf 1548467) (lf 7084369475098456277038) (lf 1548467) (lf 1548467)) (node (lf 6375989279) (lf 1044949473161969744) (lf 6375989279) (lf 6375989279)) (node (lf 2072801) (lf 9076870070726705397868) (lf 2072801) (lf 2072801))) (node (node (lf 88255274414894044026257412) (lf 11543363628) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 46734412161093) (lf 1008911876090347584) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638257831) (lf 7674584201973245181964) (lf 15638257831) (lf 15638257831)) (lf 3424565))) (node (node (node (lf 10134610055) (lf 3441021) (lf 10134610055) (lf 10134610055)) (node (lf 11142328850567594819598) (lf 138553498501216) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8707854107422429315212) (lf 738675560435449868) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906513073) (lf 8781532965983954173972) (lf 15906513073) (lf 15906513073))) (node (node (lf 783713206245908618) (lf 98966985883700) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 9002857885867424645268) (lf 105558351282216) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6510272597) (lf 1130538757407031332) (lf 6510272597) (lf 6510272597)) (node (lf 9372063017957968363702) (lf 7674674288259443916838) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118208171532423) (lf 1117004867438215184) (lf 118208171532423) (lf 118208171532423)) (node (lf 4362575925) (lf 136351119425582) (lf 4362575925) (lf 4362575925)) (node (lf 942183) (lf 1108015261108060268) (lf 942183) (lf 942183)) (lf 3178761)) (node (node (lf 88859811120682653817520134) (lf 16644423726) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 954875284611965060) (lf 9298113886230101524552) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 16712016101) (lf 9002677718788222386190) (lf 16712016101) (lf 16712016101)) (lf 3547567)))) (node (node (node (node (lf 155659) (lf 3342681) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (node (lf 7047094345) (lf 1144031961552699470) (lf 7047094345) (lf 7047094345)) (node (lf 13429788191944845590572) (lf 8560036925811680657422) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13490069641) (lf 548904) (lf 13490069641) (lf 13490069641)) (node (lf 12953460911) (lf 1116991674238009374) (lf 12953460911) (lf 12953460911)) (node (lf 12396644407632368042000) (lf 1130533258372415502) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 68727329169461) (lf 1098975076168925206) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 114908697043081) (lf 6641539514444890226704) (lf 114908697043081) (lf 114908697043081)) (node (lf 135801968320663) (lf 139646433083432) (lf 135801968320663) (lf 135801968320663)) (node (lf 1826971) (lf 138002669371472) (lf 1826971) (lf 1826971)) (node (lf 2072701) (lf 1107986675215024184) (lf 2072701) (lf 2072701))) (node (node (lf 34636696838159) (lf 112160789856286) (lf 34636696838159) (lf 34636696838159)) (node (lf 4228243487) (lf 1135006070466002996) (lf 4228243487) (lf 4228243487)) (node (lf 7047258149) (lf 6789149491433807593480) (lf 7047258149) (lf 7047258149)) (lf 3277079))) (node (node (node (lf 1409392645) (lf 3178857) (lf 1409392645) (lf 1409392645)) (node (lf 11068532865973856059428) (lf 117661166649416) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 13758980235) (lf 137997836312584) (lf 13758980235) (lf 13758980235)) (node (lf 9298226494919463764140) (lf 792716007721582612) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112709673787531) (lf 1335374) (lf 112709673787531) (lf 112709673787531)) (node (lf 1482805) (lf 9298122870339612098590) (lf 1482805) (lf 1482805)) (node (lf 5704933445) (lf 1130537656821645332) (lf 5704933445) (lf 5704933445)) (node (lf 134705544077493) (lf 882802294994272292) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1243039680132456466) (lf 774698305979777040) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 16711622839) (lf 9297969755648862617644) (lf 16711622839) (lf 16711622839)) (node (lf 14832804045) (lf 1062950677531951160) (lf 14832804045) (lf 14832804045)) (node (lf 17114783983) (lf 9076680890955053170744) (lf 17114783983) (lf 17114783983))) (node (node (lf 303139) (lf 14227767336) (lf 303139) (lf 303139)) (node (lf 175926223028284) (lf 1117009268034928694) (lf 175926223028284) (lf 175926223028284)) (node (lf 15369543845) (lf 9003056017858387312648) (lf 15369543845) (lf 15369543845)) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 3277173) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707655931444491223180) (lf 16912449614) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886871693) (lf 882790748243132424) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040960209) (lf 8707610881700160389140) (lf 16040960209) (lf 16040960209))) (node (node (lf 43433863553039) (lf 94568939094056) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702859493557) (lf 1135002771930857512) (lf 134702859493557) (lf 134702859493557)) (node (lf 1098995421161226388) (lf 138000521789476) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204444672183) (lf 9002947946860493013028) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10671546515) (lf 7822239221555506102288) (lf 10671546515) (lf 10671546515)) (node (lf 1564851) (lf 864786791201767470) (lf 1564851) (lf 1564851)) (node (lf 14967038111) (lf 1130534362313244752) (lf 14967038111) (lf 14967038111)) (lf 1144052860462039232)) (node (node (lf 810742502000967812) (lf 16644407340) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 97926681115941660810297348) (lf 1117015865775882304) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 2023655) (lf 828759097855115276) (lf 2023655) (lf 2023655)) (lf 3277113))) (node (node (node (lf 1237127) (lf 3359103) (lf 1237127) (lf 1237127)) (node (lf 97318524477583) (lf 139654889193596) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920488879407095882) (lf 1130504670935449612) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 1712305) (lf 8707908119275567382548) (lf 1712305) (lf 1712305))) (node (node (lf 9346855575561) (lf 9664004112) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424767508503) (lf 1144019866924613672) (lf 65424767508503) (lf 65424767508503)) (node (lf 1549291054145634376) (lf 1130504672680280102) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 136905775554793) (lf 8560172046994641551398) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10134659209) (lf 136349106159632) (lf 10134659209) (lf 10134659209)) (node (lf 8389107765) (lf 9298167915131978907694) (lf 8389107765) (lf 8389107765)) (node (lf 942147) (lf 6051162634893771505672) (lf 942147) (lf 942147)) (lf 3195149)) (node (node (lf 127005338427527) (lf 105565196386356) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503909065) (lf 1144050658216755272) (lf 15503909065) (lf 15503909065)) (node (lf 1117020816129425608) (lf 6789077437138304417806) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3260741)))) (node (node (node (node (lf 1204357) (lf 3318163) (lf 1204357) (lf 1204357)) (node (lf 7181033515) (lf 109964048269376) (lf 7181033515) (lf 7181033515)) (node (lf 14027399365) (lf 139654620758094) (lf 14027399365) (lf 14027399365)) (node (lf 139104127639757) (lf 882802293517877262) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9597722763) (lf 12080930868) (lf 9597722763) (lf 9597722763)) (node (lf 12953460881) (lf 8265006123018195828766) (lf 12953460881) (lf 12953460881)) (node (lf 14027432081) (lf 1130494775867523092) (lf 14027432081) (lf 14027432081)) (node (lf 139104664576213) (lf 8707745990788493377558) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14026940553) (lf 1116979578670399504) (lf 14026940553) (lf 14026940553)) (node (lf 9076626847213796245654) (lf 136353803845672) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056395) (lf 138004548419692) (lf 2056395) (lf 2056395)) (node (lf 14020088513050138345532) (lf 1098986073030033476) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 10551960982613777399822) (lf 123155906297886) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953575599) (lf 9298167918430513791028) (lf 12953575599) (lf 12953575599)) (node (lf 7852564549) (lf 828759097586679816) (lf 7852564549) (lf 7852564549)) (lf 3408159))) (node (node (node (lf 4630683653) (lf 3309929) (lf 4630683653) (lf 4630683653)) (node (lf 97318390292645) (lf 139651399532616) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928551710789) (lf 1130480481410842632) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538450182190) (lf 8707538824106122330132) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 112711552868493) (lf 14362001443) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864357) (lf 1135043456143425566) (lf 64325255864357) (lf 64325255864357)) (node (lf 5704818709) (lf 828747553654112278) (lf 5704818709) (lf 5704818709)) (node (lf 9150688575524852891828) (lf 1098975077108449316) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14295408787) (lf 7084333429808762830864) (lf 14295408787) (lf 14295408787)) (node (lf 516157) (lf 8265042159511796252716) (lf 516157) (lf 516157)) (node (lf 6510338135) (lf 1130538758749208632) (lf 6510338135) (lf 6510338135)) (node (lf 17114833089) (lf 9076861034940148318264) (lf 17114833089) (lf 17114833089))) (node (node (lf 1351843) (lf 16912449576) (lf 1351843) (lf 1351843)) (node (lf 12953526449) (lf 1144050657008795702) (lf 12953526449) (lf 12953526449)) (node (lf 7986815079) (lf 6124985642184786214924) (lf 7986815079) (lf 7986815079)) (lf 3391789))) (node (node (node (lf 2617319431) (lf 3277175) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 16644735060) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 1044920334828765192) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958097) (lf 7231952420594004721684) (lf 1958097) (lf 1958097))) (node (node (lf 81605370723237347941498886) (lf 109955995164712) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 134702859460773) (lf 954862082686615592) (lf 134702859460773) (lf 134702859460773)) (node (lf 7986667603) (lf 936838892849070116) (lf 7986667603) (lf 7986667603)) (node (lf 140204310421719) (lf 9076861023945032040484) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 12282224791) (lf 7822284257551779889168) (lf 12282224791) (lf 12282224791)) (node (lf 1466539) (lf 9371810776238875213870) (lf 1466539) (lf 1466539)) (node (lf 15101305041) (lf 1130533264412213352) (lf 15101305041) (lf 15101305041)) (lf 3219847)) (node (node (lf 8412526040113556504708) (lf 100067235512366) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 1144050657679884352) (lf 112713432342661) (lf 112713432342661)) (node (lf 1621353597059760200) (lf 7674674273965792755724) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3506491))) (node (node (node (lf 40133315338247) (lf 3473791) (lf 40133315338247) (lf 40133315338247)) (node (lf 96218744414351) (lf 86866653413406) (lf 96218744414351) (lf 96218744414351)) (node (lf 12322920488879339945998) (lf 1062934733606715404) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7986896947) (lf 792723704437309462) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035389073414974177288) (lf 100065222246416) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 93694038668630720082395158) (lf 1008916274136809512) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 189122443116616) (lf 1044926383417786406) (lf 189122443116616) (lf 189122443116616)) (node (lf 16712114409) (lf 8560226090190170095654) (lf 16712114409) (lf 16712114409))) (node (node (lf 12416376969) (lf 9298113855443775946768) (lf 12416376969) (lf 12416376969)) (node (lf 12685058221) (lf 8264961099116549947444) (lf 12685058221) (lf 12685058221)) (node (lf 1990885) (lf 6124958618387998687240) (lf 1990885) (lf 1990885)) (lf 3244303)) (node (node (lf 8486322024707295297670) (lf 116560312827956) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 15436792008) (lf 1117009269511323724) (lf 15436792008) (lf 15436792008)) (node (lf 16040960235) (lf 8781325797102559870990) (lf 16040960235) (lf 16040960235)) (lf 3490125)))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 1204363) (lf 1204363)) (node (lf 11745452171) (lf 117660629778496) (lf 11745452171) (lf 11745452171)) (node (lf 14027399305) (lf 9372081013107238862932) (lf 14027399305) (lf 14027399305)) (node (lf 15906676909) (lf 8560117990604973473806) (lf 15906676909) (lf 15906676909))) (node (node (lf 13624270987) (lf 12886237248) (lf 13624270987) (lf 13624270987)) (node (lf 3557187603) (lf 8265060166213724373022) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 1130504671472320532) (lf 5839167571) (lf 5839167571)) (node (lf 139104933028053) (lf 792724804888477732) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1204243) (lf 864770297587630096) (lf 1204243) (lf 1204243)) (node (lf 35737953558581) (lf 138555109113896) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510321749) (lf 138005085290612) (lf 6510321749) (lf 6510321749)) (node (lf 9335178535360133824700) (lf 1099008063262589036) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140077751713934) (lf 11543085096) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 7379562420672666271798) (lf 12819226783) (lf 12819226783)) (node (lf 16443580645) (lf 7674674271766769500168) (lf 16443580645) (lf 16443580645)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3260781) (lf 11074084997) (lf 11074084997)) (node (lf 97318390243469) (lf 123158993305676) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162573) (lf 738675560167014408) (lf 59928820162573) (lf 59928820162573)) (node (lf 17114718443) (lf 7674584206371291693076) (lf 17114718443) (lf 17114718443))) (node (node (lf 7527046280383705464964) (lf 15033172035) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 93091568025198314593337380) (lf 1008900880973791272) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 134704470319301) (lf 1062934734277804054) (lf 134704470319301) (lf 134704470319301)) (node (lf 69826975260759) (lf 8707691955289546227748) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 14295670933) (lf 9371729694952907980816) (lf 14295670933) (lf 14295670933)) (node (lf 516123) (lf 9371954890327439704108) (lf 516123) (lf 516123)) (node (lf 6376054863) (lf 1062957274601717828) (lf 6376054863) (lf 6376054863)) (node (lf 2089153) (lf 9076861041537218084932) (lf 2089153) (lf 2089153))) (node (node (lf 1351717) (lf 100067101294636) (lf 1351717) (lf 1351717)) (node (lf 565315) (lf 1117002671636152384) (lf 565315) (lf 565315)) (node (lf 7986798631) (lf 8781316788803793485836) (lf 7986798631) (lf 7986798631)) (lf 3408175))) (node (node (node (lf 9597689991) (lf 3219847) (lf 9597689991) (lf 9597689991)) (node (lf 61026049777679) (lf 16644751446) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854109071898132676) (lf 1130534357481406472) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906709713) (lf 8781478922788425629716) (lf 15906709713) (lf 15906709713))) (node (node (lf 96217938911367) (lf 918828892922937388) (lf 96217938911367) (lf 96217938911367)) (node (lf 9002857885867424759972) (lf 1008906378532012072) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16577716439) (lf 1062939682415673380) (lf 16577716439) (lf 16577716439)) (node (lf 140204310323383) (lf 1044931881714122790) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 14429905047) (lf 7822320286348798918672) (lf 14429905047) (lf 14429905047)) (node (lf 2056363) (lf 9298059828740921819182) (lf 2056363) (lf 2056363)) (node (lf 942181) (lf 1071986464089030764) (lf 942181) (lf 942181)) (lf 3482023)) (node (node (lf 30239724199943) (lf 11677581358) (lf 30239724199943) (lf 30239724199943)) (node (lf 125908377247941) (lf 954873077803106376) (lf 125908377247941) (lf 125908377247941)) (node (lf 1621353597059530792) (lf 5534689832924518449166) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3440961))) (node (node (node (lf 79791760605864921497911300) (lf 9664225296) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8781505959783715651750) (lf 7527046288075924013086) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412361) (lf 747682759824424974) (lf 53331750412361) (lf 53331750412361)) (node (lf 16577880275) (lf 7231871356900223533078) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956877) (lf 9664315408) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669491) (lf 112155421147176) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827037) (lf 1130534359494672422) (lf 1827037) (lf 1827037)) (node (lf 1121531563521933496) (lf 8707908129171172032550) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1515657) (lf 9372080975723843518480) (lf 1515657) (lf 1515657)) (node (lf 1564735) (lf 7822320306140008218676) (lf 1564735) (lf 1564735)) (node (lf 1892515) (lf 6125057697579801018376) (lf 1892515) (lf 1892515)) (lf 3490065)) (node (node (lf 31338833174537) (lf 138550545711156) (lf 31338833174537) (lf 31338833174537)) (node (lf 15436791942) (lf 9298167931624653324364) (lf 15436791942) (lf 15436791942)) (node (lf 16040943787) (lf 6789140487533087719438) (lf 16040943787) (lf 16040943787)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p28256 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17342c24fd381d21d9a3cfc07f0f3e3f1e42f87689f5303a4417426d803609b269ac21904f932be69a82b5195d3e56433880390b6200a7c9c04107d519fe2c2870b0cfe146a7a9c1af1f3e071a77ec38307553bee1b587129ddb0efc1e64ee185da2b72747c1af03851c4e38187128cf71c2c33d4405877e163420283cc8cf719ec28d4e8d856a163c01a81c49d17163420485dc888b10ac2908444818b05642a7819e8183030400a80c49d1314bc1e984609d0f06141c780d3032d3a061c18f528d531aa434b85849c8b0dc430587169c5f0dac29185371c1b15541d78e07903e20843f14df984320a241414df78e0e14c434f871e9beb06dc01f85ad05a607526f9c04b07cd37c6254801b0eaf13942e783fa8eab00443ab87549bdb17f4219478980de1e226f4c5550e5a378643788188f13138c2e783fe8eb70e84398412d8b1e070a005c1b9060607d2004c00901ea015402b805300a2002c7438e811be6377a03bc75b0f11002e02b800b001201543378e7c801701dc004800b00a2014c02a812d1bbf174c3d2c1b903e504b613782711bed01de00585d30372002402a805300a237b4746827b03e5002e2e981b900a2002c0f94075862a139415184a10285002e096826f001201d403b805500a63e543d2830502f60cbc6fd8ddf15f216ec20e84171bea37c425b800a8f4b04b413780090ba606e403a807700aa014c03980511f5e0fec6fa84170b6a06046f8800b0f4a12d46f48df9009216b416d81d4825b174c004805500ae01447e38faf07fe105c74484d5025a3a12261c2db028504b6004805500ea01dc2da81b91f26002c3d2812d088612d473b8e2f1d163a3c02482db0b4a075225fc4bf0986146a679c553035932060dc85c703e5157e16486fe88a31b1c2af85dc84db007c071400b801a00047ea40099fce03d403a807700ae014c703826d1c1a05d40b68e4b01da0024005427385560d8a010c52f08c9002e0cc8ee700a23f5c1ff80e304e609d42b9857f0b9e171400a801f1df63bdc0b5845106263a9415181d4801305d4773816d1c9603b426a812d1dda137427084d5033233d467980511fae038c7e7826b04ea0054010851b1df6002477e8ef90c023ea4228800b1d4a19cc2d7858507de0faa136cfe700a6015c722816d1bc23b8413644498d4e1bfa136c05300ae31fc640807500ee03b40288faf08920ffc7078e0b0b9609b2770cfe700a6015c722816d1bc231fc640807701da014426a812d0892382a722ce07077a03b40cc8fd09c0f05b47f380f500ea01dc076805700a6014476e8e451c0e12dc7d78edf1fa604b477084d51fb53d4e1b583ae8f9b3f643e6400b8b6a003400585f30b1215c47a985de9fcf01447ca85d302be0ffa7f2ca411fbf029c4e747318e121cc23e7c8450f9d155e0db804d0045114615a800b000216d42c78fde8893105c1fd83f90ae615ec27084dd08a2146c2248433002a0fa2228c55708a212727f1c5a708b20f927d4cef70832384277ec5a708b20fb2004c4ad0986002415c8efc9c0f3b6c6748e0719d6105c0cc80e31f9e0fec1fc80150ae6138426e83e907d614bc28d4f9580a23ea2004c00900023e523c2c85f0f09210642e88409fc30dcc0d648518eb621427efc5dd038a3f644184fdd8b5e01341f44fdb8b960ffa096c4b7001200040964f9582623e542794fd990be1e7a7ebc19901cd3ebe20e8e118b8a0fea3d2c5b50b1a002c0008faf0bba029c41c81c30ebb1d743d240a183160282136ce11096e3f4a134c26d04d20d8a7e9c00d000216342da8fd29fab16347e9c5dd1f1e0f3a096c4f3100e217c3c2812c9fa3156c0d6480b908a202a7e7c09f01c537ce6f9826f1d013f362e585d304fd3efe07681ac8f2b3efc3ca4fcb8c620a0a3b2c7650f293d8e0dc81f48ff73d8c3fd4fc98e1207dc2e685d10e613f1e73e8fc58ba60fea7e1c5d103e93f060dc81f69f7f21c440c4fbd826e04f40114fbb84320a0a7dcc52f09953ede29185549f6b3e842aa4fb38ba60ffa7d8c1b90ba607da7d1c6251f453ebe2da8f928ff321c43fc4787908a1e1a41ec85510793eb633c86b089df3e5c2774f959f2a1e127d5c85f0fd53ea60dc8fa78ba607d27d2c83d10aa1fb27d1c49308c51d7e3af87fa8f6f21943db47658eca20642aa4fa190c6206a7cfc7f1102e1e8a7cec53308cd3e6e1ba8f7c9f3313cc7cbc7eb1f2b217c4034f93801a00042c683cd1f2317747c7c7eb10be20c27c6c1870316038a7c5c7c710b6219a7c4c21904fd3e1e2b986e69f0b17243734f8386363e061ab82869eff06ec0de83629efb08641284f7b885e146a7bcc70706f618b438f4f778ebe1df407c4f759ed60eaa3bfc7e301f21d863b0877e8f8b21943e24f73817207241294f7185463db27b7c0cd0a8e3d727b6c21906ee0d8a7b5c8630fb93da62d583ea9ecf1e74074c85d0f4d039e073801901d13d963ed83aa904b21ec3f2c3ab0ec71d8c3f247538ea620942b84f619ec21cb27b1c84910ed3d8643b87c190921f023dec8710f793d7e25084cc90c721944314f5d830a0e141d781971eb71f6c7acc8710f293d5e43c879b90421e6a437c87110dd3d561bb824c9ea720bc42e88249ea30ebc7a7c86f10e21f6a1d9c5390a7a2aa21d8c5390aa90cde1d9833707613d360c2853d070a06527a5c42d08bd) (q (ReplayFast.packedGroup 6 0x3b3c25686730b560b3c38e86b8848738fc7648d85000e082c81941f5837207d40f982fd04d107de0dc904a800f361476484151b0a1eac752805703ee1f4471f90490f563a9476485b90bbe1f4471f8ec91b0a12ac3d58ea50b721314761804b03621354418882f106e217c42e88170fd61e2c3d3876b03ca02040418257000e000c80a80ed0486052a3e8cd850f563a9476485b90fa11eae0fb84ab09aa424c6c2471b877e163480e4451805a02020fbc4ab09aa3ac46c28ec90e36014402b805500a63a9473d8e030372174c271826f1da207dc174816908a21f643b6808301da00247fd8dc68e373b2c0b684ab1d923aec6c28e7b0e363b4446c85cf1d961eac7e1855d0bc13f0e76484c5212e3b0a3d5cec91b0a39ec25584d5105e20dc42e88170f161e9c3b590690f56406a46ccebb03723a9482388d90daa234a765cebb1b0a3b2425584d51c7e42443b6876b0fb2205c3d7818109c63b4404284510f573a94378c2e920f112ae25587ab02e21eac2558d8506063a9402b8d850de23b4471f8ec90b6e1f467e190908de31eac255905309561eac1838d851d92173c03786f100163b3c752858b0b72015c81b47ab9cf612ac3e88ea51b0a015482c8ec90b721db43b587d9102e20e43d785dd2032162c76887ab1d9d1f4681e84aa8f573b243d58ea50ed6205c3d7900f05d2173c37847ab8ba20c1437844ab8f5605b425544c5805a404c74544ab9b0a422c75280571d9216e475d8e3f21221dac40b87af010a3b442e784c4824b19ec28d812509551eae6c28ebb1d9239ec02a908b1d4a16e43d590688e37136484a44c58ed6205c3e8876d0fb220e476485dd2052161c2c58ecb1d9e19e4376871b0dd240e435944c1898a130284bc04b1d92177481485870b163b2c7678679098e40841f686170dda1ac27e1c76d0fb220e42ef430f80da06e41878fc2a12b0bbc84a84518b6e114225dc4bb079f0efc1e750718362079a834c1b10b7241a2121c243031a032c838503586f20d8a815c0ef00fd090e0768eb11b0a3b2400c902b048640d281cc2e9207141062d2904088a320e442c8450a1273b2420a81b91f4e0c0c17490931cf642563ec876d0f26406a849c85910723b2417483051da216dc228430383720c0a81ec1b91f4e0c1476884d9207942460148080a11f015c84781b91d49423e02b80551d4a39ec181c3031f4d423603583fea0971744825508b80e23eca82dc4df20b5422603784e307f9421e2f988278c7215c4421885f104d1eb602e87aca10b14bc266400f801e035a2b6c6390ada1b1a841c40107f537a629d8de89077217c41d45978b2e12ec348477390ba1dca840c7ad203d1f4e43887d3068541fe09084b7006e04c283ec4b909e541ee2e2842107f541e60dc8fa689a71b5418b44cf899e14042695077824212dc0a684f320eb1e4c3ec880ea0e70d5c13e50719ff6380a837c59f0bdd41b642e878aa0d7010c0a145638ac61574834c2eb03cd4176023905c810b06c4042504785da0bac8238ed0a0cf1fac25b885f100e13da832c5f30c21418e090814ca0c309bc640505f8afe008a82ec45d07d1116e22d844d0a35416e26d851aa0b305ec04080291c7d415e02180bca0ab217c3f59026a0a705c471f430d86120c341b150518fb22162428c85f104e15c23f8c8510fe1214e42e8852a09f171420c85a10bdd413604b810101c93f9e001814c810b16fc7f3408381060004042504b860a07d2820c6790e361ac2764d0411d9141260b88e7aa08f138c73d504584420d8a7e3cfc70fd5410e0169026a08319ac758503f8b8e002a81ec32f162d40ee0258180a0730abc1935035a06a01946c25035a06a080c0388ea4a06b105481a5017a02e1ec281acecb00a201c40378ea51cf616e481a8e3f206f00a48175035a06240ce0bd8ebaa06316e4175900f1f5240a2817c081205b1db43ec88390bb50f36285845e8487090c05f843508ba3b0c01683cca057004c00c85891d9616341218ec308ba02fa814c5890bb9409e1df8597096a0f3a7c9c41b1f2540960388fc4a047128427250218cf216ac2c2501f82f238fa80ec4b7079d406e02a814d0006020280cc2f5201d405e3ec88390bb1405601580271b8d404e41b80812023205c3b543198b9e01941fe4317862e0d3c18c40fd807603f47fc46fb8b3e1bec2f74e8d835e3a32807c1b1201540360d882ed0402079c3d5cfa90bbd1dde3d588550eed402e2dc805d03cd1bc633c86f10dd11eb60d8812105d6079c0a687ad0f1f21143c742e780d60fea171c2e7068e0b8a7d3c0711f4d2df60ac854f09c92c9e5978b7d06e22c9a597c36b06ce0da459746c58b6e162c33a85d7105e217442986c48d7706dc02281ce8d6b1aec2bb86b4a01312442968468a00f1c0c29480a71c8a182c119900590d21eee42487baa007084413241d78b5e075a260c4c10a35400604b80ba9fff19e43594ffd8cf216ac3594f6187320c422c1c5830045070e13287051ec100c60d780310456070a7fdc09701c13fe604b80be9fef1c24383874e9bf30e5c6fc487581ca086c04b825285f70bec43a87cb90b61f2a7fac5c90e5e1b9a7f9c24d04aa086c05e4ff1812e02f27f7c18b01793fb625186849097217c4254feb812e038a7f4c1bb0436008a7f3c2ed03cd213e422884e9faf0a8c1b14fd58372) (ReplayFast.packedGroup 6 0x3b2a0bbc11502ed08de11f81d282ef05dc7a281e780ca41ea0bbc237017e05dc0fe8ed7007e0194048841b03cd05de2dc8237017e38b402d81791cea411c76b803f02ee3cdc3c58f3f0b5e074c11f8ddd012600bc0b98e9d024215820bbc0bf1c5a05e473a8237208e3b5c01f85b900b606c46fa8f490972162c3c585dd1e7e20c42d7884b03a6075411f82af1bba1a44049802f0ade1d5409081771d39411e2dc805b006a163c8238e7b025a3cdc11385db105e03a40f28257076e0a62823c5b91fb220c42ed503f807e073a11bc2371e860464200903f1e8a102479f80650082024281fc2370f4319b47a142378802103c7a280fd80ca384205fd03f017e040c02f8d691ace03f476b803f0f423d141008f0303e609bc2b98fb103a60754151823d046e0d8c1cd80e68f43108405f810300be024401f8ed702fe3cdc07ec20703f23d146e38f02817f040c02f81791cea03f47a290411e7e00dc05f803f1dae166c0bf8f37056a07143d0878720fe411a05fc10300be024420080bea0830104212809081fb03f40bc8e750f163cfc02f8103008221c620d8090817f040c02f80bf1e8a108404840bf817e03f62d985b903e63c0a05fc0bf01fa21c47a140fd8206017c20f8090817f00ec081805f012202fc20d8f3e817f02fc76b805f0076040c04884012092410407e8f030b6607ca05fc05f0076040c04884012092025c11f80bf03a615cc1ea81f31e7e41047815049812e00ec08190491dae08fc05d5049840e40fa07ec0390b1e176c4188fab1fb23bb47478435044e03f2823c1731d3941062dc8865106220bc7d580e9102e39d40be816f1e6e1e9c74e487190e237720f3cf3f208238b402d85b902fe3cdc0f3878b05d639d40b78e9ca083080481fc17f1e6d40f62dc820303c911a602b82032121118e231850308d10f2e01b83caa07318943384fc184f617347e0485584f6215281bc02302c20382438c87110bd40ce1cd8314902b19d481386c7102a1fba818c2a305b940a61108584a03f3e3c2f0501d9062175a04cc0990449406e40b90159f1e175a806c43b08093b2e765848aa01712dc27943cb896e0f2a803c5890bad3fb62d383ec8f4f01743d34fc9a0ce205a7e2c52b09953f0e20085e09f533e5c1e44fa78a5a117a0f3c58d03cd3e0e09c81269ef3162c2ee485f8066217a7b8c0410b420fa2768c037204d216e42d8eac9d9f14bc265851108c13b3603188569d9720043f64ec9865e0c5a2f0c5e10aba177a3d4c063012115860d882eb0f4e08040f387a90ac21d52761c4c71ed13aee03283f89d63249423f89289d4b15440cf478f885e0282008c78f002139161cc8f8299af10f477648719f1e21962c685da90bf10f4202485d8b4e0fa23bbc0d70eee079242dceb304023a7a42bc27110ab17343d248498f0e0042422c5d307f920b62dc900c90570804818482986e2401a410c1b91f91158e02e8562825b06bc096481f8e063912222c47b0889065e0c281968e331c0c38c41c7835e071a0e2c1af03890f261df83c887970efc1e543d1877e0f420cac1850329064e0c2819283d306c40f441e1836207820f2c1b103c9078e0d881e28e531c14394472b8e0a1caa393c7050e4d1c5638187148e2f1c0c38b472d8e0a1cb240bc40919ad1f9e37690408f031f9c3c047d590421f523fbc821103d1f6641087f68ef31f643bc47718fb21dc23b6c7d90ed9203640b880c8f23205c3c847b390921eca3bec8490ef91f1e42d87c68eb321943ac434390ca0d0a3fac8650fe913f643884fc8f9321c43e44815908a215a400c85510011dbe42f876e8ea321743a84571905a15c2409c82b0ae12046414857089fb204427e47d5902a13f23acc81309f90d0e3ea834280231d6400847518ea200420ebc1b703ad3a363858fec8063165401840c5830e0312743c5471d0d39ee1038e8c801701b400541278312049a342c70b0d0908960dd822483e306e40f841d5836e07520e8c1b703a1074e0db81d28c031c3430042ad837a0ab20e7c1b7039d067e0c3819e8e3f1c1c38f4e3f8b9e4222701c06d207d371e03490609b0b01c47d84aeb8a663de212ac45507d1001e003817304a920e658b874d15d51ec60a780228f17102438e41e78b7206c412181e686330b2c1b141f380c606e413781f284ab1e2c003831900c61ec42e99082849f093c1a48254901f1b5437f47eb88360fea18cc78b06311eae27e83430f56205238dc4090e350c660038e7b1d4a017476485b91d761ec4100840121020c6400347b19cf6001c7648ebb0fd63a940d885b904020bac80587b10fb2203c41c8e8b0bba3b0c2c3841b1f2612b4279831989aa136418c8ed08fd7001c03285d307f63ac4003841b1d863b242c681b90ba6001c03281f304e23b342da85d71062217c3f58cd7203d336603283fa99af00dc38d48d98b960fea42cc0651f891f5e2d3905c8fa30e647b847ab90421f5a3d3c20120d11e4e217846485fb0bf41b1478b82fe001a3adc54d0eb51dae2fb85848e3b00dc7458f8f0e3519ce36390510f25090e7d485dc800f3b246c2800704163aec84782428957109c1fd42cfa0ea0532121c243000e3614764820b1d76080c752807103ee3b441818e7b09b2105475881b90ba616dc7d382e919ae33640fa906320ee1e4c76187d9101e216483e84f30d8e))) (q (q (ReplayFast.packedGroup 6 0x3f2e2d481d28f87031c7e542658f8609927c5c5a903a11f0e3cd87c2857f3e2c15f50db842208ca86cc60b0a521c6240fc529103d111e2158446a1af07ac7b050d58db21b7c869c61f0c2a1612868c3870e55433e1928efca19b0dbc3478714815b02cc05650cb864a0eaa864c855062d02b60568022a18f0a8c17050c58a161192861c5a707d543067ba8714a17f0eac7b58716a17b144423250bb827e133284ec36f213a1c5285cc5ab07d142de32283a104fe01a414150b5894a049a859c1fb1dbd42c612590af8b520752856c1db05f142ae0348022a1531894853c0b704a14296802822ea1470e4c3958f57032d42862a2842b0ff5427e31a872ca13b3e2c16047fb8e5a1fec239509b86ae093284cc4a10991425e1a8824ca12b1f5443c50938d861caa848c5cf19b1423e35e872a8fb31f6443550898b5a0742841c4330a3542060a286bd062941f60e881cf0ae6004c3d2507b87320bf41435077896e00dc7cc83cea09b168c81ac03f03a540ae35b86b1054640d224fc49f0f553f060348fc09f8f1e8c8088009801202023dfc5b900ae40f4838829d07120d0c3df82649e8f01ac46c4f45805242447e3871a90ab01a442a425d8b723a2a12cc58f005616e402987690ece3f64074812d038a40f4838829d06da096412e87b58fa61ed41194f378052102c80d4f21808a074a008c0111e413c0e3ed83ae9daf104c2ed4e9d8b5e3c0a6f6c0491e6d37762d7804d07d936c604d8dec8bff163c76b45df8bfe0892134c02b0101004632c80108157009c029902a8023004480888371d3a3d1c83b8f450b6a02ac2ef40119d3a09a46ee80ab002236c482680098012020a826ce9d002236c41348ddd004e02ac040502f80920b6c833502d85a60752781c04d07d53b5e816807e9d3b41dc7a28011082a36c2716c015086509a683b8f45002236c420a8f21002236c413480531c5a015c781805104de4132134d0771e8a3a7476b858f04d23d1c2da80ab002240bc6d84e9d84d202ac0088db11d3a38b4029808120f63c8274ec045036e09a483b8f45015600446d8809700d6008c08f80ff1fd6063484080810ece03a4836907d09aa058c0a58e9ca10300446d8805500ae3a7478181631f6541f603580111b6203941ff82570ba641f283dc045202220dc83d4f3f84be40f2134c0111b6200ac0168ed71e7e16bc790823f04d141f681e8f02a0f73d1c83b8f450b6a02ac11f81d30b0e177283bc66b1e413b0e0258ec2a0eb011c12a4f498b4241ea7a1c0ff200101ee3b3807a9e6f168c6b4c2d103a918f615b8d688c7718ec2b2863c9ceb01bc7084dc78b363bb20fac5bd004e03bc0fa4d698b320712640c13f05c11f3621686008f430a8c18a44bb8f9a0c9a1e5c2eb15b909a60088db1004a00ac0e98ed6848b16f402b80f303eb097c03f8fd303c902ae7a380111b6202ac01281f51e8a1e841228ddd008e01140218f3f1dae39d40fd859b1e063c846e38e2d00a619b47a180f300fa1da47d5901a848b3c840fa8f45004a004c0088db1048a3c0c0fd8ed7009a012479f8e75002236c42e2826901ea03bc7a18e2d083a0b9a134c0111b62015c03e87691f563ebc7a1843d079509160088db11b8e3204716825700a6024c077807d0ece1dcc13441f5804a004c0088db104123b5c0268049008a3cfc73a8ddd0b1a00446d8840d04123b5c790820b1e6e080c7818d691ace41d42e98e2d03ea014c077823d059a01f40e887690b5a3eac25d8f4881573d1c0088db11ad2359c1228ddd015641dc76b87a11e8a080c1058f031e6e41f479047a19e4200446d884110f4141de0088db1080208240fd8f451e0601c470840ab802236c40138d691ace41dc716805301de01f43b487670ede1dcc0558f450406082c1048f031e6e3c8476b907d80e2174c0fa823d059a073a055c0111b6203bc049805301563b5c0fd8f0300e2320412b826981ae11b47d78f42815700446d880270b46074c11380ab086a41ec79f843d04d23d0a83dc41907d141de0088db1004e41d47a282691e423d0c6e380f51e0607ec02b81ff1dae01f479b85a30ed207547d582d31e921bf482790271e7d41d603580111b62080c7818f2104de377a134c66d1e4109160088db1048a3b5c79082090cd63d12122c0111b6241d479b82451e06080c1345075802236c410582699e423d1411f9046848b35a46b38f21048a08fc0e986bb0ae615d416181f504d200640f8822506020d8a122c2cd048941a601b82b50389419e2d681d4a0c30a8c1cc8314a0bb132482cc4ff09c9414e2b983faa0a30ddc7be504b827e3d7a824c153024d411e2d181d2a08300e42cd901b056a1fcc3ae81c4a03712dc1e7401180223c82122c245039d3b2e2e385a310b33d8c3d281d50fa2074a0bbc5af03a900460bb8f0300c6004480d811910b23cfc2048ecaa0373d0c00881771e06018c20784031e8a3cfc640829120813b2e3368f4490b3010421180908ac316bc0e9401182ee3c0c7668f4700c605e473a80111bba00ec08680910836108479f8f450b6a02fe2c6901a802305dc781907905d2018c0bc8e75017e38b4049802f0ac2046420f884501221354020803f02be3cfc76b8e9d077e06bc02c8121002205322b0c1771e063b347a381791cea02fc7168f4308da03c442c841b08423cfc7a28817087a) (ReplayFast.packedGroup 6 0x337a0a3c4790a0e146422f8d3f0ad232340458cdf010a31dc0a38fef044e00ec62d80f3080e014c32a850f83f608241028cfb1aaa143c69746558b3600e43cf8e8e8bff3d9c747457984ea039a2b4c08518ee11e468a8101028e062c0c3806b051a03820a3c5190a0e062c06080bb008e117a045c08518ee01140c58d15047e044405d4085810a323468a806b010a32340c58187020e038a042c4790a32141c05184650312062c078808518b6051c67d856908da357c2e580650af20fec3298d3f084210f46aa808b00460454442408b807e4474045457980ca0104881841b0af20fa22b4cd15010a316c078811511fd051e0428c5b01e211e428c8507014611940dc80632206194c69f8ecd087a357c236811512c902160518085028e15760388008828f021401380f1012611e428c8507014611942b48d2f0aba357c23681470ede17fc32a820b1aaa1dd469f843d01511dd620c8fdc8cab11e428c8507014611940c4818b15fe10f469f80710aad17fe66f8205135915762ae80848a1f380c2e3850f0a2a01c488a4569810a143c28a91168abb09c488d41478eea014c23680d704ae446a042c02700a603c404984790a32141c051846519f606c40428cbf0ad207fc53a81fb1a5e345466f8ded1952051c090855d0eaa1dd432a80d708da357a2aec3bf0aba34fa2b4c41101563f4c04980f100a633ec3bb8d5f010a32fc05587691f5634542b4900f0b7f19546aa4569804e11e428c8507014611941758d2f0caa355442f8d3f0aba17fc66f455d8a0e145402685af1bba078681681d505a21332042ccfb004e014c2b4841101561da43b38fab03c203a483882e9010907862ae85b90b7e35546b38e3f0832335c69f408580a606240c3806f02d6138c008808503c11dde12f85bd08da1dda2b4ccfb03fe07860ba8d2e828f097c32a8d5e81ab06c43b980e903ca078406a8569028e1d422ffc1fb082616e42ff511d83fa337a563c549032d29d667d82031aa924e62c482030bb5197e332865f00d6002232fc9390cce193432f8187158e06b424c817f14e92b1e49c86670c9a197c08b849b14eb311c688835d06a60a0c6418415030e29d488d910a94eb2bcc56380d314e924e63328938a23701c46ef51198f761f8288bc0710ba60c0c88ac3ff222707dc272510f819e264249cc00900e20d743268353050644240bf811d1906343468c8ce908da097c49c510d830e06b2885cce9040634427b2ce871eb23d927e8c1871fa121264248130a2130024635806b190603bc0328c46a20315e401144238b4e01042119100a20f057c36a8314a20706240c580410045022e04588eea017057c0c04f679ece0792633c02b004e319a46fc5810c5d1dae2fb8fd48013194c63588df1a22402c6829107188e009c105841500121da48088fab1fb220dc8818d090b1a409c12e8e8b2216347467485b30b6a34842d2867903721dac68c51038312062c2ab9103199a008c2c781b90bba16e4674510791be344488388df1a22402c6828653221244340c4818b00454436020803f007a34246668c99040e4102884c409221e444a805c8df1a22402c0c4818b0046441e0db81b9199a33a40fe888ca017237c6888c6b0a1e14548868ce903ee34841818cb309ca402c2008844a0171364884900b02fe311a805d1070312062c1048ccd0aae01246848c991e6e3e5c8055109a20e44248855113880210242078d091a1a44462d39100a21b443420a8409188e443e0208d08a21b44342dc910718d6176c884c025106220dc7d5901122120024623510d83fa080c666803f188d442e2db85dca213010401e8d09102e3262883c58d0b1e34240268ccca20b07241255103809a012c6668e7b1931160e0c4818b0b05440622983e8a0bf08140404fc783fe020266ac1890316417a61fc75d0ae1237e32e865291b70bb4569465386ba0d2c12886531a2a31ac46d8d090082311c61f8401082a237a61fc041188e0134666822b004a143c28a8c3f041208140fd8d111a0a33a40fb8e031a42139465984d9139530fe7e3803091b731ac68a86530a32141c28a83c50886119c46d822b199a012464c84cb096e28ea46fce111a21236e2838519078a119c6358d1508860d2c1ae82511389233e467804d008230fa467cc4f007e3352329d1010ca60d2c1ae825103120d4c0c581871a2a31ac68c8ccd0456008c0dc827f19d2236c12f80eb1905194e1a5835d04a214640c48507031634546359101199a08ac46f8465004606e467488cf03fa194c68848df999a08ac0c4818b11be10fc2218d0d1a12008c0dc857919d20fa42118c4703f6233a880c189031606dc01150ff870a0eb246fc1890316237c01148db8312062c46d8022a1fb03b47c650fb89d6258287cc6130c3a161287bc523217d1f7e2a786d502d2139217bc38105ee0eb43e5c7cb0fbd17f638685fd0a3543d624983d7084d059e0b18167004543ce25084caa1e3087c14150ef8d321aac2c247818422033c3c050ed8afa15cc35b50eb884e17141ff4781872218d40e143398f02208a11ac5110a161392118c235067208c254dc53b0a7a2a6a754c5f908650a166c48ed304063aa2140c28506a20a0286fc6e121bd43a61d590e79e9e1caa872c7bd04c1438e2e881f0a1c312a409350df82be0c5286ec3930a921cb2158c2b10fa5)) (q (ReplayFast.packedGroup 6 0x16a412381d2831f109407e40ff8312062c04240eb85760712043c24303c901ee03380ea803b0074623808700f60194004407b831e03fc03d41f582e613920c7c0130076002207fc18b0176189405e401d80f6197400e405181fe3faa00ec07b003a014420087d7045101460288d10810b06dc022802280a300740288013008e010c0428d091932063c64180531e89063e07f81871fd5014600e818f04b207d42038085076e01fc029805083eb01ec0c580ed017607d47cf825480a3014403f43b780f61da47d5825480a306240c5805100ae008c63f80ff11010966203818f003a02140c580c31fde089c0768259025a1e8c808807f00ae014c07f8c7e84b301ec0c580c3049233320c7c01d031e01ea12ac43508ae117468684051a1107d6042807b044e09240968ccc831f062c012802d00563424666845d0492030a00ec01d001201c40c7806b0026021403d864f04aa07d46744255882e44420facd1918ce0024028910903ea1ebc808807f045334442068d0883eb16f40f2825f1905063e004806b00e20144042807b003a193c0558d191a1233a46418d1118d610340fa40ab882e063a00ec00900d601c4037801d010a01ec6748c831a2231ac6598d0d0b72009c2098245015634643b48767202217dc2e58fab01d220dc42f90191a1234848108f791a3906467da8716831f114c7ee408580f6063c32e808522160644052855c832334441048ccc810b021462340a5808a029203ec04d00f9063e332807a801f003c0a640d581aa315c62182011895060e3f8859681ab0354695820319d9035610581ff19ed02962d4824903a502160b98179010a02942108258810f042c0438008814b004c01d8661001102160bf8085007e029406a8d2b19b607e467b40d581aa081c1008cc881ab33440fe8cec814b00fc02080a501aa32dc64e8013007600240208d25004a1c6c3f4906d1bbe41e47d9826f05d21354642810980b2418a06ac013007e01cc1038c93119e1634204907709aa3eca052c34b06b20b746528d2b19b60ad469d8ca50a0e145426584b713ed02160bf8189031602946958d110106336c0fc808519ed02960bf80a501aa33a41008d0481ab06240c58084814b05fc0c4818b0106029410381fd010a33b2052c189031633441008cc9010b06e40318022810700fc03e40818312062c880407d84823f2a03dc0851a9601ec1db80d51a7e01f466f803900f610040428d4b083a35541048255010209540418ca900fa337c0428d4b00f610746aa820901aa34fc2cd8039035e0efc2008c330312060c0c387691f563f641e78eed038a04b42568525095e0abc1b6814320d6004c63b86530452029c21c80a50eaa0a7c0848c8d0ad223b40c7816d197d063e0c781910f5504260848f8c84ab020c65480851a96014402b805319f632342038f8d00860424329408380fa337c0428d4b00f610746aa820901aa34fc2cd80390802406c7a287f300a2014c3b68c8d21fa020a03ec0d51a7e01ec20080851a9609540098025008a00fc024865318b632a420e8d55102e11543f9876d08d201f467d80531bbe09bc646445584aa00fc62d8013008a31dc07680ef0ca909562ff807b010a352c12a83b7883e316a12ac0d51a7e16342ea81b700f610040c4818b005a101c0118a7500a23d1465480810ed23eac1e79043095a130c6b141138b5a40b206ac0851a96105c03dc1130eee044c2df83b71a7e044c00980851a9601ec2878c5b0056009c66f8c770b5e095203dc1130a320edc69f80851a9601ec07680ef08aa31da03dc79f010a352c68a807b0cda29d203dc79f022633ec1db8d3f00a202146a5877508aa31dc049888501aa01ea442c187121a034c492479f80e2044a3bbc06b19191dd60428d4b023634522ffcd55010a352c3368d14876f345408983b70a33019462d43b782260edc0388cfa876f044c1db85190b7f01bc65f43b7810a352c08d83b68a33051428c81d906a60d64697831103fe0f2a28cc50f0816316a287c0650227143c6aa85ff1a7e10240898c770a323e3464687750b7e316a3bac7750bfe34fc2838515007a132c65484b714591dd628c8f8d0312062c46c8777004517fe0c4818b0bfe008c3ba88d90eef32340dc8cfb06ba0d4c6af828704be224a3bac5191f1917fe0898c770a32143c6aa804118b63e3464684150b7f03bc47d45198b7e044e0428d4b0226143c6aa80851a96115469f85ff004a00ec022804318b6337c65482090e3602146a584551a7e1fcc3ae85191a5e34541dbc3b71fa117fe2878d55010a352c46c8d5f0b6a115469f858d0312062c66a80bb080e008c173822719f606dc6468cdf00b6097c01c81fd0bfd115602384551fdd1dbe1ae834b031602f40608045049919567c68c8c8b7f194c2b4c0850236352a28cc59b03163a3c83482271952010c05d450f810a3ebc6a54147821e022e01d8090810b051c0428c77008e022c20d825980ca33541fd408b98b610440a3808518ee011c2038cfb18b6143c68a8569191a014c079808b19be00ac619818300fe091412c85bf1abd101e0c4818b037201c401141478116337c69f859b007211e4283851908be15a4646808518ee062c0a380ed0ede316c20380530a1e01fc32a8769044e3eac06180431e6e32a23b7c35d0696062c01d810d049a030a287c08b0a1e) (ReplayFast.packedGroup 6 0x3d470c51219892341c1058d129ae335e46b880f11b35447e6838ceb03fe312288ec5c30e6144566ba8d7b040e35f2888c5c30dcd038602f8091002a0382835c5430726130c0a4906aa2170b1c1b1426784ce2882881c77d01f5440601d824aa1bf086413e8f89018e18c486f8ac6a1fb347487bc5c704fd43960318f6284cf0e9c13350df9eae43727b6c39f1ed91eae30f87aaa1b30e7c32286491a39433636a8169062942a615188450fa21c2c85450c986d61c52862c6e10e6142ee3ed833684cf099c855c74114c942a615187d107321c3446746138c261f32851c6a7213f04fc171488586ee221416e509b8c4a093a849c06700be0602847c399030e055c203836304ee0962840c5431eb941de313871e8c930e84324827f1e4f17446524d2b86a2094a133c26714cd34660ec80c704c11ca62a2909e84cf34ac1334133870a32da097c7850266000c097426784ce0dac68c83870e520a8c79383aea0d73d5c0ca4f2787321f6c7ac886f1e4e265c2a490698a0e42040ca4f278fb621bc79350439d3a40f6280851108cd3ed61cf80c48e5334641c3826706d603b41d787dd10c61ca40d6838706d60ebc3ed886f141e130c52e839f018a031c52585450e561af45328b49146226cc2408fb4a05b04fc152902ca06705cc12c81aca03706f46a54c83870e320a3e1d0dd0f862b1a7e8c0c705053c9e1cc815714960c542a2908e9abf110c79347c989fe4312394cd5f14c9099e4f287c904ce1ca266dc70d043a0d8a422c37703961a9416f472987060dac1d787db1eb221bc534872919b62112394c2a30736055c18a86bd0e5218d45254cf78a9233da7dfc6310ce13ed6191807907521d8407d4c8390c221b422cc4590fc92d262f686fe908b2b1c4cb47c98f9227923d8c1550f611f2681e89e516920dac74087db0fba218c5078a651abe26cc3e4832303b61af437f866b1b0a3b62410c05f0121099e641863110423efc151840702ae076412c80c713ca0e0c13388451d0120867df882119053d160e586a505c5320e80d8fd1054619b47da8f4506d60ebc4f287db1eb2320a7dac2a3080e055c0ec8259018e27947da89cc9fa3406c0768fbf06ee0a8c7e84f779eee1e6280dc0ed035a406c819503d819e292a819ca0f13ca32945a4836b075e1f6c35e87c9136540b60a790b4a0530ea479bcf5b03291f263e487bd03b60c8c79b4c83932e320c52e501b9496033c4f2500f871e065a7e9c189054a3db26efc0df1bbd1f660e4813b05c5111e40f87d9088d320e065838f19053f461ce8709030e101c0ab836304b2086c03480e49e6f42b41a0826090430e8c2a888210cb23cda7e4c1c91fe13f1e129866504953f061bb861f0396094a7dac3831d02084487287da9f671ac41704fa59f4a1842781cf591e053ec61e984629f3f0b8c7b8c55d099d3d9e7ad8196888f14a430584469e8b0e0c1c28a869e7f0ddc1ab82c7049520867e0882100da067a79bca0f13ca380c4d94ea580da1e92701c1db06463b626f6c3d5199937a61ab834906ba34526f0c35706920b7a6efc0dd0045371e09a80229a7f0a9c34245eb8bd634fa0c1c1831da1359e16f82e10092074a6b1c6870dfd357e34386a70e2a149c52a4d558e2e31ae635886c8eb71b343ad4d4b854a008a69fc6a50dfd34be29783d3188e1322132ce87071e0992695c33314c9349604f809708c134862948a3e99271b7c64947618ec21f8a68ec27f1a120a0a68cca690e72299268acf7f20520d8a5a4c3831691344603481f69a1301a47b14b4987022d22682c17504b133ee153836299ef032c0cb4ced8aee15cc3744ce986c63dfc10e858499b7336c5b280cd150d337e0e5824e99b7032c0678aa699af01ac43a4cd5808e0fb2668c05f04b13336213806507fd33260318fb0997f0f4c22f4cb7819a151c0cb4cb38392093a654c2c306c532962a883a30e613276324858499330b0c1294c938db21612223c0a708fa111a424c60b1091323610e87cc990b0e047ba4c838a86065a63fc385032d31de32387cc90530dac40f882910da0cf4635c763075d319e1cd836298b70c7419b4237808a08da625c1490a860652623c51108bd310e1e98c33827e133a57fc2a302ae0c5253ac3d50b6124e61e984ce919f161436981ed062522161ab825291030b1c12946898d122142369c6cb0da61612424c0a7046521163de87da8fe30a8c81947ab86ee0a340e5879f84320932320c6410c8616123c0c7051bd108a620a82288eef16e449c477586d643da3b3c0571f8d1c6e2048fc88b3316d480340eb8b3203aa336c39d21bd19862a287808cab1524851425d84020972329c2952151193e02b8f3e8a0f152428344c3871a130a0a3c065028d17fe01c8dc68b7f149c86645978816410a2b4c37121b115862d181d48abb01342b04425884a3dc2292c0711089075e02681d68a330e4c7ac886f0a92141c0ca86bd028a1392287c86d0ec63a02283c3930e55130e2a09092895f1b2c36990f888d30da41d444598a923d64437819505de1caa22bc323066d11562a883a30e620cbc0ab90c904b1114e049802f109110e66f0872a883b1a9c85d440782ae0e6c188440584fe0a0c04b90aa876f0ddc84d82de84b30e8c75242558896116428d42478b4a1daa121c057207908a62c690152085051e20f814683cb)))) (q (q (q (ReplayFast.packedGroup 6 0x48462918908a41f0d5c1518d1ca41b121c7c1c489145112962528f82a41712940b551dd854e4772633c18718cd4826311916ea40f3a7411f8462a40b0ddc0e487d9224a0b72897c36b225d480e2d4862ea4033a742315049895241228ffc5d321f147460af8cd097b712242438bdaa15b47448568920a3fb16ac17151fb9b3607fc76e51f98b3e168c16f51f78b420faa8facf5b227547ce1b489cea3e30e1c63551ef8a42147c51d512586ee4492613cc2709ce30728f6c37921de1c7a8f5c53308bd237e2bb88dea3d31be417251e7816a008a7c1c2a51f0547961c78ac4a3c716a481a5049854a41228f0c385075d477e29185211485477634d8e8ca3b7148c29089689773121c5dc4ce986ee33a28ecc4a70dae13928ebc5230a3e29626afcd5f1e6547562d383e499ab169c66a4dc7869e0d14172403d807a371a7b3c36906d62742774c0651d7b00fc0484da1814e263a6c1c3851ecd32a61668ca89aff36847538d8303fa08246bf4ea79b42082c1008d7e9b07360c1018ea09b433a9c6d081f9040a35fa6d0cee903f63682753cebd1d4e07fc6c351d3833206028e8c489090a248a8e7c5ab0d613b7e1ab834905c90ede1bb81cb0b3e09341db835702f60b926c6d1cf1db23b7c1058d8ca39f473c6ce82011b2d473e10181ff1e1147360bf82e2a397019c0348cd09547148c2908aa297bb12245ee4d4b9efe352c1b151c98fee155287dd0fb12e9471e2be85730d6131ae1b58c6b2191471629e8385238715543ca8196977f2f342758bbe95070e0c740913b15052d66244848716b142b62438af087130e248564db380f236ca7d9c2e10cf224ce89c8fb28f870da41b589328d4721bc7ac821905160e643e1401b8036004c0a146938d261a8a8e0c387070a2ad256fc18715be067a7c5c55d1f1646fe35d846285371a1c14d51b7864a46da8dec36b1eb946562d686b295bf048c1b1432186422b7c56c831f15d90c2e8ca8b9682470c2c0915187802a461a8bcc17f2165445600a801301c5387e88a820b22f137fe6ff8e1f04124452723ce471cb607f471d4e099c1237fc0fe8e1ea37716b42c251b98b561ae28dbc1c11d59048e09191b58d020ab2239c545019e11ca8d9c185132d46c61b5831f0b7e3dae7b58efca35f1a9c64042fb82920bea67bc39119ed46b62a79022a0d30e6483451ab86ce0eba898c36b0e2d1f06253851a8f331b2436890d28cff173c33f471984220db41a144738c6a11ca160c36f0e310a6e09482c0845f1edc1a182b3045d09863cb879906861f0414d913104c10be614e838122c61f2c17c51a99eb6458a8d3caeb0c5a1cbc36e8c8d0d51469600f801b01c9468e3669022a3433ff4266467d8cfa1aca233c5a508cd467e37090228d071a0c25482ac904b0e1c41242f7853a0c7c17b519d803e005c05e519b9eb221bc3e1519982ae14cc0c3854f0942408c371851b085a1aa28cbc69f15d5465618f8bb2a3271a2c4284473885611f42395191807602f28bed17d0fb51dfe3bf8336a31f0954264518d82ae09628c5c6790dcd43161ce90c4a31317142c2518780260392895c39b2255461633c90ed0dcd1b3e1c184688bbf129425182ac84f309e42ef42fb871a1b0c17d84c288ab1b3c22a518383d609f28c0c24d008a15828bfc179084d45f67ac8ac6a0d33d64437906906ae1f0a8bdc15f2236134a7d8c4931f6145e61028e049d13455c2888e88a2ef00fc0c047c387261f0a625c38b189545d62b986b282ef01340bb4ba38b3e1aca5bbc20f0fa50c861908b77064a2e8a190c32106462de2351c6a30b093876128824d008a419a6cfc04500860b72077cdd71b3e03bc70e4c9d86d208ba323c647193908ce1b48232a2e70b8402482dea2e315241c98194a2df0de435685310e3d45b60bc9166958f0e4c563516b87c205047dc44d18a5e119c28884d0a2d301042315167a29600fc16e45ff880217fa8b2c46d0e59458e1c083a8a2c31af45a4515f8b46167c171515d8c62031c140515b8b0215ec37451598942455e1e98fb8a2ab07341715153819a1952412c8250e5906ee0dd81b904fd454610f80e2a29f0a0c13f80691fd545361048d96a2970b7489c81d2a2930a8c3528695119d41163869044a28f128429783d30991059643790dc82c305940b08022a28b35e4036827ca2870e2c65b5141871a152428382f1032933ee3858cfaa27f010c02282e29af30a0c13e85cd1ec5177e04e85de9ae335c46bc80ef01e6374289ec4a90a3544ee1b483aea19b0e6c8664f21a2723c8416e50698a920e4c7ac886f20d144e616e85ad05c1319e1518c66a26f029c3058230a26b01cc07d51338a66188438f513183b20c4a897c387075d36461c88d90845b0844116512d8a9e067a802c43b0bfd15a61b88569200a2122895c54f02d2067a894c5cf0dcd36463948b3a9b1f081c76f4d7f9b1e35fc1038d908c2718fc30951278a2614142654d7b81ea35ea88ec5c12239448e23e80cf01f142ce8918eb321663672891d1230406082474f47fb8a8a1fea86bc83d1065017e02f806304f9056e0ad90d6a24b0d5c164824ca24736040fe8d8ca2030fb46ee80470495437e1bb81c9220137ae70482ef1bd534fe25386c90d2a34fa133c2670e9a299270cc39321bd3346151831080c301846684db383b636326bccd791b66) (ReplayFast.packedGroup 6 0x1a2464b400ba422043c32b817d0cce35046b085b502323174016800b1a8200f40a38d65205e1e2c6554147a04e3e3c745400b8cce046462e802d007a1c3438581b7028e080c67e85d320f2002c8dd82e9060a33046b2801109b2205208cc41f02323ba208bc41f022e3ba20bec6631a2d0016082800524c23532002c1831a7248446a4858d007a00146a78abd0b3100160c181b70e161c342e58585039648446a4817d1a521aec1688d511a7200f42f08831106e3eac8088ed1194600142dc85b719ea354c1878cbb081a05e462a40059aa234e47d58d490b1a0efc28287070a26132481384b5000a0f245898ad70c0a464a0bed2111a920b446a88183044e34e4618803d0e0205f467a907900e20ba41828d53086e353c42b8d0e886f16dc33a858d077e17cc2cc86c5106220bc392872310763eac428885320ca183c0d98005036a1b1c21b84410e22127c1e7417d85a235440c18d390ace48446a4858d007a05f455ec8311f5634dc92f417d8f06080c0be8c548acf48446a485b90b1a00f465190151da10b469088d491a721c343858707036e16b481786890b0a328c2d9924d19ea34a4100878a830748446a48105007a060c639856705a2353235dc20b0402343c62a8ecd19e9159e386870724050b4669c858d1a6e3eac41885991a9e19646874183a422352469c803d008a1aec0e982af0b5a35442b382d10306328a2b3d2111a9201140e985ad014a353408292631aa234e428287070a26132425a8b01157a182c58941838b1a3b440c18fab0ace4072931cd290416315492d8d0ea4c34954687525f98e608fc6874fa59f4a34da92ec23f24b704340605259887a31b292bc43f01e2122a92ac70d0e0e16a4120862ea4a735940528c7a9a6f00cc69b5251887610f4632ccab014a3192927c5ad205e493616991270d7135a618786fe907f3b3468547cf8d822142193c0491ad1051e698820b18b9043e6ab86671a25041628b850508c2029422f408388a63f7201ec4010a2e141401e8327021e3ba42ec81050106046408684651fba490a082c401064e043c01f80651dd20d7c28b81b70f9e051c08280a1004620fc8248eba907f0d7c1a681cf03aa16a412847cf880200f4193810f0bb2103c68745d99dd2484469e8fdd1a2604642294327807a484420084151a7a3f742b7832708a515be9088d1288a7145c282807d24761192193c415242200f469e85af0aba1004055c35f069a02ac83a866f04a1044e6a6807d1a1d043e01e921108023164628855d1fba043c2c4862518b9043e9088c592496044c2b7803d18a248f40db85af0d1231142008e9d095a16cc0bb82af24223164087883f1076213c41885d904021a4462682d318c1044e0db803d18a216bc3448c45036248f42e58c5f0a1a1414386851706c219fc63185b302ee0abc200804d242231642078c550156043c62e883f107a17cc3e788110cea31840898c4d04020bb4193411f98ba01f4624410fa47a172c62f8fdd086a157411380ab20ca317201ec409242210042058c5900ca414c908840b18b21004032803f1dd206dc34481d519f200f42018d48807b06c415783bf06be145c082810f191631d4050805b004600f408f8ca7096e114a908c1b70b464622206c0550819415668f85e120aa20c266ac02d20191a26386870b19a9183641d86890c191b9629192108ba31c2c38485d10dc944a638587092251492e2078c549daf3b5c2c58d1e9daf3b5c68744c58b72015c2628d0aa49301ac07251898e1a1c2c8c44ff9808a08fc0808ff8a48f009c0148c64a48b33f40088057082a20b269bc4431dd9114632c8cfe881b10342284cc58d8634dc68182eb1989490e204840f1a71490638687090b96192a91fc5cb1a3548f6386870b036e16bc2c24ebd8b2212d421d83c891ab018c75e47a38b563d7a3c1c5b90bb9158e3778ffe810f16e404343d1870a14f4706412b819a120c8e240778b360f4201ac121006a04ac3c1807701d21e8c2b181c486a70d641a9831091a712e456b48d191a6235418f88d0a47708fc2ae50e7870e1504873912ea39314ec8e490d08a07144428184c8811748940454fa99f5213ca91cc38d243f14ec90f4f538a5e13221e8cf5307a13d7e2958f5e99330ddc1ab8c98a2fb45f419b52118a760dac1c385551032206c411886f10c61d8c8688715075a1af4343831d0dfd32061518329190143a60e08006a06f48443a089069c3f0e1c87446178c2e1f326ffce1f1bfd31de1108c769a43148c690472987221ca2075c03501d50d2e1ae801d0c060d2c12847bf84061efa202c1bb0809019e0339036a46f0f6c2528022a46b28f42738a3a968f0e345a352338a1e207a5a6c38707060e045a651ff837247fa918c2df1d860b72917c3710e293dc609f86a71ee2428a916c53b0a7a29f260ccc83103d2fae40f89c097cf30645f584e717cd306627484eb1831428e19990a2a457006400980c2a09304d482452299b3607ec76e52278b560fb248dc53b0a7a246a807c0cb201d24ce1518932a44b006400980ba99ab174c2c2445d88ba3352111c2230c01488e57e84eb162948862888503099947268e48878a43f10e42aa521d8a76434290dc34f068a0b7a90cc0571059485e29d83871c193f261bb824d1f920942654d0b31952344c6249215840633aa909c3870f01)) (q (ReplayFast.packedGroup 6 0x14140db86890cfe106c6228105186e31646268449087e0804582410d8c0611e4002923d02ee16bc2ae803d0e1a145c1b0850d0a0a06dc08680832476114c14a85e51bba0414344867f0892043c21f80f512cd043e63a8c6918fa4864637410d88f2001491e92110b9619c2082c0050b5e0134282851303c100b619384cc801701cc1af836106aa32a48904005805a48440058073000a11e42139024805b00b46858005021e00f40059211005a344c66a8fab106205f2016c10f2422002c039800508f2041401e810d1a7a33e40168593087606c402b8eed0fd21fcc3b6811700fe07fc696840d1ab619646ac816f0b7a04620b7cc8b19f20d7c1aa8d59050e097c2368b60823334f42c983bf08f201ac08c8d590be61d4c33a8d5d0b9e12aa08cc2752481045e908800b000a11e408280f301ea322c7fc8c74821b043c005800508f2041401e870d0e12162408b8cf104061ddc21b882f04ae03a4086843f18e208dc7fc8573190e193c3258d42821b48440058073000a11e4082803d0219045e002810f001600f466a8fab10621ddc0b7820b19de10346808119022d05be01e800b021e001466a8fab10621ddc43281198b6a1142087d2110016001423c8105007a1c3438581b7021e04646a08d57005a10f463c816f1ac2172c2c285ad1aca060c67e85b90406015c68b8ff9191e03cc03f9011106e3de20c1c11902de358403888571a2d05be08c8d412422355c00581b70b6a05bc67e86890b5a08a46b2416f823200140878d41087a31e49088d57001600b423c8105007a080c1228c8f1ff2345a08cc10f000a11e408280a524aa49640028479020a07da087c00b00e648440028479084e4844005800508f2041401e8af1021e49546ab8203204a33f2087d211001606dc6898d17040616a43448cea801748440028479020a002c087811918ba4954624411982de0f2468b816f0792046463c800508f2041492e411982de0c141e481b70e161c346b085cb0b0a16b46b284b5023216340028479020a10f442f8fab1062019401e85d70b72060c67e43c9800a11e4082870d0e1606dc2d49255247e1612182c70d0e1606dc6a08d430b520c0e2e5858482df001423c810502de35040fbd2551a1505be2da8005007a16342eb88311f56217c40b816f24a640bc632416f807a16d4002858d0bae20c47d58ed1096a0f240bc9250823314142899127205e1322087c00b000a11e40828d5724aa344a005c005007a1c3438581b70016043c08c8d3d1ab2172c2c285ad1ab63af43f7878702e605e40bf8cbd194e34b415c907e823304646a181b70e161c342e585850b5a351401e85050a26132441f8cf102fe349c100882b197205bc693834d06b6328489c82b911a50466002806508f204141aa850506b6144c0db843b0232174c83c86890b5a13240fb88571ad612d41ff8bf7028e441a0fbc1b702321a242d68d1f036e046434485ad0a2614142648005087611e40828065096a060e0db86890b5a41e42e983ff028e203c5fb41478a1a144c18191128233001401e870d0e1606dc08c8d1b0b9616142d68ceb0b72045c68f4119807a196467f817302fe330c4158d32821f002c0028479020a00f4386870b036e316462f8c510b9610ec2c285ad18c2043c08bd00710623eac75e410f98b216e42db8c4518c601c442b81f7224204362138af08017001401e800b18b231442da8c49021a30dc42f8fab021d04360028c51007a08dc2d6814718c1002e00585b50b12019400285f308f2041401e81170ae616b408c81831a8a1664418882f106620d441d88411002202c0868305190e07cc7fc8cf118e206c421f9065044e11041ff84d509e613d43068483110d110631c8257077a0a62182c46d0c72095c12f911b19e10436086810318e2321c2369256830700f400281170b5a046400585b5021e00f400281470876162423c810510763eac832885f044e496c63d4147828e3af208cc6310c0611e43384117801600fc00286310c0611e40e98117047e19c208bc03f03a6089c2c48005007a045c638843f0b32435c8324117807e074c11385b50b12001401e843b20ca20ec087c831200d002e01f80050be600f469e85930876344c00581d3046e089c7d28c74801716b46ad80051a7a10ec2c9803f08f2041401e85050a26132425a8ebd0fda1fbc41e884f20ca089c0e782af0d221c2425a8bfb0e0e2fe433a8bf70e9a2f0c8738fa8800b11049088d13000a043c00586571a85002e08780050016045c32b8c5e8017043c002800b0b12060c20681191ad60c1467f85b904510c1683c83051ada16dc1144437840610da08cc70d0e12172c325865b04ae046490a803d19d610de02b80868307043c00281830cb634cc105803d0e1a1c2c0db84370b5a40bc2c28cad0b661c7221bcd6b203e165a0c1c10f000a00f4386870b036e060c2d985850b5a17540399121005a41520c1c5d500e644840058589007a3e44386870b036e346c2e585970b0a16b468f410f800a002c2c485d5007a16d408b81830882342c6248d07224200b421b85db1f5620dc8088229102e1d9c68f81b70b5a40bc08744418cde001221bc5b50b1200f480e4183822e19bc0c1440d8e161c1c92742d18dea44a20c1c03d189204646758203098905f63bb8cea828f3eac4188598823314342899116821f) (ReplayFast.packedGroup 6 0x3402a8031204a33aa018c053035e00c438485b903fa05fc62480570df21bd468f8d230cea105446b8afd0bba20c4417885101d2195c12186331a35015e1dd855b1fed0156337800c80a700143378cce80630014018400d800a1c7400680318b1e162404b8cce801b00c40a386c501d61c4438e805b00aa003402b82e9000a014c3c1883720220b441348ce680a71c740a386c501d61c44018805b00aa003402988310f05014e04180670e3a051c36280eb0e2200c402d8055001a16e40d88fd900a62142041c1470e221c74018805b11ad019e0a387110e3a00c402d80550e121b0457e4053828e1b1407587110e3a00c402d8055001a1c2457e85b9000a1c042ee882f106e03a480882430c66085c6a78ce3186a00ac0e2812d00a60db43df400d85d2016c0028ccb19fe33ac0d7858f010e16d4041800d10620b44681806710a217cc3328cfc80cf1c2433a86c11a021be45f7405b800a080c1048cca80ab00c438e87110d8a051c075800500aa338c67f85b900ae016a02ac0310e3a1c4400285b500ce015204bc66519c1015638e80310e22051c043805502ea32c2043c005199600ac2da90130105019e02b907101d220bc0338ccf0cca1ddc67040678b6a016e83880e9105e020a018c17f0e3a1c44362814701d60c740028701189231546228c5f188230bc1dc81b10b72163c0fe8083106220bc7d58fd901d2210402d8c3900d600c405180970202021c006800100ba07140968c3d06da38fc63181df03c6096c17982571ff605a433283fd18ba15fc8028067008e3142179c7010e122ea45cf87250c660eac42887db0cee1f4a0efc36d001a06c40ef82f3053a17d43e786368beb17d42f987b4810f001462081fd0b72020c4188fd900620404035882f01d2163c043907104ae0ba41688ffb18c640640cc8c3c806300146208c370062199462e405b84be016c043471d8d8a1c743628147000a337467c81fb13521c46362871082e31c643ee40eb8cb2344c687840f0cb203ac6898005199e33ac0fe8af881d7344c0028ccf0b1e33ac0fe85b90df21bd42ee8d1f1a4620c44178fd901d203ac80c8c9b02e232d2388c7111a92104438ec17f18b11c460bf86fb882a492a0a3c071028e1492363c27b0c951b1633485c50dfa145c2828513209e197437d84c908be19ac6878d171a16347c21d8403096a2f6235dc70b0e12444233fc35506b61af41898ee08763120c1d846678732086415187d11fa6062c1a58d9f0046472c8c1464f86ae0d2416e4231838208c2307c0af23cd002607f80088c1b1ca47ab8e868bc30ca483045db865e41a22ecc367219517561c3913a8b6f0e6c0ab83290f4116ce3ed90fe8b330e5c1448f888b2f14ec0b7458b877a0eec7598d9d040a3c22262c85b098a07e46c7456f84563c6a2b3c3910c6a033c3fd444186be1102279d229000d131676c81fd1e1112b66e681fd1bb5127e29d872688a70e343c0445183aa0932224c38522751106002824c886f00141af834d0512093208fc289023d104e18f83672352312a206c523081908de1d08236881b0dac1e843c987060eba1a1c539064f11ec2aa43059eb2312a180c00510b10bf61cd8afe84eb1a9c6194265a13a21b419d87e4848b08440698264846f191414142298c461e7a0fbc1d305c507864018867219106d61b590c083670dbc7ba85be83070c9419b417d8646458a0b7c4870aa904be1448f9a823f0e5c69a4119908e1de406b41178a9a146a03bc03900ed044e19491d0821f06cc0da8342821b0a348284105819a2b1a05fc387075902ae2db8409017d01fe18082fc80a7014c079841300fd01f602a807c8107163c2ed407d8056417a01ec6ad1901009e26590b90999004678c82071e0d002e2e79020800b00140058027007a12b4008403d804e002c01e92111a9100f6013800b000a48f401e85cb1a9d00f600580271a1e002c0138083205e328c0028177055e00f403e8d4d0b3204bc4184083804e002c002923d007a172c6a780830b32044a041c00b004e001491e8177055e35442c5883110961a4433a85cf1aa500b63378d12804f001420b80268053099c4944027800a16bc055855c802337742298d0e8017001491e85cf005a009c00885d5000a48f40bb803d089200a40058b1707de2be2005c005002200b40058479247a041420d8082820b174c052cceb0402341a014c4d5005100b6013800b000a16bc28285131bea00b2014c00b000a106c75d4027800a16bc7c9800a8023002c00283c508361762005c10d000a002c908856f00fa355a005c0a508f2001401481b7000a16bc3448ceb000a48f40bb8105036e16bc34485d50016009c28685050e1a145c1b0867f014a0b4c08684790b6600f402b801100fe404441b8ed6820b0014086811e814b02946248005247a174c052856f014a00142d7803d0e1a145c1b0850d0a0a06dc33f8d0719d6015c4168d22814b043400285af0e1a145c1b0850d0a0a06dc03e8c5d1a624844344867f248a355a014c453020a3772013c10d01ea345c0528c6c8023175400285af007a00a401380a5002232ac41683271a61009e00285af007a009c9238327021d043608b810d189200142ae860306be0d3408b8251000a157420d8ee9016e3f7208bd211000a11e42298ddd2476020c08681770b5e1c3428b83610a1a))) (q (q (ReplayFast.packedGroup 6 0x5141c28f03032917d60dc81bd06220c5c1ce86bd21ce23222eec52321911666563915d21b9163e29d872c8b17148c635433d867a3c7a29fc53f113d07163ed913a828f162c0e281471d05071617a81c51db1162e78781c51d2115ee2498cbe8a7f1d34460433d9ba608ac75b423390d221b43dd876304660cf41d54517835221f40d58517113e14fc2bd457f863e0cda29fc3850a7e46aa2bdc1a5111114fe3ed8f59196e22ba28bc1a90e86220c47581ab034a239446688e7019a151c8de44d382be134a282c1b9036e35fc44644bb8a9a468a114c28d0451101615a84bb1cf50d6629e85490a8e304a163cd83066d09f61a283108497191439841398d5a412a07fc0a713a5010e09c834b072e08641b98359008603fc16e413982720e5c7e9821906e63dfc67d824b04fa3d540e580450c82101213ec39706e6010c125824905c6086467d85a504fa193416381a300a109f6141876b04f910961dc8d78849704e43e8839704320dcc67d8f7f20a2092c2d4810120f2166219cc0fb067215521e3c483090e28e2163cdf900d21662021c21902720dcc1cb80431e7e0d2c1b14043872e08640218f5506e604e4163836301ff03fc035807104f9091e2c58247040e4532123cd8104163ab2021c397027208640218fd3078d04e61b9835b0e0e1c2c00282df048e11042d281390e9a1ac209cc37306b6001416e839706be091c1258d9f02720f2a123c1a706e60d6c00282dd05be1c341af85170e1614141cb842500560304141827d1faa091c2d5865708bd10963a6842483770a0c0dd8dde884b0dcc1ad800505ba0b7c385870702f204fc35891f90b4a4484018c031133d0f2e002835f0882092c1e3c64d08090ee600c801301790d5613a8fdd21450c8609f8f5e86270a8c19482e086071c0c293875885e70e14781900e85a314fc24084748443088430b42b78a420e1430581de84d33d6c743425b8b3e3eb2121c1050f2a0ec20b1c4a902c6139210bc6dd0dae16120f1c53d201d077e1b58d548233046431c41c585de0bac77141479d220bb473e412d811a0224011410b8af60cac151857d0ae6233a080c5f70605029633d84bf0d71025e23181d7000d021e1b591e081070d6c383834d000a0b7435c40678bf2026c219405587f615ec219403585220a02016c0650fd500ae0218f42801b4094015800d000a0d7c1a6835b005a015403386fb0106021c01a8415188231842048c510b563b0c331907505ba30ec62e8c3704a60ad41158aba810f10546264083882a311201ac00506b60d3434382df005a0d5420a8c41056e00d471f8311187a0bac569407d8d0e47c2033c02b001a00b44d4405580fa19bc006802b005a00141a6850d06aa0d6c0339243077a0454020882102e605e40cf82dd035a1d2c02d805515b5019e006802b00fa00b4033874b15f1019e0168005069a0d6c1de817302f23fdc03382dd0dda015456a402d800a020c0168cd2810700141038201199501f60b98083001a001401580a5069a0d54383870906b60c44043874b012e2b7457d8afd00ce2bdc57286bd00fa48741b582df10f62b54075c763063e458a04bc00d0056020c043874b06aa0d6c1888005014a0d340bc82dd1a0e33ac64d8cb5064213a42dc87ac810f0d541ad8311014a143438485131fee44a42ad84e500ce2c845708b170d86103c6a94083801a00ac1d3874d02e6068c052850d06aa1c241ad8513062244a42728839164229ec8358ae080fb1bb489440678e122bf41aa835b06222b74286851309ca331457a405b8e16141438385130d661ad42d584ca80a71bb435a8ffd099500b610381fd19dd00ae015866b005900d66318005188231341aa835b188a0c4c0fc88da805b00ac01687070e16003402d80570a0a144c02980350de6016c1aa835b231206e4189874d0372341c88f88d080a7003428987070e16016c02b850500a600d62d084c90cd2347c68780351a16312425a841116fd016e002834d06b60b7c8fc86f700a746242bf85ee806b00146838ccf056e347a016c02b001a0014385834d06aa1c1c1ad817302f20b7401a803b02161ea4188802d00a6015402bc6f71745014e289850d09ca00141ad834d05ba341c1aa835b062232d469182ef09b22dd201ac00506b600341a682dd06be145c282851304961974018803500a6109426580570b3e01545948b2b078e351425c8ca080ab001402a40578a2614142658707000a0d6c1a682dd0e161ae402b805580aa334c67282b91929015e46e918880ab32bc15b82bb193d014e282851706be0d34002824b0062271401ac66908c900c60028ccf18da08ac68b402d8de61aea015cd13005a316401a800d005a00ac67c80051a5a337462c820506aa0d6c33f8d5d1c7e32f418883ca8057001466e8c59005634b410281b9006232f4029807d0ed23eac7ec866f0c7a35246ad8689000a33742d585a51a7a40146ab405398b200d633784111a9100c60dc800519ba31640158d2d040a06bc1a6835b1c7e1a246ae85870062102c2088d3d1a9216ac2d3865b05be356c37f8d571ab20adc31e867511d216ec2f98c3e806334b40028cdd069a0d6c0188d3d0b560b7c6ad86ff056e2e0a018c00519ba0814820816d194d00b60028cdd001a34b40bc8173194e32f415a902519f207e401a400d80621b14016800c8063) (ReplayFast.packedGroup 6 0xe4c1b383af0fb621bc396872b0b763d64563858b09a61034345868d08da421a021c2890662010a364c5cf0d9121963438b488d930ffc3c4806b04b113f636886c90a7d12f61ce86d90e6111be250855109c90786370824a833f22440f088be82cf153c0b3819e8787087410d908283c3078429188c70e82230a1dfc6a7188507860f088b0867f458490e41e191860cfc23d88ab08fe229c241887f011e11bc45d83bf0786069c2f6886511420f4c45a84fd02be0cbc36a81810dfe1d040948687118e078425e44fd867e11fc453847b1156120c43f808f10ca0f4c45a85ed111612e44479079112a0ccc44c88eb09f922566bf8d8d052a1572445c33f090621fc0d388a1113a223c19181bd09fb1d04463446f89ce230c45a83c187a6219219fc8c3067e22ec1e0873911950f0629c855510321fe447280c710de0f0c1e087050e5213f444a81851f6a222a19fc5390aaa20643fc846f0c622394063886f09aa235c19f818511161ce4465872909861cac44a889d0d7a055c72281ed03d60ffa46bc81b10320f0c1e0875911ae1c0c4658733118d24a612c806b013e2054072426586d6148c13285dc91d70efc1e1868f0b7e3e5425e446f878214e423748e99ed6207a34fc70709421a7c8c78df691cf0e8c06248e58782237629c847091b70cbc5a448d787860f04382854109f9234e86e846d158d2346216853e919f152c81144cb8ff6008c1f084ca919b011c7b444d989b2141a464c5cf05cd23162ba843291833dd440f48bd87b643ca45cc1690dc246b2459c2a3219922460d288908cdb0a8c194866c9123224444548af8d0e1c5c452c6031a5d22463a38890913f0dac87f4891918e22441b581a9113e21fc7ae80cd1161227e2a388b09137136487340878ec6021a44bc08f0301224e21787fa912306ac450488d86e63f5a016c5cf0059222634d853e805300a448f865b158a2b9c4278aee910f20540cf488392d211ec4b8408584320d1c154824d010a1dda43ecbdd17fd1db63b689868acf213c27c856690d308641468e1c90cf14a42cb48658bda124c213485ba436334242ccb9518361a3c615484f8722120c426c6350f01212e312812e90930e0c70648478a42165a41fc369242d20e610f80a0906b01242b04833869e3e02418c6851d1a140428884651bb91dae2d285f90a7d01f603e876a825b01f4096410180fa040210bc07d042d042e03e810a8ccf01f4333460f80fa183a005c07d001520be03e9188905b01f491b482b80fa47b2349c07d0d25208603e91a682c301f40b0471180fa1c423d8c07d0f611e6603e87988dfb01f437e464780fa191a40ac07d1bbd1aee03e86ba901f01f4649480b80fa4352257c07d095d200e03e90d28e0301f4380464180fa1902369c07d0da5059e03e81668ff701f47de47ef80fa43e23f5c07d21dd02b603e80ac8d5301f4810458580fa1aa229fc07d0b09008e03e80228a2f180c7df407d8a2e01f429f47e98af614448ab42458c6a09123f2c367242d1f3e3668ca483870e440e147bf88fe38323ddc2850f763bfc0fd8dac8f7708240fe8d928f6b09a47404307860e0cd23d6c371103e182c85247a99c0e0ec2163c0cd0a8e0b1a3d0c53d05e51e7e29183b08f2b076c6fe478b8aba012426747878392406a031c063007e16b41804751824201643a84783907a21323bcc6cb05560c523bbc28d1ef91db64cd85bf13251dae0c480ad06951da6127876782ee118a008c011000d1c962a687248adf15bc6e842f986ce0be237ec32b0df915ee297857a81071c2c0414753830e3db2393c4031d791c960af919e8cff001476545f7852a17da0b1c54f02c5092e1d0824a8b3f14ac84c403d86f200f22b1c59f0ac5113e1a8867e80cf113c0334441869a1102391c61b19191c760028cd2845f0db411747118e0e4662380c399119d0be618f82f88dfb0e648a446fb8e12423a362c13b240916761a7920e8483090490343b78b3a0eda17bc36705ed1b061b888488d770cac85446b9863a3a9a344c333235d19fe1af8de88cf70aac3424677a0d21f6a32dc523136d18f61c291e48c670aa40a88f608c2f0dec31690a68bef02dc84d4147828e43fa2fac29d05f515c629c8e0c84530dec114454382f6132a28bc741118114168bc84c489a7148c0ef42bb865e45ea0dcc68d0d1615c20dbc3230759065619784d2828f1f6c7ac886f0b3101f603e88c1032a226c46282bb10fa051c0dc81b7111a1bcc28281150989051e0a388b30666150c44b42bb857622f43a588c0857723140ca889b118201f40a388b30a4e0e041b583af0fc61fdc2fb41478d7a0e041b581b72146145c44b88bd063e0eac3ed886f243a1ce4464407d832a226c460807d118a06dc8518517117a17d41b58381112e0c7c1d581470a461f743f187f7057621f42fbc3b1115d0aee446829d118a1c0c0dc81b70522224c0ed8295112207046638718828f06dc8518897063e22340dc81b7028e1bf48bc4147837206dc7568147057605b472845f58a2e22f42918897080f0c7c0dec36b190a1c5203ec1bd1192101c46288b30a4e01f22a1c381063e06ca203c8c5116623040ca889b0702101c18e83330366225a203c8c1080e1d2c45e4407918222cc5a484eb114906f639c88c0832b230446281b9065e134c45c81bd080e22242a1836b0bea)) (q (ReplayFast.packedGroup 6 0x208c3b1857f17de23da0f0c54d03c123365548ab90ace2a2245dca4709d628aa37ac6f50f1f148c51246f59316090c50d46d18a3e287217cc55305f206b235bc0cb169d114635b91ac85f3114425085530dea0be446488e70e9d0be622886f50942153c0c387390fbe23245be80c50d7a0e7c36882f88deb061c311853106f61d0438f873502b221f42c246d18a5e2db435bc6d10f1d114633486b708a22efa35bc6f50d6e21f61bd839f15aa08a43bb804501891ade2a984510dea1cd41bd862310fa1274575866f21da23348c286db186a1adc06388c9234a461c2d688bb028621d40519093063a1dfa466d0ed16fa129c17386b7018a16b484b487d88a21bd439a815906f6188c466912b1192461c28085110e3e3da48f5887c919b21f45758533230a08d48f588cd08c91bd62288bbf08a205642a98b170dea1d3a58bc45116d627f237ac28d04321bd486c4ae98aa61d3a37ac6e11559114622886698906122451544518e8211442a9849d0cd2285c58b86250cde1bd425488bb016202e401182bb204a01942758ae916a12c5e0ac86250a9e0e7c14680c5119237c445d80b9110d19a639c8b4702b218942a7866f0cd21bd425488bb0172221c58b46f582b22df436886f521220fec00d81809177410c12744518e8211443b4cbdb142d11462288769073e0a345b0476991921ce45a3918709d614442808bdd0c4a1da445d845e88a31ce45a380c5073e30dc2288b1789d61da652d86e5162d11463128351068a19ac2f3876908a130de2758bdd94b62f748978b16919323245be4b47a3ae2d1a60ec3eb1e952f6e2758a1c97431f9452d4b918a4229025b5c36713ce0e0c1d787dd10c6295c27585bf146901160228ff090fb47bc5ed887d168f28dc3f289f090fb12245c842f9a3be0be45b58a27087314ec21c42f9a3be0be429d90d110f221ec3fb876310fa155217cc9eb140226e450a81db05f110e62aa8b4708712d660ac8b7d17ca1bfc25391b908bd2ba65748db3174121f62a9848710fa3a045ac4bdd8a76475c3f187f70aaa165c7c1476981721da24bacbdd12e92e465df84eb17221f9460e4c3591ce44ac3734c33831244f2618d057030118a631480b1004521261b38848910b200c29f81cb110930be33786691b19304e32c8ca4981314f48e14aad994a3d1c12c4a8f951e2ab25fdc251049e086c0e48fe900d6059a5bdcb7b17aa1a3c5e646158c2a187c10b8bf98c9a32925fbc63f0c012fd64b7860d12751116051844497df40940ca4459870e206422c882292c725dc275896291670cac459491588360602487c9150b7e243a49ec89d127921364a98955168e24dc23d884c97cb140482c4bdd92f61a3c4a34bd98c0214fa5e1c47b238922061ab88808c57072c6f08fc08c3718ac30d853e8c5318a4011491f925a247448f89251242196c31a847f24252f063508aea97732f2c0678b5697530fb46ee85a719ad2e8e37686f505c12e7e002910a968f0e445a34b959f8e0d5c8f4864e97073fa40504b7f8912120c5f24b758906121c5fa4887873e221a34bc17720ce13222c2c7070a9e12848d686970a36173c3738585225610c49244619a35a18646fb405580aa146a5b6c5fd0e451e3e250869309fa0f7c7a946299fd21e3a30cc6290c3213f25b5c48917712d868128f471f112cae15483108d0b129c3424b2982be1782043c08710d92bc60ae8af0962f30243c18b6c96271a3c8f847778c461dda580c36b242d2bfe241848717812bf6241848717e52bee5b58783180d2bde250852f08392a3e3478a8e91cb0a3410c854d0742191412586d70dba239257ac6450eb52bc60a98022914f24dc1c7895501a624dc4ad8953114e2552572c06b00452b8632081ed05012b760f58e4495af3ec42bd87e9244a224a56acaeb04520dec3108777008a06ec8334ad391961d0452f40eb90460d9c0754abd9fa2065a55dc60311d7320c89848cb919629820b7c1e31eb2206429e852102dd232e46581ab11d526a61dc8fea91d7232c48181a5143e0dac5248f6f1329232e46188cb14b92396401914f0eed232e50f890311960dac2918a631492120c90b48d78fee0ec2465c73914bd231e1eb84629027203440948c38e9a297a45ac5230aaa3e8440f47658aaa3bdc773881d0416440a3a8c53d0eca078a23ec47d019a22d2248c4911a5d09ce3858272833f067c3a841b9833e06e2408c19f1021204e0cf881290a3067c4284755833e1d520b0c21b02c122fe2f18d1c9177179c1f546c184221b020ddc39f030e18941bb8219051a1eac0868cfb088202e43208fd3037522d67bb8ac69163173c66644fb8c4a3ec2117c8630e0644c477d84fb045d0c3610c828d073e061c38485510e72092c322864906c63e24340830d0dd10e2614e83888f07120c2b34691a0ca1e0c34848af915e1c52413c19f06e20e4c29185550f02206440d8f5910de218c0828507245e1c5c33a85bb0b22181c41347a186d61e82130c393030a1c1467b80cb0422195435e8260813302641b148ab873e055c197877903da0c54042c8030109229e31a847b214122961998f4491430e1c1b48f510e5122662918898913b11ec31a92129133207c7d0832691231a1c452488f870a47d4743488b87261c140c28f5910de45043e9487f8d7a358a346c1cf21121e2a206c19f0a92) (ReplayFast.packedGroup 6 0x124c2328753816203921a1c553035a056404390490a9e0d0c09f90230b9e1f641cf8887018a005400982e7025a20b40c084cf224e0b143a947d98aa606b41a180870ace1f64904874e8fb3154c0d687df010d18660438553209206b447391871fe218623c3c1ad0e121854337910d035a0ddc47383a30dae1b748c38fc91fe60d5c0e58ce88c5725ac23d8972876f06b4824910d06ee239c1d18615230e3fc45d483ef0c321b5c1db862b0aea17a48bf88848c571b5c3978377042e33a410e88811f8e1804849809f0f0d0ede0bf8c99084e33a433583b68c3318541d1837718262fea1a1c3430abf0cfc48343438aa606b40ac80872092153c199834304320a341cf8887018a04ec86f91d286871d042a98739067e40dc1a18479093a17b4415897112d224f44bf4343810e154c0d683330e721d0429a910d067e40dc2af862b1692186434388830bba21ac3fb88ff068623f2315c5ed066641242a783770dda1f6445d80c51fe218ac1f884fd0046136c386809f0a3522ee3768333069e486c5d18ddd22fd18662a98087066606b469f8159067e40dc5a4823507de1a94401853f043a180431892131215157e39c8741067e258c58b800d010e154c0d6910d0c3203148c38ff11192136c199904906ee01ac7f48e1106c6157c7e34619867e1864379882b8dca242a30cc0870aa60ccc1a7884506a206b44598b4d0e8234fc0ac833f06ee08d4812891f0c3220ac43e8d8d11733ba4008487d8cba178c5ec482b8cd6358c2c546198c9a196446c83b904a10cfe0438553067e1a7c30c41058e5e04123fec06f20451a7e29784a10d3e06b230cc553035a021c1bb81870c3208643d5828d073e33ec320828304fe3f242e988028c330cfc30c80872412154c3a787df89422df40ac85cf20920ddc47386150dae461c03588751fd224a40e58bf70a7d1a7e0c3854f16da128409f8b7d1f72002c84246198aa606b419f80870acf128409f8275066605645be84bb805a060223ac38707022a4219fc553035a12ec19f8087037611d434f873523ae0ec441187630c3111d60dd8bc10e72475c23a44bb8aa606b425d833f23de0ec440d8863010e0ddc0c3856704320e7c3d5828d19f619041418fc90c06188c8988a6a8acf0cfc8f783b10976208c3b185670b2e1a7e536878313cd18662b38a6a8b2f1cd453545679d02279a25dc553035a021c19f91ef076220743be84830e721d042b391ef08eb0ec4411876308ea1e0c25d4567873e41241998159018a2054063813b226a060219fca4d0aa60cfc0d64533933a078c4f5433f810e0cfc45988230ec6282422b89ac897711d489789e888eb27ac7408a6e88a714cc415433f949a021c19f91d7178247ba19fc553035a22ec043845314722f0439c8a4f14a206ec4ef8e81066647c43ed868710de0cfa229c5970e722942203cf4f1d010be651984eb14ad04163918216810f021c47c8553020a06b20c9c539085611ec2384105810e241c08284530a720be40c984a1010e40dc30c87df121223dc203857f0d0e1f8c8a387f7064e23f2229c08711fd064e04389070aa606b417c8105010e23fc2f68741206e240439c890b12121a3c372840708f211ec47b815911fa1b5419782350c4a2d62082c8f5010f021c3fe84531436262c51180cd0a7211d440c8f59020a064c5138145097511d61d8879f0a4228948cb8a1888a721f417c87fd08ea021c5118483094218643ef8a250d3e280c3cf836f1032206c3fc88630e2a1a1c8a38a1908561ce4513856708a627643188219073e0a3414180c711b921f60438a1a8ffb1ff40438a228ffb021c23a8a1b143a147c1d8881b10c61a4e2df8741144911d64f78087810e11d42c2c483149911d62a981ad030e021c23a8ad50d261ff41bd853102b2188c43e85850e3d1ff62508b7d0d7a1ff4410c52314d51ff61d8881910de4874536469395aa128434984750a72153c0c3870911ce22e40638b510a62146c2148b7d104211c43fe875f0ec620742bf83b10a42281a5a8c8e7018e0be456a88b90d2611d429c808716a218542388429085615ec5204b518ffa1d7c3b1881d0afe1e7c5094ad58d2611d40438ad516a229b42b3887d13cd2d4604384750d261cd456a4b4f8dc20c5a56ad1d70762206c4318a570b7e29aa349c08713f911d6526808785f211d423c8483090e1a4c4fa899114720d9c3a08a4f0a46021c45785bf148d1a4e243848308f227d451c873914a21a4c523874123ae2c4c52746938c4a153c0c384a11a5e14bc34944758aa611d40d6461986f6056430c447585f211d43a0869f8a3a153c0c391d723be12848a3869396da0fbc349447585f22b5434f8741076214e423a8b4f0fca29ba5a7c3b110461d8c2bf881b10c616fc5d084a10fbe2d3c50a447590321fe423a469f8a9e061c5a8851d0a46148428f8a4f14721a7c5234b5196a2293c39987e514a12d4639c8a51169f17b43724ad58aa62b540d6447591ce031c23a4ad58a9e061c56a851d0a46148428f89ff13e627dc34fc37b0d3d2b564fa82f90e820ec441187631036218c40c87f910de14e44ff8e8121922754343839f018a031c23a8ad5140111d63668ca50c6211d256ac38718b6458439542f985f223e417c8b1715a92d1e25087de962f23ec23f88fe95ab0be448382f9206e23d447f85390aaa))))) (q (q (q (ReplayFast.packedGroup 6 0x68c3a68799067d185648789188bcb24ec069896e8b9b2474492892d0c1a24322d1c2bb1b09159e30688fe8a2b0ecc00343b582e605e48708628848309045b380cd151101de221807687673b740fe8f1881ef0ecc01480f710960ed40d1842580d63faa1e6c2191fea0ab4272851506c50ed61cb828904320dd46fc811f0b9a1a0c42586250162093483c808583d602140048362876700a407b8397051208641ba83b5084a0cb40af827308820ecc4018044876703dc2128029065a057c2208289076a08641ba8043034618546fc811f03d61cfc3a486570ca219341e691df049a0c240bb83fb15fa2f9421383b302f2155487988191036218c53690690ed9157e0ea864d0499109601480f7084a010c0d189a9222a159a212c02901ee04be1448397043237e43268425025d11060f68752808b0a2410c837500890f361cb821906ea0d8c326843682d344ac0b483b784f60c5a1dac01d22120946301876e810b0aac0f680848493033c53b40f78b4603da08bc709022d03de2af80f683e313fc1e640f78c2a161407b40fda236363207bc02903461e1c3a4873f076a0eec1de80fd0c2a07c40bc80f722b2475c1db40f7805203f41de83bb076a1e1c0f8817302f20dd412880f70cba092400840f7a322086c07e808d1fde028c01481a30e7e18541ba84411fe60d8c046807307de108420d86710c9615d40ea9125099e19fc57d80f684a3022404691090fbe17947e38251215e33ec21c45e586ae049c7f441f19a1a0dd46b88f070d3e1da478c85e90bca197475281f108821adc44691808f0f1e1c24189ac8f0f00a43a4873f03461e1a3efc089011a14442548b83025918b63168aeb205e093a3e8c54d21891d9625382548cd315dc7c340fd81fa168e01487490e7e068c30a847910420ede1db876511990ede3a888cc81fb168c07e86690c2a00a41db85a3077622e44da47998e7e00a22d1c0290776168c23c873f0e92068c3c3911b185d1d965b382430ec91e1e32d87990f0d168e01483bb076e185439f874903461f4433485a31e0d1f4632d87870fa21f66241848915e51f4632d87998ea226023c3cac915a2090c53845a38d3e1da478c85c70bde168c00382051b351da61058d9a8ecb2ae43a88b728ea71b8c18b46f58b9e462a35bc357043a0c5433dc6db0a7d0afe25382be8a6740948488316857f1b6c33d405380a61332022c12f008a093207bc16701ee1dec7ac853282cf059c06582be82cf2aac0678a8a803f007c00b91a502cd1a7e8fd8f068d071c2c30d84408cff19fc25a84b702f239b233fcf3b02f212e47304619800e186410381f91ded186679881fd1dcd18563a680288acf0a2410c8375216204ba2afc0e7034600a2160c5150581144e5658acf0b7e2b0a1dbc3bd00510b06289868306c50afe0668b688483033c0658aa883970dbc512419d857e0b02082c41508123692043c0d3181100a604385530052072c3d5920904821d3c2a6824b020a0672120c739010e072c90482410ace23e437a8a26833b0a3410c837711ca067411b41cb848223e401480870aa6072c0dd81ac839700a414681cb0432090404383770aa647bc1db8ff70e9e1ddc31183b90ede3f243e88d7906fe0e7c54d8aff0aaa20647ac8bc9196e262a1dbc0290432021c3d5828d1a7e19041db8439021a3f24220876f05021f4483c443987de200a1dbc2410ed1076e2a78159110d072e0148219010e0ddc2a687ab051a092c4728237020a067630a8fc88053090404383770aa60674904813f005240dc0e5874f12b62bdc3538313109900a6043819d027e482412083770aa6072c3a78af70d4e1a2419988a523be0d5457f8313169248841ab85ed0d7a1e6427e90e30052180432b81da8397021c0ce85530fbe06b20cec241033a25640ce81cb04822f244ec878317ad072e0438553076e10e40d6862511ce1d4c0e58104876f10e42a9819d1fee021c30c8787076d10e60ce8241177d067612080870e72157c33f893712b625543068911033a22ea0edc43916ae2f2c5dc8ba50a72076c3b2455f810e1d048eb87390482157c33fc7410e72090451391d713b2213c50d455f92b6229c42688b3122104e62988138897712ec35b8a92897703340678a8487eb0a0433f867086a314046234343827e456219fc91717ea25f2120c553035a090404381592092153c443834301720864043837702b241242a7888703923f1a120c55f07ea0d0c3ec8553010e1a7c0d6833f033b22cc3128d850aa62214379904902b20ccc5e0910d06ee09041f883511fd2008c0ce8875016210bc5cf84bb1f450906848891f185e35fc1208d8c87eb0d0c3ec8553010e1a7c0d6815916fa2f9411a84a711761d4c1fa874e8ea705645f282350c4a124c1f884650ea60d421facaeb0d56189444083f506a2461c07283eb01623e721a8d04906ee031431483511ee522ee0ac823517ca2df43129049110a22ec24983f108ca1d4c31448bb894e189482488bb0ae60fd41f5862901ca02c481e48bb86660b9c44080c5069e2112442c377039202e409d8b949103189429f83fb0e46004c32b8c1c8fb3154c04383430d3e06b419f87d911cd20ae6bf88ee8fb320b430a87d91056072c10b482d843a184a0e5c49306ee072c1ea85e910ea0184213482b8e7243ea3ecc61502b22ab45f2823507e2) (q (ReplayFast.packedGroup 6 0x5e0d0866b022a0a4414b82952156005c06a8b1b157e2b645818a79159a18f4381836f103e061415840d581aa06fc88d86b881ab08c41928b97165a2e1c3d68b44802f19bc1118111052a0a4485582970fa2048c13491c1165e0eac3ed886f05661c7414281d703a2073c83e85770ae615d400a801701aa08943a782ad00260aec21383fc855b0e941568a80856707044724285852226a2111c1150cd6088a134cb35038208c2111c2912236088a118cb3512e62f12111c22321560a5c088832f0e9d088e1488297052a42ac111866f03ae109c0828970844742ac14a829705220c740918665022219bc19a90ab063a1be43e88285046242ac3e88475165e0eac3ed886f091e25c411181af0b2a08140e0826905662cf459c8b31167e437428382fb0366181434585bb102613c2111c0070822088a247c4752156100427b88091002123c472cb251b222cfa247d0ab01da0704003848f087e239227bc4f709ea06cc61684c3176508c659a89631789088e2078d868417005c009816a83ff436c1188b4482472c6c55f8aed1606088c5664111822a0444335866518260a4414b8295015a257418790ab03fe082c091830f0746061c38490ab1afe07440e78575002a0894540c37d06c507fe0ff87391631257608881750159082e58d8abf0c162c0a102c20503fa08246ca42059e0207ec6d74111834e04420ffc95d03fe08041058d9283ff3bfc0ff8dac8237046c5408205040e36b2540cda304123cd208dcebf1da6082c6c441118222046a472c36d0382182c5e888e516dd258e3058bd091cb1b3c88c822c850b0a140e08269167a2ce459a852906de0e1485f410592c6041447249638806103c2088da692bb3cd46d182031dd512ae02583e884d32574540411b8cd6046c14a826903ae07440e7903f0ae6004c2554269822a09a212fce0912c60704760825f1d4109a6134873905222c644d4d11b1afd25ce5a98bd10f5b08443d647d1972e2cb45c38b4504462de2134c66b04d1097e12f896884d3196408a811b13520a4414a866521561ce43e8831d12fe09a44e68b1912e6075c0e884270ae60fda4b9d11b038225cc142843f1b8237241018d6e92e32a740c2897093531ce419a4269953e09a45e2497f972e2e2c5a28b790f6a2a324b9c007038227ea4b8cbed166e2e045d38b5d177a1c0c0b8454382f646842a149639502258c592496f816632ca134c18d17e22e1c1348b6292d7075c8df4969959a25a45b2427d868e09f2154c2a9026e42d24b4c46d21d109161228bc692cb29e41228b0892c7034c59d495d838229e2313c3ab1dfa0e1c5b843e188c611941f0842f0045104e2098bb488a7189c229495b8422094488c8c9c923f41cc18d426986ce09a448f49598e522a9a33bc6770759254e01187fb0c2924f60d08a8c82c3058474342b184220ac2497c1350276008a48fd0ff075a0e0c54341c38a92070a158c7ad056221820e1c63501a6070a48dc52b099924661c181b692230da460c490f864a43fa0b8c383063e0a740b886ce91d3156c79848e59e72102c6d448d9800e36ac1048f40919b409414048bd8b8a109a45dc523226122e610f802282c33d6c367410786ee061c1cd832b0546431c8b982df19b6211416a86d302c102b6083825880fb0a2c38483a11fa608641bb8237216e036403e80ad220a352a043c47b010d22ce10f884a8fe30d5c1a482e082c305843f848a786ce070464e83410579227623d89de911b2d545eb87291791221629b8539181d1f7e544863515511aee35d83610fbd2206241883e90eb14e429d8bca909f121c45a484d90de3d6483c859890970e647eb47df86560f323ccc44913791e1e28b89908eef121423d848712b91dbe242847b14551da631a847f0f011bbe05389828d071fe40c946678a7214ec555461f8c3e337a0a0c6af02824552315ca511d0e267207fc0ff1215185629888bc8abf206428bc539064d03de57f80f68777148444e43278a420c9a123c3bb048d0b5616a8b9e88eb0e1423a444186f61dda1dec02915a5096e377825a82170e6408540a58b560292119c3690465091e1de8246886f0e148144405840e10121e6c3770ccd0f2e90489f286eb0dec311871e86130e0c1c3838515150a261b58a4284e72dd4315426d870609b2043c38f010d09b630584d284a30e0c89d424d97d62892111c36b11d107c61ed804e8397148c580412f853235c208fc9650c1624ba07bc95308f62552042c5171049017e2188222808b3d9c0e58b26805300a434183970512086407b83750e7e068c022884b0c4a02c421b824d229e1944097832d010a047c7f5805f1b1a24b470c890c810b0864042412f8346212c10c83970512453c32b80b901622bc41ba8625049a10dc021874d025e09b40ea81770aee07c41e6412fa0f2047a022c0290d06010c0d187490e7e1d341cb8289043203dc1ba8251025e0cb40af82730882200c21b8045049a0d8c08f9195061205dc30a84a120b904be0148683051209440d18043072e08641ba812f04da44541e58363055a15dc2be855e8c2b476c48d890b11fe185419389668abf08642af8d1c825f00a409786828ea723fc1dbc47b11f90d2e2a690c50dc20eda128c01d04a20d2a30ac8191036466c43186148acf159c47946b78c1a25ba34fc91d0c6a2492341c0f70052) (ReplayFast.packedGroup 6 0x17061bb86250ca60a541d286c507e23fa20dfc02915061f6c39c886f133a1ca419981bf1225163e291899a8b17267448b8783155115f628f89928ae3286c3068a2683ff033c4c541c993aa06364f380cf031a181c0e48985034e148c47989eb0486277a0e4c74513d106364f3818d06ee162c0e4860913ad07264f3857d031a181c4ec858f03fe162c174857113c60ccc4f085c1027e428c13a8af7080222940e483e883ff162c1bb870f0b9207fc304c2a30d1227820ffc1ff126917261de82e920d607fc49f458b8b92275c15d858a8b93181419982e90b91181e39c89e68c0b139c1de45f3846a2f9423283ef0c3506364f38f7113ce06342f9858b13c117ce19982bb13c2172627585c193b6023c2f681111b0a22544d0418d93ce15f439c858f13b217041c28333031a23ca2e0c523127e04ac5b44595827606022c7c0cf1309162e27389e28afb279c3a089e88ae327ac83589d68977147c4f0423b9c0e112211cc4bb126d041e11d823908c5033e06781070346276227bc57d22e9033e0678107034627ba278c66f0cd61862269d22f1379132e3648fdb1949033e0d18107019e12f639c8a22894b17a46f640cf8342033a1dfca1b08fe285a067c1070346033a168c4e714ad033e5118741144e23e4512848f0052073c50f8a03098621e43fb80cf10ce2862067c1cf1406130c43b875f143618d406784e705a228741df8a16891f27043308a1a891b22bc50e43fd833212921d5c863115d041e0d08106874f27e427489f0874b02dc31292010bed097e1bc825e860f28e491989c685fb477c7b383831486293c17dc47b0ae10ace52788a113a10ac630788c6855b29242738a46845b0da41164285864626e2134ca0d064626c2131c0b706d614ec1bb83a70aa60a54329861f06ae087413186310c96163c41285c90b8221cc18e88630e9e358c2ee4263816e125c31284630bee0a5481c874f0bc61bcc37b88310a7d097e3569132840b139c4f04107840a041c4f34205820e27f41028107120d081610281070e6a29343c18a6c848b14ec29c8a50846313a4519422f8fc61fdc112c3b11499088e28f8a56841b25ec498826d12cd081608389070706041c10283bd14d6162c71786870912120c24384e717c22fcc6218c06840b0e0c0838f67075e1f8c3fb8a6b04071e7c52641d194de1e7c52841078e82041a0dcc3870a46072c273848703a1041e08381b913a907fe5a689e913d60ccc0c641cf86ee0ccc0c3839b05460bf44228cdb0da506e6479873913d227ac1998387031b14ec2918c6b09a644bc0e586870b221f6c244848310de1cb490e85f30d7a16ec33a86391692210c4708850820f06e41de8107031a25240e787391295073e1de83830a4631ac873868709d21af4361894511b625020c6c739044e0e0c0c685231c5e31ac26984790912121c343860309ce07445c98b891a5e2e12083c1cf03721ce4484890b206e0e0c19983bd18d6439c27486870d7a1b0c0838b49129907461b58537075e31ac26981d10fb5073e0dc83bd0e72073a0e8c86f03fd073e29b82270706073c2918e811c5e31ac26987db090e139c43781ff03a229120ffc59121ce1cb435f8690839f29bc3c18a4e837306e40e741dd875e1f6c273886f12f2130c4a741cf8e720e0c3e183af12161f6c437872911fd06e60dc83a7164e0f243ed886f07061ce41d389ff1402134c0e5853b0e5a180c23c84890c6227c42f682990ce106e639c81b9039e3d9c1e487dd0f6e29bc4e986c11489073e0dc8383039e232c27381d194de296c717813f0d4e24e45bf41cf9ece0f243f187f715ee475c1d88a508373073c46587830a763d9c1e487db10de130c90e86bd06660bf40dc8523142506e619983831c1a12240dc41cf8666153c0ac8f6707921f6c437921d0d7a408c0dfcf670a760e0c8eb8e0d09120f243ed886f243a1af43c181b9949e28ac4328c6a831b2e743c18b8e822b125c05b86250ece17da088c49b084d043e29784ca8207125c7c540ad840637f200bc1a7002d02a619289b2802f005c054818d127902a608880178342005c54b80ad17a60a5459a8291048a2d4a00bc0ad05220a5400b8abf159a259458e4017a1560a5459780ad05220c9431387db10de005c6168b6f0e52304200bc0ad064a0a448558295165e189c3ed886f11ca0c9405691c10e060a448558295165e189c3f087b30fba1edc3ed87bd10de005c24b843501da07040548211045a08bc05186030c0e182404b8103021e256455a410f830a043c38c87b50542123440088108207077413185b5041902a619280ad23820a448558295165e189c3ee87db10de005c24b843501da238c5b88a870a0e43742dd80a90c0625ac43790dd064a0a4400b849712d245f2054c8630f8a1edc192822f114e07fc3898215042600bc0dc8771015102b600b810315b202b40818111852242ac4bf41039366005c05681030e722f3a056c497052a02b408a8c130cca19ac187896b1afe1ce41834103a156040c39c8c2a8207005c24b82950cca25ac19287390cb2040c4e6839d002e125c14a832521562cbc0e0811107061b3c0d987dd0f6e08b405187c90e6212f436f8c1b0247118c01083df11a1040e33587390522005c19a89a90cb219ac1488497052a040c664825e82230a444f240d5840a362c76a82031d55))) (q (q (ReplayFast.packedGroup 6 0xb1401f80730d0e1bdc83c860904e603dc90691f1110518262a9849d0c32488c29d85550672206449186831249177609f8f9e88c3139c5f3895f17be2eec5f484830dc9022e279808b04be0ccc230850182f20b8c01f85c088c303fc2798f7123ae068c045825f15a60ccc28084e909ce118451685c116921bcc83c8d7e8b83074c82383550dfd1406279808b066604ec316913f05c615741cf818123a64514337866508c5022e07f84f30d4e475c34381a301162b4c27385c10a02206440d886f10c618242ee8a1c8c132ec42618c1e8b8325dc4bc91f112ad14061d882ac88c3249c34583b1160d022e199839f02b20314284813b058a0604464808b00821404288903d0cc61182284d04903b513ee1e991571d12142491290eb02e6023444344f381fe068c5744457a05a13ec0ed42c5811a060207fc70706f203fc15181570652056c6338f61043e07b4497860881ff03fc350825f058a3dc456984e712010b1616283c7058a03fc7b881a30d42097c569845389ce14dc8f785551032208c43787631416130c58a8457144d0b1607f86a106f244ca12fc3330a9e05648248887027645dc17140ff84be09ac12f81a301fe2b4c29b82c5172204fc3568555099e208c2ae8763213e316c511425f81fe097c162c2d115a503fe22986ab02fe03fc135c3c7120d04e61e388ee81ff0c74348813923de0e7c06281a30b8209ac48380c706f203fc060871f0cca3f946e8426b86f21c1c1cf8187058a0b4c1b1826b04ee13ca355c39f018a037c06e892f209204e40ac8181025a0be234cc777241a23f2348c13923de41241cf80c501be037449780c702b20de40d1855308f212747d7812d03021a4434c8be50d7a1aac4a8923912f91aae1bc8699063a11e407f46998cc61c7a07fc13923de05645f286bd144647243bf80ff180517062e088ee8d2311e41bc870703460e7c0c382c505a60d8c13582770a0a47bc49585c18d1615541d885c088a704e41cf80c506f21c1c0c3913308a6188434c8641044214fc34882c506c609ac35585c50ce11aae24982f88d2318841cf80c501be0374497904903b605643488181007645a2345c8230ec61a2a348c66f06f244cc34c84530c82088429f839f018a037c06e892f02b206048b383571f991a2e4d289a7133e26e41c6913a8c7323744d6432b8c820a8c195810b0e021fbc22787cc894b17b424986ff0d9612bc252867089ff284453681e114bd036652d906b141502be10f80d9085e02bc05044fd87421cbc36b863888a715cc2ba8452816b142c27f80b509f90b7e151884b000a0b7a281c10b0d4a1a5437e844f0fde19043e6445f8a5e3d4c281845f09461fba33ac53b11090ff61fe88148c7b140485e4639889e3472315c357069218aa316c357069245ca315d1f91acd189e36888750672255a30fc8b91af1186e4848483149d129625286408c1f45cc0a088888c130e7c0c390450fd60b822f9c5530fb23ac449045c784f63c9c68445c18a762c3a2d1c49705220de431091330d561a643208221006a19c42e387ea8b170a2c10c8377220913f608e804108c113ee250916a86ab15dc2b986ea84eb0e0c128889b1e6d041e05b84fa80f7041c461807a820f01ec0d381c9020e01ec39f80290e920d547b8853d04ea403c7ac879b103221e40e8872914990d563a6874923ae0bf648385850ea109d62b3890a820f01ec0e480cf020d06fe3e6853e820f06fc0d3873b020e23b20dfc1a70e7e162a083c9910f06267203dc1070392033c03d89950a42021c524407b820e01ec51e410780f607240678107037e09d4290833305fa021c1aa8029052a0aec2d189ad1c0628221aac7410be50bf639c82fb933a0eec4c841bf84ea262c29081be84eb263c39c821d94721834522421b86661a9c1aa813f112e138c5a44107820e072410e821a84c748cc17e421d8a42021c526421b80f629020ffcf591d0e28e20dfc0871435041e06781c900f607fc0df81071546086c1b5838305f6264210dc07b019e263a0dfc99b020f1cd4550899d07762aa203dc1c9037e041c03d8ad3143e086c3a0838f043a1ce427e8c0f214609d4131855c89fb1834531421d84361ed4156421b8e8230343a0860d0e7230a203dc107037e0724067821d00f630943da8c0a80f72b4c24b825f06f244cc39a862109fa194c05b8295049e170410d862d05a6023c08e807b030113f63048c0a843b287c083c4fd020e34fc3a081bf0392412457b821d0be71ce47b382bb0be61ed452889c7042209443ed888b141117ce527860d111e2d0a27ec107039206fc39c8570843b0ddc1de86250ca602dc14a896f0c3e3fa424b821d02ba170427e85f2820f288c0df81c90aa6041c3a781c9037e288c2a690490c1e0ddc1de86250ca602dc14a882d12de187c7f48497042e05741f890230b81183e3078e871499183e7ac87db04a2273a083c3790c42097c824860f077a194c05b8295049e25bc7f48497020e0fc474e460f8e6a2934304c60d1d0e3d643ed82511681181e28f8a5b0c1a291a2e4cbc90c1a2f5a0dfc1c9019e26640df8a950e822abc74087db10de2a943948739156106fe067899915ee033c0df89988b830e941de41bf819e07244c58741037e125c39c90490666181c2e085c88c0f1f6c43786070e522642303c7db1eb218aa2e4c2511305) (ReplayFast.packedGroup 6 0x22e005874d011504d6076800b0e9a03b404540a18daa2ca201fcd3f0d9a1d6c2f586468017002c01f80a1027e45bc35691e3239902860508906824b0b4452f40a18272002c01f870706f20284111813a81430a8c1948124807f241c0a0813f007e04d429e808b066202847cf868702d6232c5358523109e48bc43587f7076215542448a2b068628e20b5c82114d648bc4308149860a284209ac03f028204fc0088cf306623e7c343858f133648bc43588d7132100fe09a808b014200fc29189d0807f271c01f838b137d050609c808b0142475c09dca4d007e0e2c50840a186620dcc050800a827300444cc41358022260a092c08322cd0286151916c80e71a1c7cf406d8dde368453f40618a6e05248f984368017002c198808a807f120c0668c088017002c00880318aa61d240d6400b8116002c2a98011051e018401890791b1a1944140806b051e0e5c4978f8d043e0b54123865121f900c61478fe1072e0604036815d00623e7c357869b0c8204d41cb911501c6452c0e9821f0b3a43dc123403180623634328803f22a20a02030c08b0aa600447f0828f072e002c050865b00e64124092813f027604e430f922520f201841f88d7121f504e60b6855300223f84015806b0271018691684790aaa20647ac886f00c216644c04139802224bc7c68fcf043e0b5467d907904fe195c7c2864d17ca119409c8127800e15bc56041258aa600447f0800b01160e5c1478073030204947cf86af0d3619040938135a0f20a02093c15d01c641e410f827e824b23bc00885531fc2002c0458397051e01cc0c0815d006204948a2828106ae195c7908d70824b154c0088fe10016022c1cb828f00e606040ae911501c6452c10f82a7007e195c3288641024a15748fe4125884e0be2039c01100e601b40c04073919604fc168406d8416452c1a782a500d900c60398f6306ae190c01f400b81160a8c2a980111fc20a3c092813f02da020c2f08f6106c21c2c1af870d001a07b416f853f0016169412d84272242124c0608030824b0a8c0ad839900220c4c81881812272452c004815f222a4114092869b15c2183a092d1c707fd020e151815b010624ba036c20b02d6452c849806d20e5028639f808b8aa600440d64073a29601cc1704083831622ca039d1c700263d8a030ca7d15c624b48a18b0e807f34741418573238e44540fb40118342020c39c80830116068c2a990330e6a020c07f808b00c205fc06e892f0022056428482c52121004656980830116018406e892f01fe05fc0088ced0b8e40d4171864f0cf23eb4374902d0c922054096866f00760104767803f0d3213c201fc4e915f1004656985370106022c03080dd125e154c07f839f02fe1c240c382a302ae3d8405086d90dbe09dc13d826f06ca01cc81683fd025a00fc0a0880f0bde184c8ef849d0ce2180c0928699002104962f98191136d01ce569812523ae0a8c29b80c7011a04b4800812700e60b8c815825b0b4a16ac81e867108f2155409a881c80e7475c29b8073209a478c33884790672241a045c0830e6a020c0458d050116020c07f80dd01be24bc0cd902d102a071c3648457094203040f888c8838f0b4c3c5419b81be0374497808b010603fc0cd870903de142436b86dd039a071c12d866b1dbe43620e3c0830e12022c15781ef0a12068c07f86d70dba073406f80dd125e3444063819b05f2009407f86dd0dae191418e872104ae43d4060804f07ba085c27e8fad089e17c4332866f0c0210a412f87bb01aa1644135800711b212b411581c70f3a210431b85b50b7a3bda12fc13904be0cdc511425f8fb61fe431c41cd873e061c16682c3039a34520f7c08303bb1b2407f408b8106077412c816d011603fc0cd915b073e0c3c0f783570692452c7d985cf0c1d07be322828683bb037406f892f23a5066e15181570652056c12c91d301ba24ba09ac77d1482241c7ef80f881ff154412540a185461bea041c08305460ca40ab8f6103da16dc35e80ff03460e7c050807302f245b41a48ae9219a3dc456991d7026a0b8c2ae904d11aa333423c866f0cae0a0c06384e70c4e472452d413581fe020c0d18ae90dda16da050c0830b6e0a8c194815702b603fc0d1839f030e13cc86687791ee2060409a813b125e221c40a821f0a16143416a80a10336030456986f3065612bc53a84e908c10496274812483370b6418c412589ce28b2045c1590b2a1422041c4f30666022c12f80830a02020c04584f304be3dc419980c1073e066c09a813b02da205444385c10a163784050892f024a19ac32888be824b0e7c37f835507da0494213866f0cae0fcc68e419b86660e7c8e981810fe2451432c866b1ad20a1a092c39f07f241e41fb85cb01be0a1a041c4f3066604940bc86a5206a193c7b880830116068c12f8ad30d2a0e7c0c386410336023404482d701ba352c1b2845304e603dc1c383c703b9066e569869908a5049627986950d4a022c12f867503460ccc07f91df073e061c37b8125026a04ec0b682d905960b6c44390450a1a14fc1b1821f125e07bc1f98d7f0d1642b42aa412589e61a9434a855301fe19040458f7104be14d4199839f030e474c0c0808303360494164864f05af41e414342c9873e061c16b82c903a64114716425f9ee20ccc07f91df03460e7c0ac80c504be1424063813b23a6)) (q (ReplayFast.packedGroup 6 0xe0c12887db0f7a400c31887cf120d03660d080a10a3e04e40d188e702b206f406c800b03a60df40ed81cd066e1f743f188630fee16fc1d88a4e83b70e8c22a875b0d9a09e41608b7c83a71ccc0e6822f066d073618e834b0269036600589bd13ea03641b485390762383441183810ec627b419b831d069506f657a89068293068c4e041398342139c56940a1814206844e48a5b120204e40d18a1d070e44ec3ed87e30ff21fdc0a48901073e031452380c709060ec427c88dc8273028409c81698346287209cc0a114a6296c4e4800b13ee0e1c09d913b1416295c3ed832f10de04e490e414993c21984523413982ae1af48458316814304e405081a10292068c513848f13b105260d188f8827302840a480cf06ce147c0d08245028204e470683af0906139c52687db1492277c4e381950f7a44ac1088d1882930e0c1c389ea8273050412283670a3e2d3409c8e0d037a120c4ef8a0923621d041594141921623c447f88a111e5028628f81a100160e7c0d184e715a605640628141029205a447c80a1038f1b5451140a18a3e286c1d8881b10c616fc51288190ff2288c0638be50142064c50c41698342068c005851f028205a447889d3138e064624187e482d3002c0d0851f0346139c5698141029209141cf80c502b206440e388ff107e11e424483c7149a28ac19787790daa06542f6816923fe09bc33841c78a3e22041cf80c502b206fc3ed87dd0fc621bc43187f721a216fc19386bd1212241c47e8be5014106fe0c188ee8323242c52883b102c7208c3b181908293002c28f81a30282052447c8a1b0762206c43186931445052628f800b029223c44df89c70f5215fa0a4c24502b2147c0a487db0fba1f8c43788630fee16fc2aa84eb08f2186c0de90d10d7a08d40b181db038e23fc51581bf078d071e2aa847907620c9c58b88fd037f18841eb91ea837b242c0cdc48314a106460c189b8828327bc0a089bc831b289c2618a02829305042bf85d51429050650080d9107d04ee2618f4f0afd04e64e78a4d14da22844f34135863e2842085ca1f13c6298c4e588a11491036e44e89dc81b323d424189f481430cbc3bc8317062a21540f68347044214fc34e9076811740d41714083850a2852039c44f0c0100f63618a10802317b443f400b80223dc4157800b00f6139c01e80cf132500f60398011007a3dc48eb403d80221ce40418073055e002c0c6838f00f614dc01e84e909ce022c1b880a107a209d413681df18d611e452d8a3711222912050c2af001615c40c6408b855e002c0c68a6f0566289201ec08300e60abc0088333001601ec0c68373007a0a8c1ca868909ce069c52c8a5b12020dc4130403d80220abc005807b09ce00f2041c2af0016004403d84e71ee22722039c741002100f67b880d880230044157800b019e2662008c2af001600f4008818d139e020c0398a2281072f544478c1480e71ed4526403d834e0044157800b031a208417e4011855e002c0c6801100f600f403989cf144609440a487da80e70cc400886ad0bb90186411876304a2262a01fc251223208b2008c2af00160b4403d400b80163dc409c800b1ee2002c09f8011070a00fc19480610a4601cc6354061807a29aa01fc011007e297c50889b50646018201fc03f139e0044005813f094229ac2918a11136a0c8c0de82b70d0e4214520403f8022273c1b4808b0522002c29e813f06f21ab48b7864d070a3e7c267831d0aba43fc76f82e50fb60d3c7ac8abc8023022c0d38a22801700fc3a089cf007e004400587411331002e01f874102160da409282f9007e0de4383800b14220a8c194808302be0282005c03f0e6a29b4085853d08b2002c092904905f2036c52083271499042e01f87410e92288a06dc49b0c42168c05780db0562008a050c2c5229500fe008803f130600fc09a853d014223c44e489d3034e0a444e08f67139e0ccc08584e709d6272c4e19049011e17b41f889c702820c9c4e2410b9032116483489be814300fc39c89ce807f04d400880a1133626644c988ed0666139c2758995131a412401f808f133a14ec2f683f11322050444c898e814304d48eb853d0276066c3a6810b14de242452c8a2509ce13ac1b48a61146a4124050808f0bda284c22c83f10aaa0504527847b1485042e0cd874d027614f48eb8371037e296c50e810b145a13a452980a1141611642aa847f148d042e09a81bf1202066c3a68a1d0276296c19981d3032241ac50582a30216056c1ff41bf86e21c0c0cd8333027614f40c2813523ae139c27581c7039a064451b8a2f1a7e02845028459190624442aa922f0e2e28a434384b10c0606fc37f86bd0caa141c43c87d508d628aa0dfc5e70bc618ac32081be8323074c5318191056e48d20c8c29106e20ccc0c8908b04d2051a0e9c5ed0936023c21382910666412405083f10282377483c84c5137226ac48889a4839b14f427384eb038e0dc43818333030a242c48188fb014217b447b86e5190648bc34384b1169223fc35e86550a0e11ac84a41c78e9a23e450f8a172092023c2f683f10282286c44c8a18833704ec09a8553120e069c3a7413b8e7214f409a82f9120e29340928a6b1132290424d82910cda153412586d70b9e1fbc2a6824b0c8a04ea0c8c10b0a0612920b5d0250b31050605790f5004504ee33885e909f9) (ReplayFast.packedGroup 6 0x3e00791d70e82088a007c23b00d214f42aa800f012a1f6c0c189ae812b0e1429e8f5910de065c523846d21ba296c39c8a56801f14f411d855500d210d41c280ed01ca139c275848b0ffe210442980950fb6218412881830afe16fc04e89b9001e1e6c43c872d0e5616ec2b6400f870a14f47a6800f032d0256072853d047613ac2aa84e700d20e147ac8f4d032e025412887dd10c616fc06fca4d0e82293a06bc1850e0a222c3e9829f0299025602c843501da122c3ff88410ee60da400780d701be0254445863a81cb0e148fa8069070a14f40cb823b0aaa11b40e280df870a21bc86e8369075e1f7443185bf013a29b4062c74114dd01a61c2800b13ee07147ac89f50a3e0e1429e81850016065c74381c904761554273846d08d627e44fe8af50e8228044ff872d10e6218c18184b109a5003e02c848b0ffe1dcc836800e805701a400f800b13321d043b6802b10d9028674389c6813b1ce42cb4099873a0c6a04bc82300571d8c0154069803e002c4c3404f9382125c08190e9134d00ae0c18980803f068c027802b07461c240d080a1030e002c03488e702b21c94250801f230e11bc0358929236a039408b809d0a622a02034c04f00d200ac0d08139012e03dc39c83c7041a24ea04bc069034200ac5698139009e033c39c853723be155440d88631482074c126404f80d20684027802b0e7209aa027c02b0e720264050800b012e1c9425088c9009e05fc0f3841f20f240fc30c89b4812f00ac04c80df0995013e0d0806900561ce42a8824b0132037c05080dd0ff604e4005837d01820e8c384818723a6066404b82a90dbe1b6417f88151a2a0f8c2679195009d0266034813900160df401583a30aa21c240d080a111ce0964569815702da092c39c8adf19da3ffc10f84cf0f620f6c04c920d0379026629b91df0aaa206c43184e9024a28d204bc00b066901a60d180a1034200ac03480c511cd01a60d0802b07461544050800b028204e403484790912120c39c8be107a62b5c30e8bf911623ffc88e845e80d3002c09c837d034200ac050814f0d921ce429783a30aa21c246528c130cae18fc3268651013209648d2918720020f84231809700d2075c1d98126829f077401540998a5e061c0ab8155029e047c1f085df0131050601581a10e72241a09cc735005504be0b6813d026e221a08fc52f0a3610bc087402b8346028409c81a115a6153c0ac90230056066c097811f078e477c35e91c9038e472490f838d1405047e01580a102720684569812f23be002c022854f02b2408c35e819b0282220c07b921d10e6218c38b83b7023d050601580a102720684569812f0a9e056481186bd0336477c8e488f8825f028409c81a115a600ac0a08741025d0506050813903422b4c2a7815920461af4015819b206e1d040df912d02d20e7c0a080f6837f153c0ac9023030e1284298870720b6173c464806b013e10cc3fd85810c2a1b9c1548022818b0314250852f119201ac07283d3092634920b4c159225a0dfc90f40c589420e7c06288c900d603740b4419b83460684015813915a602840ed819b039a04be2a78159204612840c387070a62416c097912b05522324035809f12a504be2a781592046061c25085310e0e416c2e780c10dea1b9c26684c90aee160409e813707d200b42198887082e027c097419b8056076c3a081cc8057068c05081a10272066c297800b15a6153c0ac84a1204606fc89582a9119201ac1e99157228e043c01587111ffe10bc23341bf814204e40d08ad30a9e056481184a10336154c37a9147119244b41a291330e9d066e56981498a5e061c2a7815920461144386842d20b504e609c8149078e068409c87530291058e23d88fe8293052409c89c513a614840d1800b137a1f944e041498346052409c8a6d14462e4441f4149834604e429b81490e82477c0b1884f148a20fc50c4163944a20fc5374149834206fc48541398272077c4e981490906271a0a4c149139e1d040e589d08273068c0ef800b0272120c4fa81630906286c52680a10e820db4241848908f206841c3913b0fba218c30d8523115e28aa0b1c1df033604e600581ed02c604e40f78523107e288a0f7c13903420284535862115ae08c209cc0a10342002c0f6816306da14dc0f78523107e155440d88630e2e180c56b813883df02843a081a1144a0e1c09d913b14261f6c0ab839b065e21bc3bc921d0d7a13a418b8a3523fe2b5a0b1ca2714da14dc3a08a6f0a46058c2aa41ed940227bc1c38e2f13fe1d044fe41df834223c40ef81ed03b6068c0d084d5014223e4483813b11ee055c154814108f22c5c1e0817909f507b60d0800b11e9077e0ed81a3037f002c0d08537206e1554411876303be06fc47c41dfa06e20fc4a141db8342242a0e6c9d314a229142238a6e837b13a44b041698ff6455a09cc4e9142d0496520881f139d036604783c0814303640b480d914ae028406c81a1139224044f08a4704a21f8c3fb83b10e82475a050c0a101b2049400588e70272295a092c1250e72028209cc1a30e660df40ed40d98346002c06c89ef034223e4050851f14360ec440d88630b7e28943998a2281b3068409c80a111ce031c00580d9019e06f40e6851f044a074e1b388230ec60f244f341cd83460e8c39986cd0f9e0df45be827908aa0b020dec8f111e6)))) (q (q (q (ReplayFast.packedGroup 6 0x3ee57b821a80f3179c03c40eb892e0e9206dc115020502ce059858a801f089c007407b855e01ea04bc28d1155002600483f480f3194443e401f801e053c4e7400f803e003c06d811100f21cfc291853d01d6213c52288a9078e025a075c53d11fa226447f407981d601e4249811106e2148c457886b0fee036c0a78203120d01e603c814f146501e60a781110a46036c00f853d024a20743be8907091226d403c80fb024f033452641258aaa122458b4111829e0494535401f803e053c4cc40eb829e295c0a78111024e03ac2df886b0fee080a075c0eb029e29aa088c111029f1d3400741258e92003a075c00f0e6e049428f814f01d629b41218a4c829f007c0758998824b036c07589068223036c48340eb8e8a003a06dc1a7001d036652c84e714c102762d286b2813317b408840978a7a1d444134087971a16fc603404f915e2dfa015cc830b7d003e007801f19e5003e00f802b131614f44e0804f1432003c39a8a251132286a007c02b144e007c015898b0726013c50c8521001e031c50d847b1811013e015804f097a289a027c01f0056262c00780c7001627bc4e0836d009e2b1c3cb8863092e021c3c78a250b7e1232022c151055100ae022801f0056263c00f800b130e264404b85168057007c679802b008b14f400780c7070a065c7ac87db001646ac3cc402b8056007c085402b81d600aa01fc8730f2e00fa007c01f0aa606b400780450979003e007801f008a2a6c4e08a191436226451280878e82288a037c3910ed101867ac886f11a5003e022800f1445013e005804f13dd003e005804513de003c06c804f877e013a022c061008a0264037809d0a4214f406d8087138e1cd413140db81b626ec45a873513d102764e289dd04a207fc3ed4061813201bc00f8983131e26140308786808b02640378045013a17b43a0812501ca477c09489df060e293a094c08708f627ac37289e8824b007c092409d803e02740728117949a148404389e6813b263c17d8984808b0264037801f0016027402291df048a045c0728165023312141e8409d8132007c0378741133229b40728521013a279c3068a2a81cb08744ee40c3839218344fa40a18a42021a04cc06f001e0264322803505220e84878814f011e126c08e922b0186011c875872520f10266037801f0142039400f81250a7a095c04c81290232145c52782b7138d04661488819047604642ed89d28253290c454840d1489049633381179306263c4c88899133503963a0801f014326640928a410a2e293204cc00b137a27cc4fa889913fd01be007800b092e028439a804502b2045c0b4808f07a60364072815521d6109c45e845f00de17a434385630d6619f42519157025202640cc8a6b026a09920ccc00b039227d43da89fe82d3045c39a81650e72208404ec9e7013a29320b2c9db14561ed451a41178e6a007c08b801f0b1e26144c8898d070614e43df4159801e028414886450502053c0aac0e52115053e14886451199047e19289b482171ce44cc40a1823e0284007810b01b2053a085c10b029f279c53681478c1a2932085c7410272042c4e18a2b1142276a085c1390e0a002c022818509d2042c5f781470c1a271c4fa81711411051e29e89d713be27a422c847f1f6d04e64f58a51146e29bc291809c823f028400f8983130a267445089908143003c0578497023e023c1e980a1084e422c3288034823f047c51984970016049c4e78a4d08fe26d408190e8824b04944114127801627f2092c7630892273a08fc00f001603ac14882570e820114092812717de047c09c852314de27fc509831f028340940a3411f801628dc51a811f13e104e629e8257001604e408c855508fe294452788ad081904664118763023104e629e8a0113ea27b423f84590aa9049e00589f9116e298c2068a60824b095c00584d509d20e9c51b8a35023f228c20641198afe11244df40eb803e002c4c3866701d6045e06c899881d726444c684e908fe26544cc874117de163c4c480eb0aa9039638484a10a9a456405083f1026e035e0c5811e814345641f887fa812b14844c7400f801e025450e409d871e034c23f8c08812b139c275800f012a002c4f789c11446285c50f85ed011e126c08883ef07e2075c50d89a7038202744ec82bb0f4a034c3ca8a02813b0a443a08af5023a2894513845d0b7e19c4430863102c9025600f898a80d33d64437803f89b245c2007c02b0016003c01f89bd138a0d9c4e385171046267c3b1890e807f003c01f8a3b0476145c523403f80d2003c04a82510fb63d64743836923de0f4451c803f038226b201fc03f087e256a04ac069012a3d643ed88190306003c04e4095870a02540e2409d9356145c4d640958a7a01a400791ef012a027406d8554813b208c3b18183134102567a6853d070a065c0348369001e47bc0c280ed052208ec2aa84e7013a025411b8735041e028428b80d7053a1f4c3818a4e81af1ce427f40a1a46a2bd4520409d90de01640c287050e5a1cac23685bb013a1f4c06b888b054219ca04ec213042a046204aca450a2e2942034c00f001627cc11d851713e9003e005800f137a0d9c03487db21fe0c944cf4069870a14f47ac886f032e01a405089ba80d3272428f80690aaa139c4e789cb15ea274c8b289c680d3002c4de881b10c616fc4e88741139d) (ReplayFast.packedGroup 6 0x2842738901206e0e4447f86350e5201bc3c08873006223ea050c009120e1d044844099801223fc1dd88fc80c3055c764404f801223e201fc0210346002400f83bd0a6e018401080cf007e0dbc291809501f602841e488490fba11e4431804f0012007c1de84e7017d018601080cf007e148c3878095001202644658537017203ec1398848807f00fc04a801f001201845378095232e29b2030c029012a0314613403f8042033c04a8009007e007c1de853700c202844248487180a1d0460140a18012028205cc1a30041018601081a301f500fe04a8521148900860048020806311e41d54021806200844c24031804200c401f8783132100fe01088ec80630394010c0fd006214f400f83bd020600840e480b713d2148c1b78243007e02e4431884709d2155423c89dd115e2d6a010c103003e0ef407e80310a7a06140f1816f01961e5c274810b0e0a183432a80210a461e8426b875908520184312857b04621d3450b406182de1e84030874d143101860b78a408043007c5218625182a0184010410b83c63d6440c809503a1041e04a8a6e8207159c05040fd81fa03fe3a089e681fb007c018853d0e921d0490480fd03c61e6c43c80ff05e60d9c4fe40ff812a223207ec7490e82482435b853d012a028407d82f306ce280207dc095144d00c6018820500f500c607e803101f6007c1de8a5901fe1d3416840ff8f42287207ec8f3014218344b680fb8c0a007a075c74d11f1039604a899c81870d9c1e440bf812a296a05cc069103102de04a89ea8143242c04ac095016e002c1bb80090052028418680ce816f025439c89fc812b1ce404a40b391da443c4c240958e6a0252050c0090e7e33ca04cc029003d02565358009003e00a456985370a46025404c89071482121c2aa88230ec6060c4da4099812a02645358009003e00a456984e706de148c0508a57149a1e7c095881b1046266443187630aa203fc38b87150afe180c3438a1118ee055c022880f025e221c1ef80b909a102860048906813302545358009003e00a4569890713ce0e0c2c28e2e812b1cfc511408581a6032c47f407b877a007a030c3c10af61fa40448892807b0a347c4403590c622ea010cb5f0c1a2f8a004c1a7001212f400481a70342007c14a87350042086403e8739046e031c4cc83850a7a065c7ac87db02a2056444f811f13f9008600487390042002439a89e7149a1ed45354021801206840854009834e068400f82950012286c5118a27131618343a0839313b21e3c010808f093602641e2803502a2286201ac47b0a2e01846044021834e002451187410f1e289c0d0898b143618344ec8393077e30243c080c70c62409401a40098342007c14a80210012025401e8219024a185c08391d6807b148407281070c0e12ea004c0210936023c0d0801f052a00245368a51133a02641e2803d00f60544522407b88f6145c8e280619036031c3fa8445023900f60048a6d0e8229bc0d0899d14a21ed44f54009803e02840a88061014201ec010808f003e0a5400480990bda00f44f986bb066626ac83c8894807b023c04c801f052a030c01e851710321a8c426403d84320a544fa8a4906ee1eac07d91008013018400f80a100f60e1c010849b052a293452089fd016e11ec28b80b306d64714909921f103229ac06386310d46188c1148009007a0fc452f4061803e0abc08a8367014201ec010849b048a007c05b87410bda02140758a430dca01843ed80bf064a26aa042c367003e0a5452780fd14120c7c042815481fb0d9c1c3832f022226b2075c47b0a2e1b9440c84590d46284a061c4d520d6422c0348e1910320e6428b8a08816f29345208517103211640cc40a180f60084047801f052a028406181c920d6183450489ad149a0cbc2f680fc814301ec00f82af03360d9c03d83870042126c00f8295022e1d042f6812913be293c28791310c0619c43188f5121b901ee01081a1003e26644c887410bda266c372847b131e189405b81071326139c08a810d00f5008605081190206028408c85230a42147400f8139037a189405b849701d600842888147043211040a741398142007c1578115024b477c3a08b90823306844cc87410b1d02860df80a1020729b409287410271028600f80a10232030c0a880a10232030c12281a70342007c0e28a410e82040a0e2c0a10232030c0df801f052a071a061c07b0185046605081bf003e0a5426a81190c4a02dc24b80eb004214bc288814720a20e9a0a3c0c3039210740a34119838a06fa050c01f055e04540df801f052a02840728a29147211fc08c40a1837e007c14a80a1038f1dbc08cd1c52426031c31888cc81430d9c0df81a1023202820e2c1c509d228a20e2c4e900d2157c51541bf834226644c68991133a1d0423f81cb133506f629091df079647ba04ac095020e15f20cdc11501c906663518a1082d30ca41e6416586ce433a050c9db145626340508a2882b3477c5128a4313362f0c527415586d623aa081c219052a053c29189f314320a2451c8a29131e1aec23f81030aa9054631285f701b602dc086414f93fe290c1bb8652824b007c0d082450e82069c14a8a2714de28dc528899d0a4611fc2aa88230ec6227c041c9b901060c9435d8a00818706844c380c3140104461928676821f11e4457410388b2281a06bc0d7021d)) (q (ReplayFast.packedGroup 6 0xd20e5c4070e5107260d48034838f1d1c51a41c58fb63d6447d81331455064e1c3819283830fa43d183e6837f3da42d586a9097e10b41f441bd8f4e080480b41258e9a0372043c08714ae1a3c5354087810e06ac0924087824a021c0d28028810f2e6c5bd836b024a06a40438946820f04cc06940b982be1b6c15590230171040e04c836701e903fe081800f020d03b607680fe833b0bd46f740ff832e067407f41bb88aa03720dcc28d1f75068e58f8b110d1e2b6a0bec399123d029e7ac85b2801f026400780970382029c89b81b4814f068c07a809703820db43dc87b7014e1f1c3ee80df097205f415e400f8346025c0e0800f036b002408c417d867611a2053c7b70fba03b40d180f5012e07041b68435044e030405380dd0d1a370c197817d0141068e07a81a3034f0c9404b41a3801602620cec0db014e03920cdc197143106662cf804b1ebd065e05380f683270da44604129896e04a20c8d19118610636020903a80f308d403c86fe830f0d9c48c87cb0711061654c85c916a902b60568d7d1c1e07ec70240ad815a35dc0fe8d74815b0824056418394e62b14573860d15dd05be1a28d2a828f377417285a7028d058e7958f33087a37620adc1a903420a2c062810f01a60a4c07a80090f6a04620acc3292015055e1ae83c281ef273c3a580f682ab0d6c00282dc829f002c06d414780960fb209cc0c5025f1ed4069412b8ba607ca03bc22b00ed04a62048f99102d002600490aa824b002442c411f801246ca08ec0090e3504660048a66822f002427a4115801213b2088c00914b9043e0048996821b002454b410b80122f12083c0091659040e0048b8681ff002459c40fd80122cd207dc009157d03de00489cc81eb002451040eb801229a2072c009147d037e0048a5481bb002453240db8012241206cc0091605034e0048a4a819f00245e340c580122792061c00917a502fe2ad842681731ad434240b78e161c3429f40a9933e029c4d540a18012283a04bc0091365005e0508739002d00d60048a30802f00240d490ab0142025c0d080a9184230b45ff8ab3006a0cbc00490ab172e005c58d811501b646dc59e40a98012068404b80a10352005c0548b9918462ad458e8c01022a036c59f91b7065e104a054c00906d606848e08017013202a408a80db14ba002409d8a0f065e00244d991b7139902a60048bfd17e22c0c54f813b0c1a0c945d58b63065e19da01ac009172e00d42fa8bb2812f00240d48017014227ec52e8a69034204ec4cb8a0f0152279404b8a4a81530024197838706ce02a433b409788561ca443b875f012d028600481a914c9026600489fa812f150431a80d308ed02561ac8c7e810f0e141d787db0fba3d644318133010e3052041cd971e0e03d46e7407b81e63852037cf091e0a10240048f091e0a394440b84b709dd010e17388cc807f1f6c2ec403580120c2a018c527036900a65478ab680430e640f5907302b5007e30580a70466207a007c36f0a52182c2b483410339002e1338009808601bc007801f0042002c0dd8219051a00241cf818706ee33ec3d5864105063f2431191df0c0600a401f80310a6e01ec1e391c90aaa1b0c40d8035142501ee0378043070e007c0c38021073e003c005821903760a34004837719f61eac32082831f92188c3018029007e242447788f706461dd2021c00f003e008400581bb04320a34004839f030e0ddc67d87ab0c820a0c7e4862323be00a401f80310a6e010c04a80f70aaa2064437818c80df003c00f8021001606ec10c828d00120e7c0c3837719f61eac32082831f92188c8ef8603006214dc04a82730aaa206c431806f1176041a037c00f0016008402180fa807f0ddc0e78c6702ae0ca42db85d119a1007e0078009001600840218cf2801f002400f800f0e9a27f2007c01f11ea02545008031001e27bc01f81b913fd007e004801e80d307ac041401f806213a403d803f00d2025c04c874d0142148c00f8029004202dc0378a17032228aa05bc01f0052008403788fa8143007c014802100de28d204cc097006213a4273801f00520364516890101321d3450e40998bda1b9424182ac812f00c427484e70042007c0148095146e296c037c28d078217b424980891fb640e2034c07b007e01a43a6803109d201bc04b836f23be026450b920d0fc9026600f8021051a00c429b8219012a17b41e385550dca206440d8a19143621bc3fc8863031a1c541cc832f0d0e1bfc35e849f0c620a0c0638192812f23f447d80eb0bda058c3724069806201bc5218909108e206441180690ec6266c0d18a25070e17644db406fa3be00c429b801f004202541398555051a208c3b1874d00de289a03dc097007e00c404a8a6b120e29b4101881900d201ea04bc03f0aa602543a7407b8346266201fc00900f6007c3a0837b004200fc168408381ba025a037c021012a020c19b403f8a6200fa027d1590536451a01fc62310d20dd2018c01f00120ef2010c0210346013c004803f00de02640188021019e277c4f484830a461f9204cc03101fd01be01888f2809f00c405b403f93b200c605c8031007e1e0c0768021019e007c1de804f06ce030c3ee87e310c61fdc42384e909ce01bc29181cb148e28e40878a2a80df00fc3c180de809f1e0c50d4031809e00840678367007e007c00483bd0132) (ReplayFast.packedGroup 6 0x3c092802b021e034c00580c3003e03dc075803f0d763fdc0b440178132049407a81a7024a03d40058017007a0314015810f070a034c004811906d63d9201ec00f0056043c09280f50016002408c836b0186078407580dd065e07b2007c0dd007a049407a800902320dac0508045001e21ec3b180a322c5003e09280f50016002408c836b01a600ac08785470e7203ac1c280c3003e03dc396863102a2003c2f68d21157619c201ec12501ea002c004811906d60284015810f0e7203ac061803d008a013c28382ef0281013e04b887b0ec600ac087812501ea002408c836b070a06da022c0d30056043c39c80eb007f1834062403d8142049407a800902320dac069802b021e151c04b8323086d00ae0d0800b824a011400480db023203ac00581030132007c07b80f501a6072c2a280c5005602840e1831f0afe044470f80b50fb61f7435e86311eb2218c08385bf073e153c06f803d03b2408c0a282f68057049407a80db00160264015803f012d00ae06e804501d6002408c812501ea036c06981cb018a0e6400f80f70a8a002c0818099012e0c9470f80b50d7a18c401e80690371007e0158099029e00ac04c801f01420684087832901860494004804501d6046407a912f0fb641a409c402b8056011639c80dc8057049407a81a7003e028409280f5055e00ac00b815f0012046406180eb070e0da41d681930fb61f740728f5910de218c24b85bf01be06842508045021e1464069809521ba141c45080c70c621af40628add015d00ae09281ad01ba03ac3a08119024a03d400f80a10056044487386bd065e0184027868716921492027c01f0142049407a80db0e820464015811121ce1af489787dd10c616fc06f8061105203941138efb0c062b5c292402b824a03d45a380df03be2c4a00fc1b501ba00ac0ef812501ea036439c80a7021e0da4075801f066634fc08f8c830e2a1a1c05185490e060e0421b8e1f113e051435e82f10fb62ddc03c402b803e049407a80d90e72029c08780eb15ee2444072401f8132049407a831f053a036439c80a7021e0da4075811f003e036c061870305d215fc0b8802b12221f6c3ee80c501ca3d6443787c5009e05aa06cc739014e043c088906b01d5029e00f81a101b5007e09280f5001602642bf87db1eb2041c0058099024a03d418f83810366037c00f80e501ba1ce404c80a702920442053c12501ea04ec07540a38646025a008c00f09320492007c4990926039424d8499002203d418e814f01b6025c0698099001e03140b287db1eb21fe4083847301d6084c35e81870142463436f86e12119003e24c849b01b6053c00880f508f2003c07b80d30856025c108828d18b61f6c7ac87f9020e06ec075854508e1004624c80f50932124c07284990936036c04b814f020602641928011021e029c08340118932124c24d80db01b2053c04c80d3014606d40508d210afe1f6c06e886f0e7203ac2a291f100224342051c09701320c9407680a301f219bc109880b1e16093c22181771e0903e604c832501a610ac081847901d60e1c2a283a90fb61fe423980c5042211c206cc4990936053c06d849301f203f407f80d9001e03ea07ec0fd001e042a07fc4990936053c24980db01f203fc0608325042903e624c849b029e036c249809701f203d406980e501320314891876102c903e624d8499012e053c06d8479042e03e43bd877d1eb21f8414680f50132041c2ec81bb070e03aa10bc49b0932025c0a780db04230a3410c80c7046e040c07a80d3013203ac06683250a8a043c1088631016908563378dce8427195c6524211873e06e2107c4bf239d083604680890769082e5638b0e84133d7c905891a8057037c01580a0813f14ac250809f0a3506ee10c81bb21b1070e04c813b0141063e0c781f303c636620c7cd9b006a3c420adc74704b504761678116821b043420d8eaf021a10847598179023a38e2086ccd902b6001c2e285d31d663a7c0e281731d5e39dc2118eb50b1206f4086415b83c607bc757818f1d6504360bf8eac819f259c498860b12f5030e14880c501ba0a5c0ad81a104221ce40e1810d019e030a0e1c15b0342034c447810e82b7056c07b40cf8386033a096c18b031204b2102c2c7149904ce0998a1b22a6289a099d0bb1eb214640998a50804f14ac013403f821e041c1c28f59007d041e083810e840714540f781e31e2507fe20085d6822f100408b41fd88020f3a0fdc4011dd904562008114806b102c01a41f7890200d20f9c411006907c620a803483df103c01a41bd8b7206f20abc35f02ad05561a6815483db0e4c33b41eb8b4212aa054c0a911dd078e201803483bf149c06f412f82320314097810e83bb39d4811419d83ba06746fd82eb1c410676176819c83bb37ac70940d789421ff4811815301ad032e065824914e1032e06580cd1591076e754851a83af18f43e4846509ca10b433d40f389ba138412a407b9e0e01ec6cb40ef81de03cc6bd8db483a709042f28916820b0414213803483a310fc6af41cf8c3a1fbc05b87c0839b1d943f740f381e603c46b940b581ea209407540af815e02d401141c782c6375421d8dd6813f027c572406d80da23b20e2c409006b00d40e381c5142e06ac01a41c99d3a48c20e2c1c5146e1cf401a41c5838a07344c641c58392071489741cd834a))) (q (q (ReplayFast.packedGroup 6 0x1b6c04e408b812e10e4358808a813b1f9c37382e30d0207947d940978942037a03fc07519b2014a03ac06700a601f41f780310cba174c77482031369019e02981730b4e3e4c016c02d018d014e01e80b500a6019c32e809500fe02bc250800d04aa01d442e407fa3aa430c0c6800d01e5019e32e80530b4e00f4055807d0c0602d41f783f1016e0284332801d039a01d41f684a10a363f3c2fc80671ae214fc03f818109ca04fc36d907900d220aa03fc0ab00fa05b40af878901ba41e48ee9067105501d605a8015031a13740ed40538cba041201ec65d02fe014c1f780b5020a169c1f880b7007a43d43f78583039900f60bf817500a60fbc08285a7016e00c4010817b015600fc03e80b500ea0ca483c803d0182237c317855d0cbe04042fc85fb041e02fc6e383ed222a0a1c14c80ea807b02d44018377094e00f415384e5231602fc0a3407582fe014c1f781050b4e02dc018802102f602ac01f807d016a0cd40bb80b9008a200c080853f013a03041be85fb017e197c03f83ed222a199483d8d71012e242c03a869f1e45014e0ba817b02fe02ac03e80090cba00c404a8105004202d407680af018e128405f912900a6173c34d876b097d03b608287d7012a02d486191d51fc618942258665039e174c88a80eb9ae201d4477403d816a4762005c03d00150126024800a802f005c005400f801e002a072c4910015009e013800a81bf3f1400540dd8412002a06dcfa7001503660cc800a81a723a400540c7919e002a062c3210015030e2cf800a817f3d7c00540bda012002a05ac54b001502be295800a8157069400540a7892a002a051c743001502862ac800a813f14b400540998ab6002a021c5c50085023e005852b0d2d01e6005854b013d01d6082855d216501a60bb8835020900f60af8009007a1d1c008874b0a960fc411a831709ca06a488d84a90732008c03a8181083601a4332828d04de0d44060883880d300242a5815f09ca12a418b911b07322ca403a86b50302106c0438f251e3a3c5c0558e548093152c004815f0bd20fbc32e8651009208d418b84e52236129c2278bd8809300240af83ef0bd21d1c0d286db04b614fc32e865100be00440d4874b0e8e0fc420c81e701c606042ac892f1e9620d40c8824f1ae203dc4ba833c802f057c00480110e8e01a401e8b4f035606940d4801701ce19c414c8079011e106c0c083f1013201240a1816f1655026682481130c5237740b7408f80f21d1c0af8b4f001206ac0d4801100d2005c33882990ab20c5c36d827d032a152c05f846309b605e40ab82531266012203cc74702be00240d581a9002201a400b86710532069407383170dc61b6c0ca823f00f21c8c29f83d514ea02fc35a82a3041901e60af8009035606a40088069002e19c414c823f007a0c5c37186db06a6065405e919d00be026c29f8079244e216c0a1891480f315643a380bf0b62416c0bc81550d69005e0af8009002e00f6046818d0079005e0af83170fce1b6c37188030fde3f2c42d8fed002d01a60af831706a61b8c39e854b09b6192c2ac85fc809300c43a7854b017200240af919500d20124162406982ee158400bc1a5001202fc04780e70b3e00c426a8179002e074c02bce2b1c4e04a46f340318e96002a014c10d1e3a39542028f0c8013002c2ad8008801f167c7af81990a96003400740218e8e002a00bc747010d00260af800902fe14ca004c00b02be409400483170652005c082817b065a015c5f781a50a9606a427288cf02ee409418b831d0e7a1d1c01085730b960fac1f29115008e391431e80970cca189406a8d7101ee060c486892502c22472010c8cf02ee409418b831d05ce0fec00981c107d6430c31e8575244a0084146809701aa060c184833713021f6c3ee8f5910c6144c7438b0d00622c1a010c67102fa192a00bcbef209e0182004d0250dc6137c26d82e707f601e4004400f9be60fa400b84c08013025408286e1001a2fbc00481a9001e116c1dc400f97de1b840078009035204140148d7100420ca447781770a0900866c680210b9900a604a800d17de1b8400485590a3606ac0d480190dc61af43a386590cca01a4082800f00ae0afc5f7815f053215741cc82871066044c2278311002e0c7404c8975026600a204cc0d5134e23bc19b87db01320b1c4c0409994ee14645874069835606a4082800f0dc61b8402b8bef02be0a340348377047a09f418e8543013101a602b82bf17de057c05082a3065201a40e440a182ee05bc129835702ae0c44091831d0133025c06a8183066e1f6c7ac88ef019638a40fb80cb041629da04bc97503460904056407989b61b8c1fd84df0dc240945f7807900130494004874e80f3156400680570cd6197403c801323ee063a03cc15f099a167c0bd81eb0b420d4c22d81d680af057c006800b0a96156c03c88cf00d21b6c371909107f6004c04b874700ad025e08281bf012b02546a381f118a502560f981ef18ad01e6005874717de471c66c8bef0d6a0ca4005855b02be06047618079020901f60d4800a80f340940ad831680d30ca40af813f0a660562030c66b031d013e0cb8a38808b1cf4005403f8356002a01ec55b020900ae1918a10803f058c0e881c6802f15d41ef8432801f2324895400b802e00ac005801f01ee003c03e812501ea0024097400f802e) (ReplayFast.packedGroup 6 0x740508001020a00fc0028ddd00fa008408d912120b636c41278d71019d005e02280010022041401f80051bba0fc41f780ab00fa008400e86710f4a0a341378017023637fc0678a4d019a266200bc07d015602a45908a7b16162c1423e892a800f001c00b4027808a19a2012c02503e200d469d402598ae0714627401f96962ccc5d688a1176d001e1cc86330226050a001c53f0c8201ca000c00100fa01040328870800305cc0bf8179015601f426a8001001241e400180071cae3a4c772801f05ea4244797401f80ba3ba475c81af02420194048803b1baa0094831878d0f221d543d780931c3603847a38257004e3cb2003c00300fa019400080910076009400490791dd205e40b980ab09aa001c00f8ea31cf237140d8805d02420bac0a6878d0f221d543d780931c0203847a382571d8e009e2de81e8803f01f401f80ab02f205cc04b800100123ba483c8003000e009c00f84b9136a081c0fc8eef1dea17148374027812e3ba483c80070e72009c10381f903ce3bba013c9af097212cc4d380a308ea009c6358b22804f47c44db40079c6238f472481f905d62692001c07d00ca0004048803b001241e477481790006079c04c8006803f2f345888323175d001e0e281e3012e00740038e6903c612dc15a801f1b9a01dc77c401f83f226ba001c1e7000207140f1817f01a50006032817302fe05e4055803f00fa1354210808d083e00740008003005a396472e843b003e378c013804900de089c72d858d087608fc71d85ff00721fb43f9883d0eba41947478e5f10ae391a013c0bd1b7603c447e401f884a039c05e80271b75000e000841f003a10840bf8179015600fc03e84d50006386c21280e7017a007c6ea802791fa01bc146819b009e0b1c0364003800205fc2108f29083e0074795858902f2395c0b98e930242135402c8117023a2034174883720f207fc2dc8ee48003107c00e812d011a10840b98179015600fc03e84d50006009c0008e95024200bc77782eb00ba0472017c4d502f205cc210841f003a000c013807d007e02ac046812d00023a54090907905d200bc7118059023900be210812b1e2500061f784d5022e201c40287851fb203a48368e7b005e3b1474b81210f4e3bc483c806305d23cf483182b909720004098402f8b12135408b88071fb239ec4068837100a41b420f8fc303fe08042b585b500663a8c73f8ef31db604842bc8e0b02120164191814b006e067c0178dcb047e012201bc0c901a22552019c06509aa41e4174803302123a6442b8e84806700cc70b88551e2900ce0958ecd1c49009e7318e311cca16240de81171c92203441b81ff0b6a394c7668e668007107c00e812d011a10841f7806502f205cc055807d09aa00b4013858d022e201c4068fab106e097401b8043000607f4806867f000e018c725400389aa045c406883704ba201c41d8001000600cc0298e331c961bc408e40538b1a10ec0ff85650b6a184411380491b7e36dc42b8db8809302ec060809b01b5010e26a8117100e3eac2c68e6b1c9e390c71b885f20f2018c6de82e91ce6109425a8de503fa0164001811c806f081c7e1402789aa05cc210808d083e007401681791cd239bc21d80371c82009c2ff403782f213540b98421011a107c00e802d1cd239bc0218e71087638d409680650b5a00da021c0270e4d00de737859307de13541808e4d05d6017408b8807100a3eac8368fe703f500b625b8129006e04544038fab0f0a07f42c3859b0b263a6c769907f055e0752013cf97022d00562e285ef002a05fc0bc915e802b1684030400f8cd60122002c021008a00140078015017e02d42e284190012462c0ee4015800a008400785a10ca219ac02280ab094202d403e817b02f205b409f813d20461af42e78f49083220bc00482e700860cfc6b8807b08b6005401380b30fbe3242013c655010a275409a8238802b305c0b381f71911003e05a8097018605b409f856320450016002809702f20412002c00f008a008400a800502e600b200ac0b502ea408c2e7918b06523ff2002c00f0b56131c25080af016a06040ae815309c600540028557009a035c0c580270a360fbc218853f0d36075200ac4a1001e131c0c084e302ba16ac057801d016a014c0aa869b01ae00541ed83ef15e214fc0c585fd00bd00560578027012a005402a4053801e131c0c0815f20f235fc0ae802109ee014c1ed83fa80a7131c0c0815f016a01f405780ab004223bc2d586b300b605745788583014a269c7e7809b00ae03ba007c4a1016a01f400e80c3017e031406c817b02f205b481185cf001e0394004800d012a4094173845b011e00f66bf88ef007a03ba007c0bf02f2014c3fd83f1012a003a029c0bf02da128405a90230b9e04dc0bc817b01b203140618021015e01f400c818b07f60f6405b807920b610c404d853f0172014c04790791055014e25080ef011e41e40294057826a2b6a029cd7f007b268c09a89a68053027c0c58f7a803b199432e807500a605e40338097004200f4018807f003a16942d482e301120ba40438028803b1934050808d0c0600740bc8097016e022c85780570a7e17e482d800b0113439426289b480af05e404b86b5011202ac03e80b509aa129c05c851b21ca3f3c2628087050223bc0658056811701140468179012e02d404584a703ea)) (q (ReplayFast.packedGroup 4 0xc401f80990009003e1f2857307ce004c1fd400b8132002c01880030012003c0008e111cea00fc00a801b066a0602007c0010209002e04b813f015e128426480310006002405a800b03ba158c33c85c30e6a1b9a005c0af0942132404b80310006002405a800b00021c1c39a80250a3605b437a82348017025c09f8031015e128426484f70006002405a8cd907f6009408280190ffa029c8948fff118a416a001c03f0062288c0558003000e266418e8204800f00c403e8906800701f4008803f000617b4002800f0cd6241c05589b50002288c015807b01060fc402840038002004408280030302057c003801f0016013483c8d7f006226d200fc011020a00842d585af07b200c4171808720f203544da400b802200fc1f680310009001e008800109ba0fbc08280b521ea0f5457880b70051000e008800107e20fbc08280ab00fa007401f816d009600c400280070a2212a425384db008a002c011802707aa18f4058800300a236140c281d3033a007a013c011020a377483c80179afe26d2003c00100220414025816d07e20fbc055807d003a02d401f8007013e0f5405b80290046038c497818908b6075c03490790079001e0b680b509ca00040088105007e001402583f107de0fb42ba8081004e011400380170c9609c436389b50022) (ReplayFast.packedGroup 3 0x188001007e288a000c02100020dac53540018006000400381272101000e05589988003000403e8ad2800302d400180090062002c007809f014e02ac01f8001001a001474e80110026011c22680b123ee0fac619802300d601c403e89b5015a35fc19a87ab03a5004e008800b0006003c0538031007e001474e8001003a011404f80090f2618f412780150cd6004c83c801902ea005a008c00b0006003c0538031007e001474e8001013e007402280110f2618f400a8013003205d47089025002d006605a8756802b002405a83eb15e219a4272401180fa011c912905307d5003e0058003001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28256 : (runProg 6 (evenMask 217) (s28256,get4 s28256 0) p28256).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4157 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4165 := (m.poolC true [13, 42] [16] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h24 h44 h60 h64 h76 h78 h80 h84 h99 h103 h108 h120 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s28256 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3691,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,(R (R Z5126 u14 14) u78 78),Z998,Z998⟩,⟨Z1818,Z5810,Z1818,Z1818⟩,⟨Z2731,Z7085,Z2731,Z2731⟩⟩,⟨⟨(R Z165 u12 12),(R Z3986 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1197,Z5217,Z1197,Z1197⟩,⟨Z2037,Z6120,Z2037,Z2037⟩,⟨(R u113 Z2934 113),Z7324,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z382,(R (R Z4761 u14 14) u78 78),Z382,Z382⟩,⟨Z1391,(R Z5383 u84 84),Z1391,Z1391⟩,⟨(R u109 Z2314 109),Z6440,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3105,Z7620,Z3105,Z3105⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R (R Z5057 u14 14) u78 78) u84 84),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1554 29),Z5612,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2515 113),(R Z6794 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3763,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1083 93),(R (R Z5143 u14 14) u78 78),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u99 Z1854 99),Z5855,(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u120 Z2774 120),Z7126,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z244,(R (R Z4147 u14 14) u78 78),Z244,Z244⟩,⟨(R u29 Z1261 29),(R Z5282 u60 60),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 Z2110 109),Z6196,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2985,Z7490,Z2985,Z2985⟩⟩,⟨⟨(R u1 Z408 1),(R Z4789 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1415,(R (R Z5416 u60 60) u84 84),Z1415,Z1415⟩,⟨(R u45 Z2331 45),(R Z6486 u24 24),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3211,(R Z7680 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R (R (R Z5074 u14 14) u78 78) u84 84),(R u80 (R u76 Z808 76) 80),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u93 Z1594 93),Z5656,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2551 113),Z6833,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3818,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1134,(R (R (R Z5162 u14 14) u60 60) u78 78),Z1134,Z1134⟩,⟨Z1941,Z5976,Z1941,Z1941⟩,⟨(R u120 Z2817 120),Z7209,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R Z297 u78 78),(R (R (R Z4178 u14 14) u60 60) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1330,(R (R Z5324 u60 60) u84 84),Z1330,Z1330⟩,⟨Z2171,Z6276,Z2171,Z2171⟩,⟨Z3012,Z7518,Z3012,Z3012⟩⟩,⟨⟨Z505,Z4826,Z505,Z505⟩,⟨(R u29 Z1477 29),(R Z5507 u60 60),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2394 45),Z6552,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u128 (R u120 Z3301 120) 128),Z7804,(R u128 (R u120 Z3301 120) 128),(R u128 (R u120 Z3301 120) 128)⟩⟩,⟨⟨Z894,(R (R Z5091 u14 14) u78 78),Z894,Z894⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5717 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2602 113),Z6946,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3873,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1169 u24 24),(R (R Z5181 u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1972,Z6020,Z1972,Z1972⟩,⟨(R u120 Z2879 120),Z7249,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨Z347,Z4381,Z347,Z347⟩,⟨Z1356,(R (R Z5360 u60 60) u84 84),Z1356,Z1356⟩,⟨(R u99 Z2233 99),Z6384,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3044,(R Z7574 u24 24),Z3044,Z3044⟩⟩,⟨⟨Z550,(R Z4865 u60 60),Z550,Z550⟩,⟨(R u93 Z1498 93),(R Z5551 u103 103),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2493 49),Z6676,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3337⟩,⟨⟨Z957,(R (R Z5108 u14 14) u78 78),Z957,Z957⟩,⟨Z1756,(R (R Z5765 u60 60) u103 103),Z1756,Z1756⟩,⟨(R (R Z2654 u56 56) u60 60),Z7040,(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3727,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1005,(R (R (R Z5130 u14 14) u78 78) u103 103),Z1005,Z1005⟩,⟨(R u44 Z1832 44),(R Z5821 u103 103),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2752,Z7096,Z2752,Z2752⟩⟩,⟨⟨(R u76 Z176 76),(R (R Z4122 u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1229,(R Z5232 u60 60),Z1229,Z1229⟩,⟨Z2048,Z6138,Z2048,Z2048⟩,⟨Z2952,(R Z7337 u24 24),Z2952,Z2952⟩⟩,⟨⟨Z389,(R (R Z4766 u14 14) u78 78),Z389,Z389⟩,⟨Z1401,(R (R Z5392 u84 84) u103 103),Z1401,Z1401⟩,⟨(R u109 Z2318 109),(R Z6454 u24 24),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z7637 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5061 u14 14) u78 78),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),Z5624,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2523 49),Z6801,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1101,(R (R Z5148 u14 14) u78 78),Z1101,Z1101⟩,⟨Z1871,Z5862,Z1871,Z1871⟩,⟨Z2778,Z7149,Z2778,Z2778⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4153 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u93 Z1292 93),(R (R Z5289 u60 60) u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),Z6214,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2989,Z7496,Z2989,Z2989⟩⟩,⟨⟨Z459,(R Z4794 u84 84),Z459,Z459⟩,⟨(R u76 Z1442 76),Z5433,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2337 45),Z6504,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3233 u64 64),Z7691,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5671,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u113 Z2555 113),Z6857,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3830,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1140,(R (R (R Z5166 u14 14) u78 78) u103 103),Z1140,Z1140⟩,⟨Z1951,(R Z5984 u24 24),Z1951,Z1951⟩,⟨Z2831,Z7217,Z2831,Z2831⟩⟩,⟨⟨Z302,(R (R Z4186 u14 14) u78 78),Z302,Z302⟩,⟨Z1342,(R (R Z5332 u84 84) u103 103),Z1342,Z1342⟩,⟨(R Z2183 u108 108),Z6350,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3028,Z7540,Z3028,Z3028⟩⟩,⟨⟨Z531,Z4836,Z531,Z531⟩,⟨(R u93 Z1486 93),Z5527,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),Z6608,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u128 (R u120 Z3305 120) 128),Z7846,(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩,⟨⟨Z926,(R (R Z5095 u14 14) u78 78),Z926,Z926⟩,⟨Z1733,(R (R Z5729 u60 60) u103 103),Z1733,Z1733⟩,⟨(R u113 Z2612 113),Z6953,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3877,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1175,(R (R Z5186 u14 14) u78 78),Z1175,Z1175⟩,⟨Z1976,Z6052,Z1976,Z1976⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7266,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R Z351 u103 103),(R Z4459 u60 60),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1360,(R Z5366 u84 84),Z1360,Z1360⟩,⟨(R u44 Z2247 44),(R Z6402 u24 24),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3049,Z7582,Z3049,Z3049⟩⟩,⟨⟨Z557,Z4874,Z557,Z557⟩,⟨(R u29 Z1502 29),(R Z5565 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2497 49),Z6684,(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3352⟩,⟨⟨Z962,(R (R Z5113 u14 14) u78 78),Z962,Z962⟩,⟨(R Z1761 u97 97),Z5773,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u120 Z2666 120),Z7054,(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R (R (R Z5135 u14 14) u60 60) u78 78),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u44 Z1836 44),(R Z5830 u103 103),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2757 u56 56),Z7103,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4130 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u120 Z1237 120),Z5257,(R u120 Z1237 120),(R u120 Z1237 120)⟩,⟨Z2067,Z6154,Z2067,Z2067⟩,⟨(R Z2970 u60 60),(R Z7341 u24 24),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 Z393 80),Z4773,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨Z1407,(R (R Z5400 u60 60) u84 84),Z1407,Z1407⟩,⟨(R u109 Z2322 109),(R Z6470 u24 24),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3176,(R Z7644 u24 24),Z3176,Z3176⟩⟩,⟨⟨Z742,(R (R (R Z5065 u14 14) u78 78) u103 103),Z742,Z742⟩,⟨(R u29 Z1568 29),(R Z5635 u60 60),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2527 49),Z6812,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3428⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3794,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1118 u24 24),(R (R Z5152 u14 14) u78 78),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u109 Z1917 109),Z5922,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2787,Z7178,Z2787,Z2787⟩⟩,⟨⟨Z283,(R (R (R Z4159 u14 14) u78 78) u103 103),Z283,Z283⟩,⟨Z1309,Z5302,Z1309,Z1309⟩,⟨(R u44 Z2139 44),Z6244,(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z2993,(R Z7504 u24 24),Z2993,Z2993⟩⟩,⟨⟨(R Z483 u12 12),(R Z4810 u60 60),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u76 Z1451 76),Z5449,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2361 109),Z6516,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3263,Z7706,Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5082 u14 14) u78 78) u84 84),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5691,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨Z2574,Z6876,Z2574,Z2574⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3848,Z88,Z88⟩,⟨Z1145,(R (R (R Z5171 u14 14) u78 78) u103 103),Z1145,Z1145⟩,⟨Z1961,Z5992,Z1961,Z1961⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z7227 u24 24),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z315,(R Z4262 u84 84),Z315,Z315⟩,⟨Z1347,(R Z5339 u84 84),Z1347,Z1347⟩,⟨Z2187,Z6358,Z2187,Z2187⟩,⟨Z3033,Z7544,Z3033,Z3033⟩⟩,⟨⟨(R u76 Z541 76),(R Z4846 u60 60),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u93 Z1490 93),Z5535,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2424 109),Z6620,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3317⟩,⟨⟨(R Z931 u84 84),(R (R Z5100 u14 14) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1737,Z5745,Z1737,Z1737⟩,⟨(R u113 Z2616 113),(R Z6974 u24 24),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),Z3881,(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨Z1181,(R Z5194 u84 84),Z1181,Z1181⟩,⟨(R Z1999 u35 35),Z6064,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u120 Z2889 120),Z7280,(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z357,(R (R Z4753 u14 14) u78 78),Z357,Z357⟩,⟨Z1376,(R Z5373 u84 84),Z1376,Z1376⟩,⟨(R (R u44 (R Z2265 u12 12) 44) u60 60),Z6412,(R (R u44 (R Z2265 u12 12) 44) u60 60),(R (R u44 (R Z2265 u12 12) 44) u60 60)⟩,⟨Z3082,Z7592,Z3082,Z3082⟩⟩,⟨⟨(R u76 Z594 76),(R Z4881 u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u29 Z1509 29),Z5580,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2505 49),(R Z6719 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3380⟩,⟨⟨(R Z984 u84 84),(R (R Z5117 u14 14) u78 78),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u99 Z1800 99),(R Z5791 u103 103),(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨Z2681,Z7058,Z2681,Z2681⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1070 93),(R (R Z5139 u14 14) u78 78),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u99 Z1847 99),Z5841,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨Z2769,(R Z7110 u24 24),Z2769,Z2769⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4139 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1248 u84 84),(R Z5265 u60 60),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u120 Z2073 120),(R Z6186 u24 24),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2979,Z7358,Z2979,Z2979⟩⟩,⟨⟨Z398,Z4782,Z398,Z398⟩,⟨Z1411,(R (R Z5409 u60 60) u84 84),Z1411,Z1411⟩,⟨(R u109 Z2326 109),(R Z6478 u24 24),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3183,(R Z7661 u24 24),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z755 80),(R (R (R Z5070 u14 14) u60 60) u78 78),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1590 93),Z5646,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2531 49),(R Z6819 u24 24),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3800,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1127,(R (R (R Z5157 u14 14) u78 78) u103 103),Z1127,Z1127⟩,⟨Z1931,Z5960,Z1931,Z1931⟩,⟨(R Z2810 u56 56),(R Z7203 u24 24),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z292,(R (R Z4166 u14 14) u78 78),Z292,Z292⟩,⟨Z1323,(R Z5311 u60 60),Z1323,Z1323⟩,⟨(R u44 Z2152 44),Z6256,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2997,Z7512,Z2997,Z2997⟩⟩,⟨⟨Z495,(R Z4818 u103 103),Z495,Z495⟩,⟨(R u29 Z1470 29),Z5476,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2384 45),Z6540,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨(R u128 (R u120 Z3295 120) 128),Z7742,(R u128 (R u120 Z3295 120) 128),(R u128 (R u120 Z3295 120) 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z5087 u14 14) u78 78) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u128 Z1650 128),Z5708,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u49 Z2579 49),(R Z6905 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3530⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3857,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1160,(R (R Z5176 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1967,Z6008,Z1967,Z1967⟩,⟨(R u128 (R u120 Z2875 120) 128),Z7240,(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩,⟨⟨Z329,(R (R Z4302 u60 60) u84 84),Z329,Z329⟩,⟨Z1352,(R Z5347 u84 84),Z1352,Z1352⟩,⟨(R u44 Z2199 44),Z6372,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3038,(R Z7567 u24 24),Z3038,Z3038⟩⟩,⟨⟨(R u76 Z545 76),(R Z4856 u60 60),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1494 93),Z5542,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6660,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,Z3323⟩,⟨⟨Z936,(R (R Z5104 u14 14) u78 78),Z936,Z936⟩,⟨Z1752,Z5754,Z1752,Z1752⟩,⟨(R (R Z2650 u56 56) u60 60),Z6987,(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3613⟩⟩,⟨⟨⟨Z160,Z3885,Z160,Z160⟩,⟨Z1190,(R Z5203 u84 84),Z1190,Z1190⟩,⟨Z2030,Z6084,Z2030,Z2030⟩,⟨(R u113 Z2921 113),Z7310,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4757 u14 14) u78 78),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1382,(R (R Z5379 u60 60) u84 84),Z1382,Z1382⟩,⟨(R u45 Z2299 45),Z6428,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3091 128),Z7607,(R u128 Z3091 128),(R u128 Z3091 128)⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4888,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1533 93),Z5603,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2510 113),(R Z6736 u24 24),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3390⟩,⟨⟨Z991,(R (R Z5121 u14 14) u78 78),Z991,Z991⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z5800,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,⟨(R u113 Z2713 113),Z7065,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3710,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z999,(R (R Z5127 u14 14) u78 78),Z999,Z999⟩,⟨(R u44 Z1829 44),(R Z5815 u60 60),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2734,Z7087,Z2734,Z2734⟩⟩,⟨⟨(R Z166 u12 12),Z3998,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1198,Z5220,Z1198,Z1198⟩,⟨Z2039,(R Z6122 u24 24),Z2039,Z2039⟩,⟨(R u113 Z2939 113),(R Z7332 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z385,(R (R Z4762 u14 14) u78 78),Z385,Z385⟩,⟨Z1394,(R Z5385 u84 84),Z1394,Z1394⟩,⟨(R u109 Z2315 109),Z6444,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7625,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z618,(R (R Z5058 u14 14) u78 78),Z618,Z618⟩,⟨(R u29 Z1555 29),(R Z5614 u60 60),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2519 113),Z6795,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3412⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3764,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R u93 Z1088 93),(R (R (R Z5145 u14 14) u60 60) u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1857,Z5856,Z1857,Z1857⟩,⟨(R u120 Z2775 120),Z7131,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z247,(R (R Z4149 u14 14) u78 78),Z247,Z247⟩,⟨(R u93 Z1281 93),Z5283,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),Z6204,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2986,Z7491,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z446 65),(R Z4790 u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1418,(R Z5417 u84 84),Z1418,Z1418⟩,⟨(R u45 Z2332 45),(R Z6488 u24 24),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3228,(R Z7682 u24 24),Z3228,Z3228⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R (R Z5075 u14 14) u78 78) u84 84),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u93 Z1595 93),Z5658,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2552 113),Z6834,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3820,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1137,(R (R Z5163 u14 14) u78 78),Z1137,Z1137⟩,⟨Z1943,Z5978,Z1943,Z1943⟩,⟨(R u120 Z2820 120),Z7210,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R Z298 u78 78),(R (R (R Z4179 u14 14) u60 60) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1335,(R Z5327 u84 84),Z1335,Z1335⟩,⟨Z2179,Z6280,Z2179,Z2179⟩,⟨Z3018,Z7523,Z3018,Z3018⟩⟩,⟨⟨(R Z510 u78 78),Z4827,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u29 Z1483 29),Z5508,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2395 45),Z6556,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u128 Z3302 128),Z7810,(R u128 Z3302 128),(R u128 Z3302 128)⟩⟩,⟨⟨Z906,(R (R Z5092 u14 14) u78 78),Z906,Z906⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5718,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2603 113),Z6948,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3874,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1170 u24 24),(R (R Z5182 u14 14) u78 78),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1973,Z6024,Z1973,Z1973⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7251,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R Z348 u103 103),Z4401,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1357,(R Z5362 u84 84),Z1357,Z1357⟩,⟨(R u99 Z2235 99),Z6388,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3045,(R Z7576 u24 24),Z3045,Z3045⟩⟩,⟨⟨Z551,Z4866,Z551,Z551⟩,⟨(R u93 Z1499 93),Z5554,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2494 49),Z6678,(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3339⟩,⟨⟨Z958,(R (R Z5109 u14 14) u78 78),Z958,Z958⟩,⟨Z1758,(R Z5766 u103 103),Z1758,Z1758⟩,⟨(R u120 Z2659 120),Z7042,(R u120 Z2659 120),(R u120 Z2659 120)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3729,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1009,(R (R Z5131 u14 14) u78 78),Z1009,Z1009⟩,⟨(R u44 Z1833 44),(R (R Z5825 u60 60) u103 103),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2754,Z7097,Z2754,Z2754⟩⟩,⟨⟨Z180,(R (R Z4123 u14 14) u78 78),Z180,Z180⟩,⟨Z1230,Z5234,Z1230,Z1230⟩,⟨(R Z2053 u56 56),Z6148,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2953,(R Z7338 u24 24),Z2953,Z2953⟩⟩,⟨⟨(R u80 Z390 80),(R (R Z4767 u14 14) u78 78),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1402,(R (R (R Z5394 u60 60) u84 84) u103 103),Z1402,Z1402⟩,⟨(R u109 Z2319 109),(R Z6456 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z7638 u24 24),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5062 u14 14) u78 78),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R Z5627 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2524 49),Z6803,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3422⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3773,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1114,(R (R (R Z5149 u14 14) u78 78) u103 103),Z1114,Z1114⟩,⟨(R u45 Z1873 45),(R Z5866 u60 60),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2779,Z7160,Z2779,Z2779⟩⟩,⟨⟨Z270,(R (R Z4155 u14 14) u78 78),Z270,Z270⟩,⟨(R u93 Z1293 93),(R Z5291 u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2133 u97 97),Z6216,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2990,Z7498,Z2990,Z2990⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (R Z4796 u60 60) u84 84),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1443,Z5436,Z1443,Z1443⟩,⟨(R u109 Z2356 109),Z6510,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3234 u64 64),Z7692,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R (R Z1628 u24 24) u64 64),Z5675,(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2556 113),Z6859,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3843,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1142,(R (R (R Z5167 u14 14) u78 78) u103 103),Z1142,Z1142⟩,⟨Z1956,Z5986,Z1956,Z1956⟩,⟨(R Z2839 u103 103),Z7219,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z308,(R (R Z4187 u14 14) u78 78),Z308,Z308⟩,⟨Z1343,(R Z5333 u84 84),Z1343,Z1343⟩,⟨(R Z2184 u108 108),Z6352,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3029,Z7541,Z3029,Z3029⟩⟩,⟨⟨(R Z534 u12 12),Z4837,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1487 93),(R Z5529 u60 60),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),Z6610,(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u128 (R u120 Z3307 120) 128)⟩,⟨⟨Z927,(R (R Z5096 u14 14) u78 78),Z927,Z927⟩,⟨Z1734,(R Z5731 u103 103),Z1734,Z1734⟩,⟨(R u113 (R u99 Z2613 99) 113),Z6961,(R u113 (R u99 Z2613 99) 113),(R u113 (R u99 Z2613 99) 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),Z3878,(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1177,(R (R (R Z5190 u14 14) u60 60) u78 78),Z1177,Z1177⟩,⟨Z1981,(R Z6054 u24 24),Z1981,Z1981⟩,⟨(R u128 (R u120 Z2884 120) 128),Z7267,(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩,⟨⟨(R Z352 u103 103),Z4462,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1368,(R Z5367 u84 84),Z1368,Z1368⟩,⟨(R u44 Z2253 44),(R Z6404 u24 24),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3051,Z7583,Z3051,Z3051⟩⟩,⟨⟨Z564,Z4875,Z564,Z564⟩,⟨(R u29 Z1504 29),(R Z5569 u60 60),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2498 49),Z6692,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3357⟩,⟨⟨Z979,(R (R Z5114 u14 14) u78 78),Z979,Z979⟩,⟨(R Z1762 u97 97),Z5777,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨Z2668,Z7055,Z2668,Z2668⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1050 29),(R (R Z5136 u14 14) u78 78),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1837,(R Z5831 u103 103),Z1837,Z1837⟩,⟨(R u120 Z2763 120),Z7105,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4134 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1241,(R Z5260 u103 103),Z1241,Z1241⟩,⟨(R u120 Z2068 120),Z6178,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2975,Z7343,Z2975,Z2975⟩⟩,⟨⟨(R u80 Z394 80),(R Z4776 u103 103),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1408,(R Z5401 u84 84),Z1408,Z1408⟩,⟨(R u109 Z2323 109),(R Z6472 u24 24),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3180 u64 64),(R Z7646 u24 24),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z5066 u14 14) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1569 29),Z5637,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2528 49),Z6813,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3430⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3795,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1119 u24 24),(R (R (R Z5154 u14 14) u60 60) u78 78),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R (R Z1920 u97 97) u103 103),Z5935,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,⟨Z2802,Z7180,Z2802,Z2802⟩⟩,⟨⟨Z285,(R (R Z4162 u14 14) u78 78),Z285,Z285⟩,⟨Z1316,Z5305,Z1316,Z1316⟩,⟨(R u44 Z2149 44),(R Z6246 u24 24),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z2994,(R Z7506 u24 24),Z2994,Z2994⟩⟩,⟨⟨(R (R Z485 u12 12) u14 14),Z4811,(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u76 Z1455 76),(R Z5451 u60 60),(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2363 109),Z6520,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3291 128),Z7707,(R u128 Z3291 128),(R u128 Z3291 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5083 u14 14) u78 78) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5700,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨Z2575,(R Z6889 u24 24),Z2575,Z2575⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3850,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1146,(R (R Z5172 u14 14) u78 78),Z1146,Z1146⟩,⟨Z1962,Z5998,Z1962,Z1962⟩,⟨(R u120 Z2872 120),(R Z7228 u24 24),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z320,(R Z4266 u84 84),Z320,Z320⟩,⟨Z1348,(R Z5340 u84 84),Z1348,Z1348⟩,⟨(R Z2188 u108 108),Z6360,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3034,Z7552,Z3034,Z3034⟩⟩,⟨⟨(R u76 Z542 76),Z4850,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u93 Z1491 93),Z5537,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2435,Z6624,Z2435,Z2435⟩,Z3318⟩,⟨⟨(R Z932 u84 84),(R (R Z5101 u14 14) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1749,Z5746,Z1749,Z1749⟩,⟨(R u113 (R u99 Z2617 99) 113),(R Z6979 u24 24),(R u113 (R u99 Z2617 99) 113),(R u113 (R u99 Z2617 99) 113)⟩,Z3589⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨Z1182,(R Z5197 u84 84),Z1182,Z1182⟩,⟨Z2001,Z6072,Z2001,Z2001⟩,⟨Z2893,Z7284,Z2893,Z2893⟩⟩,⟨⟨Z360,(R (R Z4754 u14 14) u78 78),Z360,Z360⟩,⟨Z1378,(R (R Z5374 u84 84) u103 103),Z1378,Z1378⟩,⟨(R (R u44 (R Z2266 u12 12) 44) u60 60),Z6418,(R (R u44 (R Z2266 u12 12) 44) u60 60),(R (R u44 (R Z2266 u12 12) 44) u60 60)⟩,⟨(R u128 Z3083 128),Z7593,(R u128 Z3083 128),(R u128 Z3083 128)⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4882 u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1527 93),(R Z5585 u60 60),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),Z6720,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3382⟩,⟨⟨(R Z985 u84 84),(R (R Z5118 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u99 Z1801 99),(R (R Z5793 u60 60) u103 103),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨(R u49 Z2682 49),Z7060,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R (R (R Z5140 u14 14) u78 78) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u99 Z1848 99),(R Z5844 u60 60),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2770,Z7118,Z2770,Z2770⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4142 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1254,Z5267,Z1254,Z1254⟩,⟨(R u120 Z2075 120),(R Z6188 u24 24),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z2982,Z7383,Z2982,Z2982⟩⟩,⟨⟨(R u80 Z399 80),Z4783,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1412,(R Z5410 u84 84),Z1412,Z1412⟩,⟨(R u109 Z2328 109),(R Z6480 u24 24),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 Z3195 128),(R Z7662 u24 24),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u80 Z757 80),(R (R Z5071 u14 14) u78 78),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1591 93),(R Z5650 u60 60),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2532 49),(R Z6821 u24 24),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3811,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,(R (R Z5158 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1936,Z5964,Z1936,Z1936⟩,⟨(R Z2811 u56 56),Z7204,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z294 u78 78),(R (R Z4167 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1327,(R Z5314 u84 84),Z1327,Z1327⟩,⟨Z2156,Z6264,Z2156,Z2156⟩,⟨Z2998,Z7514,Z2998,Z2998⟩⟩,⟨⟨(R u76 Z499 76),(R Z4823 u60 60),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1473 29),(R Z5483 u103 103),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),Z6546,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u128 Z3297 128),Z7745,(R u128 Z3297 128),(R u128 Z3297 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5088 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u128 (R u80 Z1651 80) 128),Z5710,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u49 Z2586 49),Z6906,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3531⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3861,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1161,(R (R Z5177 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1968,Z6010,Z1968,Z1968⟩,⟨(R u120 Z2876 120),Z7242,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨Z332,Z4314,Z332,Z332⟩,⟨Z1353,(R (R Z5349 u60 60) u84 84),Z1353,Z1353⟩,⟨(R u99 Z2229 99),Z6378,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨Z3041,(R Z7568 u24 24),Z3041,Z3041⟩⟩,⟨⟨(R u76 Z546 76),Z4858,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1495 93),(R Z5543 u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6664,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,Z3326⟩,⟨⟨Z941,(R (R Z5105 u14 14) u78 78),Z941,Z941⟩,⟨Z1753,(R Z5758 u60 60),Z1753,Z1753⟩,⟨(R Z2651 u56 56),Z7010,(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3614⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3886,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1193,(R (R Z5205 u60 60) u84 84),Z1193,Z1193⟩,⟨Z2032,Z6092,Z2032,Z2032⟩,⟨(R u113 Z2927 113),Z7312,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4758 u14 14) u78 78),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1383,(R Z5380 u84 84),Z1383,Z1383⟩,⟨(R u45 Z2301 45),Z6430,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3093,Z7608,Z3093,Z3093⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4901 u60 60),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1535 93),(R Z5605 u60 60),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2511 113),Z6737,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3392⟩,⟨⟨Z992,(R (R Z5122 u14 14) u78 78),Z992,Z992⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z5801,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,⟨(R u113 Z2714 113),Z7066,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3725,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1003,(R (R Z5128 u14 14) u78 78),Z1003,Z1003⟩,⟨Z1830,Z5816,Z1830,Z1830⟩,⟨Z2742,Z7089,Z2742,Z2742⟩⟩,⟨⟨(R Z167 u12 12),Z4014,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1199,Z5224,Z1199,Z1199⟩,⟨Z2041,Z6126,Z2041,Z2041⟩,⟨Z2942,(R Z7333 u24 24),Z2942,Z2942⟩⟩,⟨⟨Z386,(R (R Z4763 u14 14) u78 78),Z386,Z386⟩,⟨Z1395,(R (R Z5387 u60 60) u84 84),Z1395,Z1395⟩,⟨(R u109 Z2316 109),(R Z6450 u24 24),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7633 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5059 u14 14) u78 78),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1556 29),Z5616,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z6798,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩,Z3413⟩⟩,⟨⟨⟨Z35,Z3765,Z35,Z35⟩,⟨Z1091,(R (R Z5146 u14 14) u78 78),Z1091,Z1091⟩,⟨Z1860,(R Z5860 u60 60),Z1860,Z1860⟩,⟨(R u120 Z2776 120),Z7133,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z257,(R (R Z4150 u14 14) u78 78),Z257,Z257⟩,⟨(R u93 Z1286 93),(R Z5286 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),Z6210,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2987,Z7493,Z2987,Z2987⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4791 u84 84) u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1424,Z5426,Z1424,Z1424⟩,⟨(R u45 Z2334 45),Z6494,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3229,(R Z7685 u24 24),Z3229,Z3229⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1604,Z5662,Z1604,Z1604⟩,⟨(R u113 Z2553 113),Z6840,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1138,(R (R Z5164 u14 14) u78 78),Z1138,Z1138⟩,⟨Z1946,Z5980,Z1946,Z1946⟩,⟨(R u120 Z2822 120),(R Z7215 u24 24),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4182 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1337,(R Z5329 u84 84),Z1337,Z1337⟩,⟨Z2180,Z6288,Z2180,Z2180⟩,⟨(R Z3021 u60 60),Z7526,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z512,Z4828,Z512,Z512⟩,⟨(R u93 Z1484 93),Z5516,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2396 45),Z6560,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u128 Z3303 128),Z7835,(R u128 Z3303 128),(R u128 Z3303 128)⟩⟩,⟨⟨Z907,(R (R Z5093 u14 14) u78 78),Z907,Z907⟩,⟨Z1712,Z5720,Z1712,Z1712⟩,⟨(R u113 (R u99 Z2604 99) 113),Z6949,(R u113 (R u99 Z2604 99) 113),(R u113 (R u99 Z2604 99) 113)⟩,Z3564⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),Z3875,(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1172 u24 24),(R (R (R Z5184 u14 14) u60 60) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1974,Z6036,Z1974,Z1974⟩,⟨(R u128 (R u120 Z2881 120) 128),Z7252,(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩,⟨⟨(R Z349 u103 103),Z4426,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1358,(R Z5363 u84 84),Z1358,Z1358⟩,⟨(R Z2238 u108 108),Z6392,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3046,Z7578,Z3046,Z3046⟩⟩,⟨⟨Z555,(R Z4868 u103 103),Z555,Z555⟩,⟨Z1500,(R Z5561 u103 103),Z1500,Z1500⟩,⟨(R u49 Z2495 49),Z6680,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3341⟩,⟨⟨Z959,(R (R Z5110 u14 14) u78 78),Z959,Z959⟩,⟨(R Z1759 u97 97),(R Z5767 u103 103),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u120 Z2660 120),Z7048,(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3730,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1011 u24 24),(R (R Z5132 u14 14) u78 78),(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1834,(R Z5826 u103 103),Z1834,Z1834⟩,⟨(R Z2755 u56 56),Z7099,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u76 Z182 76),(R (R (R Z4126 u14 14) u78 78) u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u120 Z1231 120),Z5242,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨(R Z2054 u56 56),Z6150,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z2964,(R Z7339 u24 24),Z2964,Z2964⟩⟩,⟨⟨Z391,(R Z4768 u84 84),Z391,Z391⟩,⟨Z1404,(R (R Z5395 u84 84) u103 103),Z1404,Z1404⟩,⟨(R u109 Z2320 109),(R Z6462 u24 24),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7640 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z724,(R (R Z5063 u14 14) u78 78),Z724,Z724⟩,⟨(R u29 Z1566 29),(R (R Z5629 u60 60) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2525 49),(R Z6806 u24 24),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3424⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3774,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1116 u24 24),(R (R Z5150 u14 14) u78 78),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u109 Z1905 109),Z5868,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2780,Z7165,Z2780,Z2780⟩⟩,⟨⟨Z276,(R (R (R Z4157 u14 14) u78 78) u103 103),Z276,Z276⟩,⟨Z1304,(R Z5295 u60 60),Z1304,Z1304⟩,⟨Z2136,Z6220,Z2136,Z2136⟩,⟨Z2991,(R Z7501 u24 24),Z2991,Z2991⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4798 u84 84),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u76 Z1445 76),Z5438,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2357 109),Z6512,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3235 u64 64),Z7693,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R (R (R Z5080 u14 14) u78 78) u84 84) u103 103),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5684 u60 60) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2557 113),Z6869,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3845,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1143,(R (R (R (R Z5169 u14 14) u60 60) u78 78) u103 103),Z1143,Z1143⟩,⟨Z1957,Z5988,Z1957,Z1957⟩,⟨(R u128 (R u120 Z2868 120) 128),Z7221,(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z309,Z4202,Z309,Z309⟩,⟨Z1344,(R Z5335 u84 84),Z1344,Z1344⟩,⟨(R Z2185 u108 108),(R Z6354 u24 24),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3031,Z7542,Z3031,Z3031⟩⟩,⟨⟨(R Z536 u12 12),Z4839,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 Z1488 93),Z5531,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2420 109),Z6612,(R u109 Z2420 109),(R u109 Z2420 109)⟩,(R u128 (R u120 Z3308 120) 128)⟩,⟨⟨Z929,(R (R Z5097 u14 14) u78 78),Z929,Z929⟩,⟨Z1735,(R Z5735 u60 60),Z1735,Z1735⟩,⟨(R u113 Z2614 113),Z6963,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3879,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1179,(R (R (R Z5191 u14 14) u60 60) u78 78),Z1179,Z1179⟩,⟨Z1987,(R Z6056 u24 24),Z1987,Z1987⟩,⟨(R u120 Z2885 120),Z7269,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z353,(R (R Z4751 u14 14) u78 78),Z353,Z353⟩,⟨Z1369,(R Z5368 u84 84),Z1369,Z1369⟩,⟨(R (R u44 Z2263 44) u60 60),Z6406,(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u128 Z3079 128),Z7589,(R u128 Z3079 128),(R u128 Z3079 128)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4876 u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1505 29),Z5570,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2499 49),Z6696,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3359⟩,⟨⟨Z980,(R (R Z5115 u14 14) u78 78),Z980,Z980⟩,⟨(R Z1763 u97 97),Z5781,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u120 Z2671 120),(R Z7056 u24 24),(R u120 Z2671 120),(R u120 Z2671 120)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3739,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1051 29),(R (R Z5137 u14 14) u78 78),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u44 Z1838 44),(R (R Z5835 u60 60) u103 103),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2764 120),(R Z7107 u24 24),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4135 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u120 Z1243 120),Z5262,(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨(R u120 Z2070 120),Z6180,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2976,Z7356,Z2976,Z2976⟩⟩,⟨⟨(R u80 Z396 80),Z4777,(R u80 Z396 80),(R u80 Z396 80)⟩,⟨Z1409,(R Z5402 u84 84),Z1409,Z1409⟩,⟨(R u109 Z2324 109),(R Z6474 u24 24),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3181 u64 64),(R Z7648 u24 24),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z5067 u14 14) u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1580 93),(R Z5644 u60 60),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2529 49),Z6815,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3797,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1121 u24 24),(R (R Z5155 u14 14) u78 78),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1924,Z5938,Z1924,Z1924⟩,⟨Z2807,Z7182,Z2807,Z2807⟩⟩,⟨⟨Z286,(R (R Z4163 u14 14) u78 78),Z286,Z286⟩,⟨Z1321,Z5306,Z1321,Z1321⟩,⟨(R u44 Z2150 44),(R Z6248 u24 24),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨Z2995,(R Z7507 u24 24),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z488 76),Z4814,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R Z1461 u84 84),Z5459,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R Z2381 u78 78),Z6524,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z7718,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R (R Z5085 u14 14) u60 60) u78 78) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u128 (R u80 Z1642 80) 128),Z5701,(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2576 49),Z6890,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3854,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1147,(R (R Z5173 u14 14) u78 78),Z1147,Z1147⟩,⟨Z1963,Z6000,Z1963,Z1963⟩,⟨(R u120 Z2873 120),(R Z7235 u24 24),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨Z321,(R Z4270 u84 84),Z321,Z321⟩,⟨Z1350,(R Z5342 u84 84),Z1350,Z1350⟩,⟨Z2189,Z6362,Z2189,Z2189⟩,⟨Z3035,Z7554,Z3035,Z3035⟩⟩,⟨⟨(R u76 Z543 76),(R Z4851 u103 103),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u93 Z1492 93),(R Z5539 u60 60),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6654,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3319⟩,⟨⟨(R Z933 u84 84),(R (R Z5102 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1750,(R Z5750 u60 60),Z1750,Z1750⟩,⟨Z2628,Z6982,Z2628,Z2628⟩,Z3591⟩⟩,⟨⟨⟨Z147,Z3883,Z147,Z147⟩,⟨Z1184,(R Z5198 u84 84),Z1184,Z1184⟩,⟨(R Z2002 u35 35),Z6080,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u49 Z2895 49),Z7285,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z366,(R (R Z4755 u14 14) u78 78),Z366,Z366⟩,⟨Z1380,(R Z5376 u84 84),Z1380,Z1380⟩,⟨(R (R u44 (R Z2267 u12 12) 44) u60 60),Z6420,(R (R u44 (R Z2267 u12 12) 44) u60 60),(R (R u44 (R Z2267 u12 12) 44) u60 60)⟩,⟨(R u128 Z3085 128),Z7594,(R u128 Z3085 128),(R u128 Z3085 128)⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4886 u60 60),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1528 93),Z5592,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),Z6734,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3384⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5119 u14 14) u78 78) u103 103),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u99 Z1811 99),(R Z5795 u103 103),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u49 Z2694 49),Z7062,(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3761,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),(R (R Z5141 u14 14) u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u99 Z1850 99),(R Z5851 u60 60),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u120 Z2772 120),Z7120,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4143 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1255 29),Z5272,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2078 u103 103),Z6190,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2983,Z7390,Z2983,Z2983⟩⟩,⟨⟨Z402,(R Z4785 u84 84),Z402,Z402⟩,⟨Z1413,(R Z5411 u84 84),Z1413,Z1413⟩,⟨Z2329,(R Z6482 u24 24),Z2329,Z2329⟩,⟨(R u128 Z3197 128),(R Z7675 u24 24),(R u128 Z3197 128),(R u128 Z3197 128)⟩⟩,⟨⟨(R u80 Z758 80),(R (R Z5072 u14 14) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1592 93),Z5652,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2549 113),(R Z6823 u24 24),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3813,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1132,(R (R Z5159 u14 14) u78 78),Z1132,Z1132⟩,⟨Z1937,Z5968,Z1937,Z1937⟩,⟨(R Z2812 u56 56),Z7205,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4170 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1328,(R Z5320 u84 84),Z1328,Z1328⟩,⟨Z2161,Z6272,Z2161,Z2161⟩,⟨Z2999,Z7516,Z2999,Z2999⟩⟩,⟨⟨(R u76 Z500 76),Z4824,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1474 29),Z5501,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2386 45),Z6548,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u128 (R u120 Z3298 120) 128),Z7760,(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5089 u14 14) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u128 (R u80 Z1652 80) 128),Z5712,(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u49 Z2588 49),Z6912,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3866,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1165,(R (R Z5178 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1969,Z6012,Z1969,Z1969⟩,⟨(R u128 (R u120 Z2877 120) 128),Z7243,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z340,Z4318,Z340,Z340⟩,⟨Z1354,(R Z5353 u84 84),Z1354,Z1354⟩,⟨(R u99 Z2230 99),Z6380,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3042,(R Z7570 u24 24),Z3042,Z3042⟩⟩,⟨⟨(R u76 Z547 76),(R Z4860 u103 103),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1496 93),Z5546,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2490 49),Z6668,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3328⟩,⟨⟨Z943,(R (R Z5106 u14 14) u78 78),Z943,Z943⟩,⟨Z1754,Z5759,Z1754,Z1754⟩,⟨(R Z2652 u60 60),Z7029,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3615⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z3978 u14 14) u78 78),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1195,(R Z5207 u84 84),Z1195,Z1195⟩,⟨Z2034,Z6096,Z2034,Z2034⟩,⟨(R u113 Z2928 113),(R Z7320 u24 24),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z380,(R (R Z4759 u14 14) u78 78),Z380,Z380⟩,⟨Z1388,(R Z5381 u84 84),Z1388,Z1388⟩,⟨(R u45 Z2312 45),Z6432,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3096 128),Z7609,(R u128 Z3096 128),(R u128 Z3096 128)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4902 u60 60),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R Z1552 u78 78),Z5606,(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3395⟩,⟨⟨Z993,(R (R (R Z5124 u14 14) u60 60) u78 78),Z993,Z993⟩,⟨(R u99 (R Z1815 u97 97) 99),Z5802,(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨(R u113 Z2719 113),Z7082,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3726,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1004,(R (R Z5129 u14 14) u78 78),Z1004,Z1004⟩,⟨Z1831,(R (R Z5820 u60 60) u103 103),Z1831,Z1831⟩,⟨Z2743,(R Z7095 u24 24),Z2743,Z2743⟩⟩,⟨⟨(R u76 Z172 76),Z4015,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1200,Z5230,Z1200,Z1200⟩,⟨Z2045,Z6132,Z2045,Z2045⟩,⟨Z2946,(R Z7335 u24 24),Z2946,Z2946⟩⟩,⟨⟨(R u80 Z387 80),(R (R (R Z4765 u14 14) u60 60) u78 78),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨Z1396,(R (R Z5390 u84 84) u103 103),Z1396,Z1396⟩,⟨(R u109 Z2317 109),(R Z6452 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z7635 u24 24),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5060 u14 14) u78 78),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1557 29),Z5620,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2522,Z6800,Z2522,Z2522⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,(R (R Z5147 u14 14) u78 78),Z1095,Z1095⟩,⟨(R Z1870 u108 108),(R Z5861 u60 60),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2777,Z7134,Z2777,Z2777⟩⟩,⟨⟨Z263,(R (R Z4151 u14 14) u78 78),Z263,Z263⟩,⟨(R u93 Z1287 93),(R Z5287 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),Z6212,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2988,Z7495,Z2988,Z2988⟩⟩,⟨⟨Z455,(R Z4792 u84 84),Z455,Z455⟩,⟨(R (R Z1437 u12 12) u60 60),Z5432,(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2335 45),Z6496,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3232 u64 64),Z7689,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R (R Z5077 u14 14) u78 78) u84 84),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1606,Z5667,Z1606,Z1606⟩,⟨(R u113 Z2554 113),Z6842,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3825,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1139,(R (R (R Z5165 u14 14) u78 78) u103 103),Z1139,Z1139⟩,⟨Z1948,(R Z5982 u24 24),Z1948,Z1948⟩,⟨Z2828,Z7216,Z2828,Z2828⟩⟩,⟨⟨Z300,(R (R Z4183 u14 14) u78 78),Z300,Z300⟩,⟨Z1341,(R Z5330 u84 84),Z1341,Z1341⟩,⟨Z2182,Z6349,Z2182,Z2182⟩,⟨(R Z3023 u60 60),Z7527,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z524,(R Z4835 u60 60),Z524,Z524⟩,⟨(R u93 Z1485 93),Z5521,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2397 45),Z6606,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R u128 (R u120 Z3304 120) 128),Z7844,(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩,⟨⟨Z908,(R (R (R Z5094 u14 14) u78 78) u103 103),Z908,Z908⟩,⟨Z1723,(R Z5727 u103 103),Z1723,Z1723⟩,⟨(R u113 Z2605 113),Z6951,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3876,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1173 u24 24),(R (R Z5185 u14 14) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1975,Z6046,Z1975,Z1975⟩,⟨(R u120 Z2882 120),Z7253,(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R Z350 u103 103),(R Z4438 u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1359,(R (R Z5365 u84 84) u103 103),Z1359,Z1359⟩,⟨(R u44 Z2243 44),Z6396,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3047,Z7580,Z3047,Z3047⟩⟩,⟨⟨Z556,(R Z4873 u60 60),Z556,Z556⟩,⟨(R u29 Z1501 29),(R (R Z5563 u60 60) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2496 49),Z6682,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3351⟩,⟨⟨Z960,(R (R (R Z5112 u14 14) u60 60) u78 78),Z960,Z960⟩,⟨(R Z1760 u97 97),Z5772,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u120 Z2665 120),Z7050,(R u120 Z2665 120),(R u120 Z2665 120)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3732,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1042,(R (R Z5133 u14 14) u78 78),Z1042,Z1042⟩,⟨(R u44 Z1835 44),(R Z5827 u103 103),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2756 u56 56),Z7101,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u76 Z185 76),(R (R (R Z4127 u14 14) u78 78) u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u120 Z1236 120),(R Z5244 u60 60),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨(R Z2056 u56 56),Z6152,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2965,(R Z7340 u24 24),Z2965,Z2965⟩⟩,⟨⟨Z392,Z4771,Z392,Z392⟩,⟨Z1406,(R (R Z5396 u84 84) u103 103),Z1406,Z1406⟩,⟨(R u109 Z2321 109),(R Z6464 u24 24),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3158,(R Z7641 u24 24),Z3158,Z3158⟩⟩,⟨⟨Z741,(R (R Z5064 u14 14) u78 78),Z741,Z741⟩,⟨(R u29 Z1567 29),(R Z5630 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2526 49),Z6807,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3427⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3793,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1117 u24 24),(R (R Z5151 u14 14) u78 78),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1906 109),Z5874,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2785,(R Z7176 u24 24),Z2785,Z2785⟩⟩,⟨⟨Z277,(R (R (R Z4158 u14 14) u78 78) u103 103),Z277,Z277⟩,⟨Z1307,Z5301,Z1307,Z1307⟩,⟨(R u44 Z2138 44),Z6224,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2992,(R Z7502 u24 24),Z2992,Z2992⟩⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R Z4805 u103 103),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u76 Z1449 76),Z5441,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2360 109),Z6514,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u128 Z3242 128),Z7695,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),(R Z5690 u60 60),(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2558 113),Z6871,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3505⟩⟩,⟨⟨⟨Z87,Z3847,Z87,Z87⟩,⟨Z1144,(R (R (R Z5170 u14 14) u78 78) u103 103),Z1144,Z1144⟩,⟨Z1960,Z5990,Z1960,Z1960⟩,⟨(R u120 Z2869 120),Z7222,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z310,(R Z4254 u84 84),Z310,Z310⟩,⟨Z1346,(R Z5338 u84 84),Z1346,Z1346⟩,⟨(R Z2186 u108 108),(R Z6356 u24 24),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3032,Z7543,Z3032,Z3032⟩⟩,⟨⟨(R u76 Z539 76),Z4842,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u93 Z1489 93),(R Z5534 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2421 109),Z6616,(R u109 Z2421 109),(R u109 Z2421 109)⟩,(R u128 Z3313 128)⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5099 u14 14) u60 60) u78 78),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1736,(R Z5744 u60 60),Z1736,Z1736⟩,⟨(R u113 (R u99 Z2615 99) 113),(R Z6971 u24 24),(R u113 (R u99 Z2615 99) 113),(R u113 (R u99 Z2615 99) 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z3880,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨Z1180,(R (R Z5192 u14 14) u78 78),Z1180,Z1180⟩,⟨(R Z1998 u35 35),Z6060,(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨(R u128 (R u120 Z2886 120) 128),Z7278,(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩,⟨⟨Z354,(R (R (R Z4752 u14 14) u78 78) u84 84),Z354,Z354⟩,⟨Z1370,(R Z5372 u84 84),Z1370,Z1370⟩,⟨(R u44 (R Z2264 u12 12) 44),Z6408,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨Z3080,Z7591,Z3080,Z3080⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z4880 u60 60) u103 103),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u29 Z1507 29),Z5579,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2502 49),Z6717,(R u49 Z2502 49),(R u49 Z2502 49)⟩,Z3373⟩,⟨⟨Z981,(R (R Z5116 u14 14) u78 78),Z981,Z981⟩,⟨(R u99 Z1799 99),(R Z5787 u60 60),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2678 u84 84),Z7057,(R Z2678 u84 84),(R Z2678 u84 84)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3756,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1057 29),(R (R Z5138 u14 14) u78 78),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u99 Z1845 99),(R (R Z5836 u60 60) u103 103),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2768,(R Z7108 u24 24),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4138 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u120 Z1247 120),Z5263,(R u120 Z1247 120),(R u120 Z1247 120)⟩,⟨(R u120 Z2072 120),Z6184,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2978,Z7357,Z2978,Z2978⟩⟩,⟨⟨(R u80 Z397 80),(R Z4781 u60 60),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1410,(R (R Z5405 u60 60) u84 84),Z1410,Z1410⟩,⟨(R u109 Z2325 109),(R Z6476 u24 24),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3182 u64 64),(R Z7649 u24 24),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z5068 u14 14) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1581 93),Z5645,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2530 49),(R Z6818 u24 24),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1122,(R (R Z5156 u14 14) u78 78),Z1122,Z1122⟩,⟨Z1930,Z5956,Z1930,Z1930⟩,⟨(R Z2809 u56 56),Z7183,(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨Z289,(R (R Z4165 u14 14) u78 78),Z289,Z289⟩,⟨Z1322,(R Z5310 u60 60),Z1322,Z1322⟩,⟨(R u44 Z2151 44),Z6250,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2996,(R Z7509 u24 24),Z2996,Z2996⟩⟩,⟨⟨(R u76 Z489 76),Z4815,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u29 Z1468 29),Z5468,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2383 45),Z6528,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u128 Z3294 128),Z7725,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u80 Z1649 80),(R Z5706 u60 60),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u49 Z2577 49),Z6904,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3528⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3855,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,(R (R (R Z5175 u14 14) u60 60) u78 78),Z1148,Z1148⟩,⟨Z1966,Z6006,Z1966,Z1966⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7238,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z323,(R Z4275 u84 84),Z323,Z323⟩,⟨Z1351,(R Z5345 u84 84),Z1351,Z1351⟩,⟨(R u44 Z2192 44),Z6370,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3037,Z7559,Z3037,Z3037⟩⟩,⟨⟨(R u76 Z544 76),Z4852,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u93 Z1493 93),Z5541,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u80 Z2476 80),Z6656,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3320⟩,⟨⟨Z934,(R (R Z5103 u14 14) u78 78),Z934,Z934⟩,⟨Z1751,(R Z5751 u60 60),Z1751,Z1751⟩,⟨(R (R Z2649 u56 56) u60 60),Z6984,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3595⟩⟩,⟨⟨⟨Z148,Z3884,Z148,Z148⟩,⟨Z1186,(R (R Z5200 u84 84) u103 103),Z1186,Z1186⟩,⟨(R Z2003 u35 35),Z6082,(R Z2003 u35 35),(R Z2003 u35 35)⟩,⟨(R u49 Z2908 49),(R Z7308 u24 24),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4756 u14 14) u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1381,(R Z5377 u84 84),Z1381,Z1381⟩,⟨(R (R u44 (R Z2268 u12 12) 44) u60 60),Z6426,(R (R u44 (R Z2268 u12 12) 44) u60 60),(R (R u44 (R Z2268 u12 12) 44) u60 60)⟩,⟨(R u128 Z3089 128),Z7606,(R u128 Z3089 128),(R u128 Z3089 128)⟩⟩,⟨⟨(R u76 Z599 76),Z4887,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u93 Z1531 93),Z5593,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2508 113),Z6735,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3385⟩,⟨⟨Z988,(R (R Z5120 u14 14) u78 78),Z988,Z988⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),(R Z5799 u60 60),(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,⟨(R u113 Z2708 113),Z7064,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1082 93),(R (R Z5142 u14 14) u78 78),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u99 Z1851 99),Z5852,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u120 Z2773 120),Z7122,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4146 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u29 Z1260 29),Z5280,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2084 45),Z6192,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2984,(R Z7489 u24 24),Z2984,Z2984⟩⟩,⟨⟨Z406,(R Z4788 u84 84),Z406,Z406⟩,⟨Z1414,(R (R Z5415 u60 60) u84 84),Z1414,Z1414⟩,⟨(R u45 Z2330 45),(R Z6484 u24 24),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3209,(R Z7679 u24 24),Z3209,Z3209⟩⟩,⟨⟨Z776,(R (R (R Z5073 u14 14) u78 78) u84 84),Z776,Z776⟩,⟨(R u93 Z1593 93),Z5653,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2550 113),Z6831,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3814,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1133,(R (R Z5160 u14 14) u78 78),Z1133,Z1133⟩,⟨Z1940,Z5974,Z1940,Z1940⟩,⟨(R u120 Z2815 120),Z7207,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z296,(R (R Z4171 u14 14) u78 78),Z296,Z296⟩,⟨Z1329,(R Z5322 u84 84),Z1329,Z1329⟩,⟨Z2170,Z6274,Z2170,Z2170⟩,⟨Z3011,Z7517,Z3011,Z3011⟩⟩,⟨⟨(R u76 Z501 76),Z4825,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1475 29),Z5502,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2393 45),Z6550,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u128 (R u120 Z3299 120) 128),Z7761,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩,⟨⟨Z883,(R (R Z5090 u14 14) u78 78),Z883,Z883⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5714 u60 60),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2590 49),Z6913,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3868,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1167,(R (R (R Z5180 u14 14) u60 60) u78 78),Z1167,Z1167⟩,⟨Z1971,Z6016,Z1971,Z1971⟩,⟨(R u120 Z2878 120),Z7244,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z343,Z4334,Z343,Z343⟩,⟨Z1355,(R Z5358 u84 84),Z1355,Z1355⟩,⟨(R u99 Z2232 99),Z6382,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3043,(R Z7572 u24 24),Z3043,Z3043⟩⟩,⟨⟨(R u76 Z548 76),Z4861,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1497 93),Z5549,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2492 49),Z6674,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3335⟩,⟨⟨Z953,(R (R (R Z5107 u14 14) u78 78) u103 103),Z953,Z953⟩,⟨Z1755,(R Z5761 u103 103),Z1755,Z1755⟩,⟨(R (R Z2653 u56 56) u60 60),Z7037,(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3616⟩⟩,⟨⟨⟨Z164,(R (R Z3979 u14 14) u78 78),Z164,Z164⟩,⟨Z1196,Z5213,Z1196,Z1196⟩,⟨Z2035,Z6118,Z2035,Z2035⟩,⟨(R u113 Z2933 113),Z7322,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 Z381 80),(R (R (R Z4760 u14 14) u78 78) u103 103),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1390,(R (R Z5382 u84 84) u103 103),Z1390,Z1390⟩,⟨(R u109 Z2313 109),Z6436,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3102 u108 108),Z7618,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4903,(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨Z1553,Z5610,Z1553,Z1553⟩,⟨(R u113 Z2514 113),Z6793,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3397⟩,⟨⟨Z997,(R (R Z5125 u14 14) u78 78),Z997,Z997⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z5809,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,⟨(R u113 Z2720 113),Z7084,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28256 ok28256)
