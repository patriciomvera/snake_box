import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s24080 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080144436) (lf 57349) (lf 57349)) (node (lf 12282355847) (lf 9371702681051725103134) (lf 12282355847) (lf 12282355847)) (node (lf 127556839325832) (lf 138005084799064) (lf 127556839325832) (lf 127556839325832)) (lf 136905641320629)) (node (node (lf 110510650499205) (lf 117657408552976) (lf 110510650499205) (lf 110510650499205)) (node (lf 4362461229) (lf 918844280381472840) (lf 4362461229) (lf 4362461229)) (node (lf 102762974726248130400632852) (lf 738668408778031118) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 136905775456441)) (node (node (lf 96217938911367) (lf 100066027552796) (lf 96217938911367) (lf 96217938911367)) (node (lf 31339772813353) (lf 1130485979371716622) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990887) (lf 8781695104366632828964) (lf 1990887) (lf 1990887)) (lf 3162383)) (node (node (lf 118208171532435) (lf 136351522422836) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953575599) (lf 101165472186424) (lf 12953575599) (lf 12953575599)) (node (lf 8389501029) (lf 8781713156148537688168) (lf 8389501029) (lf 8389501029)) (lf 3277145))) (node (node (node (lf 873778601320824964) (lf 16912449603) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 57728185999369) (lf 7379517376979811090472) (lf 57728185999369) (lf 57728185999369)) (node (lf 100344827939109294114947140) (lf 1108016360619688046) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 9298276040562678857908)) (node (node (lf 13624270987) (lf 6346436645261274316816) (lf 13624270987) (lf 13624270987)) (node (lf 16308936883) (lf 1130493675550572552) (lf 16308936883) (lf 16308936883)) (node (lf 103367511432038389123694614) (lf 7305649324896429572116) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 14020088513050675347516)) (node (node (lf 5435957261) (lf 109961766567966) (lf 5435957261) (lf 5435957261)) (node (lf 136901614280873) (lf 1130493676355878932) (lf 136901614280873) (lf 136901614280873)) (node (lf 16443580645) (lf 1044936275599753272) (lf 16443580645) (lf 16443580645)) (lf 3473695)) (node (node (lf 1269907) (lf 117660629778496) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 108862053597252) (lf 1630403) (lf 1630403)) (lf 1135037413527748780) (lf 3211625))) (node (node (node (lf 11074117765) (lf 954870334661230632) (lf 11074117765) (lf 11074117765)) (node (lf 11745452171) (lf 9371864816135868874792) (lf 11745452171) (lf 11745452171)) (node (lf 100949364644900102929465414) (lf 1044909887320522760) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 136905775440087)) (node (node (lf 112709673787531) (lf 7084333429808762830864) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573461) (lf 1130534357481406472) (lf 134702322573461) (lf 134702322573461)) (node (lf 778315) (lf 8560181045397803286550) (lf 778315) (lf 778315)) (lf 17114833145)) (node (node (lf 7748434236364146507923) (lf 117659019165736) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466523) (lf 1130504671606538262) (lf 1466523) (lf 1466523)) (node (lf 1908967) (lf 135247849717828) (lf 1908967) (lf 1908967)) (lf 3277113)) (node (node (lf 10671595665) (lf 139651667968076) (lf 10671595665) (lf 10671595665)) (node (lf 127008023060679) (lf 108862053679174) (lf 127008023060679) (lf 127008023060679)) (lf 7449976937) (lf 3449251))) (node (node (node (lf 1237127) (lf 138551552344142) (lf 1237127) (lf 1237127)) (node (lf 130304812884109) (lf 9372080991117006307372) (lf 130304812884109) (lf 130304812884109)) (node (lf 16309199059) (lf 738667310071709708) (lf 16309199059) (lf 16309199059)) (lf 2039929)) (node (node (lf 7527046286980775231620) (lf 9371846788543219826704) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 65425170178103) (lf 891797947766325260) (lf 65425170178103) (lf 65425170178103)) (node (lf 8523604055) (lf 1107975676206022692) (lf 8523604055) (lf 8523604055)) (lf 3293443)) (node (node (lf 954862087519248530) (lf 100067235512366) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953559213) (lf 891802894427799588) (lf 12953559213) (lf 12953559213)) (node (lf 136904835899561) (lf 127550328864848) (lf 136904835899561) (lf 136904835899561)) (lf 3342661)) (node (node (lf 88255274414891845003001860) (lf 7527028272577902870556) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48933166964745) (lf 127553751547984) (lf 48933166964745) (lf 48933166964745)) (lf 16577880243) (lf 3539327)))) (node (node (node (node (lf 155655) (lf 12885450816) (lf 155655) (lf 155655)) (node (lf 126456052383878) (lf 900806792127774750) (lf 126456052383878) (lf 126456052383878)) (node (lf 5302231115) (lf 1071984265065775208) (lf 5302231115) (lf 5302231115)) (lf 136905641205973)) (node (node (lf 900799099506311300) (lf 6198808649475800924176) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 532527) (lf 1135019264605536332) (lf 532527) (lf 532527)) (node (lf 134154714497172) (lf 8560027918612425900046) (lf 134154714497172) (lf 134154714497172)) (lf 16712016057)) (node (node (lf 783713206245908618) (lf 10469621788) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 66524279136297) (lf 85221681168398) (lf 66524279136297) (lf 66524279136297)) (node (lf 1089999768121016514) (lf 891813885987291192) (lf 1089999768121016514) (lf 1089999768121016514)) (lf 3277077)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226783) (lf 101165472284728) (lf 12819226783) (lf 12819226783)) (lf 68726792233005) (lf 3391835))) (node (node (node (lf 2483101701) (lf 878294296783290396) (lf 2483101701) (lf 2483101701)) (node (lf 15637749925) (lf 7379562412976084877352) (lf 15637749925) (lf 15637749925)) (node (lf 13758972044) (lf 8559964864919107715080) (lf 13758972044) (lf 13758972044)) (lf 69827109511223)) (node (node (lf 24740957888523) (lf 7527028265980833103888) (lf 24740957888523) (lf 24740957888523)) (node (lf 1089971177462849682) (lf 137997836648456) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 135254360342726) (lf 1098959680724140052) (lf 135254360342726) (lf 135254360342726)) (lf 16980549869)) (node (node (lf 9731956873) (lf 117658348077086) (lf 9731956873) (lf 9731956873)) (node (lf 1116998273120764072) (lf 891797948303196180) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 16443547813) (lf 8781695115361749106744) (lf 16443547813) (lf 16443547813)) (lf 3195173)) (node (node (lf 10478164998020038606868) (lf 112163608428616) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 55531042086981) (lf 10402594884) (lf 55531042086981) (lf 55531042086981)) (lf 8523735087) (lf 3285391))) (node (node (node (lf 1543577607) (lf 1116987273641484332) (lf 1543577607) (lf 1543577607)) (node (lf 3020251149) (lf 9150548923247225389096) (lf 3020251149) (lf 3020251149)) (node (lf 100949364644900102929432590) (lf 8707754990291166740488) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140204310421687)) (node (node (lf 112709673787525) (lf 7379508356586416799760) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702591025301) (lf 1130538755527983112) (lf 134702591025301) (lf 134702591025301)) (node (lf 2056403) (lf 1044917583902081046) (lf 2056403) (lf 2056403)) (lf 2072825)) (node (node (lf 29139004465157) (lf 95669054717996) (lf 29139004465157) (lf 29139004465157)) (node (lf 9224227824150015983770) (lf 137998776270870) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16577781959) (lf 1108015258624950340) (lf 16577781959) (lf 16577781959)) (lf 3506491)) (node (node (lf 1581215) (lf 16912449614) (lf 1581215) (lf 1581215)) (node (lf 1035937878814244998) (lf 1044943975603830854) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 909417) (lf 3391869))) (node (node (node (lf 22541129293831) (lf 85771570872336) (lf 22541129293831) (lf 22541129293831)) (node (lf 1062952877763674252) (lf 900815588220796974) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 16309182611) (lf 828739301813977100) (lf 16309182611) (lf 16309182611)) (lf 66528440295513)) (node (node (lf 43432789811215) (lf 963849490866487312) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819308727) (lf 1044920335097200652) (lf 12819308727) (lf 12819308727)) (node (lf 8523603999) (lf 8707755005684329529380) (lf 8523603999) (lf 8523603999)) (lf 3449251)) (node (node (lf 1237015) (lf 11677581358) (lf 1237015) (lf 1237015)) (node (lf 12684992669) (lf 90168208523300) (lf 12684992669) (lf 12684992669)) (node (lf 1117020816129425576) (lf 135247849783376) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260743)) (node (node (lf 99517413499013) (lf 6641602571436743295004) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535120437257) (lf 130852286480464) (lf 44535120437257) (lf 44535120437257)) (lf 68727597867123) (lf 878294295977984016)))) (node (node (node (node (lf 1106053) (lf 1597518) (lf 1106053) (lf 1106053)) (node (lf 2751766537) (lf 7527046293573482151976) (lf 2751766537) (lf 2751766537)) (node (lf 15772246155) (lf 1130538761970434152) (lf 15772246155) (lf 15772246155)) (lf 139104664461493)) (node (node (lf 1006739467) (lf 702640711941718032) (lf 1006739467) (lf 1006739467)) (node (lf 368657) (lf 90170356359204) (lf 368657) (lf 368657)) (node (lf 65426915254343) (lf 828740401325604878) (lf 65426915254343) (lf 65426915254343)) (lf 1007731)) (node (node (lf 9346855575561) (lf 138548935098396) (lf 9346855575561) (lf 9346855575561)) (node (lf 11511308765289750364200) (lf 1044920335231418382) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 7047258181) (lf 8560181064089500958776) (lf 7047258181) (lf 7047258181)) (lf 3375389)) (node (node (lf 963870386419851410) (lf 117659958689846) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4362575929) (lf 1044936279022436408) (lf 4362575929) (lf 4362575929)) (lf 139104127590605) (lf 3539291))) (node (node (node (lf 4630618117) (lf 900827138461597726) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 7822320299542938452008) (lf 101716168319113) (lf 101716168319113)) (node (lf 44535523139599) (lf 828737102790721544) (lf 44535523139599) (lf 44535523139599)) (lf 113039213253971786519593014)) (node (node (lf 42333143965709) (lf 9150341744470226436112) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864357) (lf 137997836746760) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108003719927611542) (lf 7305649325995941199894) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2089087)) (node (node (lf 1543675923) (lf 94569274638376) (lf 1543675923) (lf 1543675923)) (node (lf 1548459) (lf 1044920335634071572) (lf 1548459) (lf 1548459)) (node (lf 7986815079) (lf 108857557303364) (lf 7986815079) (lf 7986815079)) (lf 3457321)) (node (node (lf 103914386137229) (lf 136352864600136) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115941660810297348) (lf 129752774836292) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 140203773485231) (lf 3195253))) (node (node (node (lf 4764917767) (lf 918844280247222307) (lf 4764917767) (lf 4764917767)) (node (lf 4094009357) (lf 783720898397323308) (lf 4094009357) (lf 4094009357)) (node (lf 5436465225) (lf 9076861008551869251592) (lf 5436465225) (lf 5436465225)) (lf 140204310192311)) (node (node (lf 95118293049477) (lf 9297969740255699828752) (lf 95118293049477) (lf 95118293049477)) (node (lf 6936804533563976614036) (lf 1130484879725854732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 137453047988378) (lf 9076861016248450646038) (lf 137453047988378) (lf 137453047988378)) (lf 139654890193088)) (node (node (lf 10182981059645083369476) (lf 109962706092076) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575901) (lf 1071941933532561430) (lf 4362575901) (lf 4362575901)) (node (lf 8121032807) (lf 1098987168514834502) (lf 8121032807) (lf 8121032807)) (lf 3473729)) (node (node (lf 105563720745104) (lf 138552827412566) (lf 105563720745104) (lf 105563720745104)) (node (lf 44535120453701) (lf 1071965573368102982) (lf 44535120453701) (lf 44535120453701)) (lf 893009) (lf 3506557))) (node (node (node (lf 79791760605864921497911300) (lf 95667175669776) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468943) (lf 9150449850652492824628) (lf 7449468943) (lf 7449468943)) (node (lf 64327135158341) (lf 1044912086343876620) (lf 64327135158341) (lf 64327135158341)) (lf 66528306077753)) (node (node (lf 43433863667727) (lf 9298113855443775946768) (lf 43433863667727) (lf 43433863667727)) (node (lf 12282388631) (lf 1071941932861472780) (lf 12282388631) (lf 12282388631)) (node (lf 942183) (lf 90165859713060) (lf 942183) (lf 942183)) (lf 3178761)) (node (node (lf 47832447049751) (lf 138550143057966) (lf 47832447049751) (lf 47832447049751)) (node (lf 4362592303) (lf 1044925283906158628) (lf 4362592303) (lf 4362592303)) (node (lf 7449976939) (lf 1108013059601662032) (lf 7449976939) (lf 7449976939)) (lf 3457357)) (node (node (lf 1026915284316102788) (lf 864776895597117468) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 57730333810761) (lf 135247849717787) (lf 57730333810761) (lf 57730333810761)) (lf 68727597867061) (lf 10469531676)))) (node (node (node (node (lf 1138823) (lf 16643981347) (lf 1138823) (lf 1138823)) (node (lf 57727112224777) (lf 7379481348182792060968) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928820162629) (lf 1130537662727225452) (lf 59928820162629) (lf 59928820162629)) (lf 9298276040563618513076)) (node (node (lf 9597722763) (lf 7084261372214724771856) (lf 9597722763) (lf 9597722763)) (node (lf 532497) (lf 698136016694919176) (lf 532497) (lf 532497)) (node (lf 65426780905495) (lf 1071934784022380558) (lf 65426780905495) (lf 65426780905495)) (lf 2056435)) (node (node (lf 44531361898505) (lf 95668115193886) (lf 44531361898505) (lf 44531361898505)) (node (lf 136901614297269) (lf 1130534357884059662) (lf 136901614297269) (lf 136901614297269)) (node (lf 7852564549) (lf 1062950674377605176) (lf 7852564549) (lf 7852564549)) (lf 3522845)) (node (node (lf 237595) (lf 109964048269376) (lf 237595) (lf 237595)) (node (lf 565315) (lf 1071957876786708536) (lf 565315) (lf 565315)) (lf 1135037413930598604) (lf 3228003))) (node (node (node (lf 9463472261) (lf 819747494782369827) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 9371846801737359360040) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 61028331806735) (lf 8560117987306438590472) (lf 61028331806735) (lf 61028331806735)) (lf 140204444672243)) (node (node (lf 80999653353768227677749252) (lf 7527046280379342618640) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101716973740197) (lf 1130531058946473992) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691900403601495457864) (lf 828744800714293270) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 17114783983)) (node (node (lf 14161191059) (lf 105564391079976) (lf 14161191059) (lf 14161191059)) (node (lf 1564843) (lf 1071941933398343700) (lf 1564843) (lf 1564843)) (node (lf 7986798663) (lf 5906235460) (lf 7986798663) (lf 7986798663)) (lf 3244337)) (node (node (lf 10551960982613777399830) (lf 116561923440716) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 47834057990151) (lf 134150821412932) (lf 47834057990151) (lf 47834057990151)) (lf 131407344877742) (lf 3252619))) (node (node (node (lf 13355786375) (lf 112163272900684) (lf 13355786375) (lf 13355786375)) (node (lf 130303739125925) (lf 7527172396562072010796) (lf 130303739125925) (lf 130303739125925)) (node (lf 5436416017) (lf 6051207673089068548108) (lf 5436416017) (lf 5436416017)) (lf 9372063017957968232630)) (node (node (lf 6346382602072256233604) (lf 9150449830861283524624) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9002857884217955877012) (lf 828747552983023628) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8389369933) (lf 891802890871013412) (lf 8389369933) (lf 8389369933)) (lf 3219847)) (node (node (lf 117110136348821) (lf 136350985551916) (lf 117110136348821) (lf 117110136348821)) (node (lf 4094009373) (lf 90170355908644) (lf 4094009373) (lf 4094009373)) (node (lf 136904835915977) (lf 8781695123058330501190) (lf 136904835915977) (lf 136904835915977)) (lf 3195205)) (node (node (lf 1351717) (lf 139654889193596) (lf 1351717) (lf 1351717)) (node (lf 48933703852103) (lf 1107994370387132486) (lf 48933703852103) (lf 48933703852103)) (lf 7986913395) (lf 3408255))) (node (node (node (lf 92918464454791) (lf 109960827043856) (lf 92918464454791) (lf 92918464454791)) (node (lf 12819226767) (lf 918839882334961728) (lf 12819226767) (lf 12819226767)) (node (lf 48933972254741) (lf 6051198666989325418510) (lf 48933972254741) (lf 48933972254741)) (lf 136905775554793)) (node (node (lf 81605370723245044590043142) (lf 92369446043676) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 16577388695) (lf 1107970729880502284) (lf 16577388695) (lf 16577388695)) (node (lf 1925349) (lf 1098968476817162276) (lf 1925349) (lf 1925349)) (lf 3326217)) (node (node (lf 10256777044239291965458) (lf 109963242962996) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8523341879) (lf 1071946881670430756) (lf 8523341879) (lf 8523341879)) (node (lf 16040943819) (lf 1108016358136594512) (lf 16040943819) (lf 16040943819)) (lf 3408215)) (node (node (lf 15503581353) (lf 6346436652957855711262) (lf 15503581353) (lf 15503581353)) (node (lf 128106595147913) (lf 138004279394392) (lf 128106595147913) (lf 128106595147913)) (lf 112434676557187077582389300) (lf 11543085091))))) (node (node (node (node (node (lf 90117) (lf 12214255651) (lf 90117) (lf 90117)) (node (lf 15503646895) (lf 9297933719155262193694) (lf 15503646895) (lf 15503646895)) (node (lf 127556839325832) (lf 138005219033176) (lf 127556839325832) (lf 127556839325832)) (lf 139104664576213)) (node (node (lf 110512261111941) (lf 136349106503696) (lf 110512261111941) (lf 110512261111941)) (node (lf 385069) (lf 963880277192065096) (lf 385069) (lf 385069)) (node (lf 134704470319253) (lf 7305649321597894688782) (lf 134704470319253) (lf 134704470319253)) (lf 16712114409)) (node (node (lf 6420178585566483398790) (lf 105563585773596) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 66524279136309) (lf 738675560569667598) (lf 66524279136309) (lf 66524279136309)) (node (lf 1892547) (lf 9076843009546522525732) (lf 1892547) (lf 1892547)) (lf 3211535)) (node (node (lf 118209782145171) (lf 138550545711156) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819292335) (lf 138001057873976) (lf 12819292335) (lf 12819292335)) (node (lf 8389501005) (lf 9076861061328427384936) (lf 8389501005) (lf 8389501005)) (lf 3293529))) (node (node (node (lf 1089541) (lf 17046683683) (lf 1089541) (lf 1089541)) (node (lf 10920940896786378424328) (lf 819747496393097256) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 100344827939109294114947084) (lf 1130538762373087342) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 2023543)) (node (node (lf 7453250302387237781643) (lf 6715371526736136437776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282388627) (lf 828747552714588168) (lf 12282388627) (lf 12282388627)) (node (lf 135804116164807) (lf 738671708118220820) (lf 135804116164807) (lf 135804116164807)) (lf 14020088513050675216444)) (node (node (lf 5435957257) (lf 112160789856286) (lf 5435957257) (lf 5435957257)) (node (lf 1116998273120780468) (lf 1130504671472320532) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 15638241445) (lf 1062950674377670712) (lf 15638241445) (lf 15638241445)) (lf 3490079)) (node (node (lf 1269899) (lf 136352327729216) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 138001997414468) (lf 1663171) (lf 1663171)) (lf 1957999) (lf 3260777))) (node (node (node (lf 11074183301) (lf 963877533915988008) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 963862685006020648) (lf 15772016811) (lf 15772016811)) (node (lf 100948774286038799349235726) (lf 1062924286098440200) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 136905775440055)) (node (node (lf 95118293049483) (lf 783705505234534416) (lf 95118293049483) (lf 95118293049483)) (node (lf 103916265447573) (lf 1098963530357309448) (lf 103916265447573) (lf 103916265447573)) (node (lf 680011) (lf 9002902903167637831702) (lf 680011) (lf 680011)) (lf 2089213)) (node (node (lf 1220629) (lf 136350717116456) (lf 1220629) (lf 1220629)) (node (lf 2056371) (lf 137998776172566) (lf 2056371) (lf 2056371)) (node (lf 16577847527) (lf 127550328864836) (lf 16577847527) (lf 16577847527)) (lf 3309881)) (node (node (lf 1302685) (lf 14227767374) (lf 1302685) (lf 1302685)) (node (lf 118210990497927) (lf 138001997496390) (lf 118210990497927) (lf 118210990497927)) (lf 7449976913) (lf 3187075))) (node (node (node (lf 13355901063) (lf 1117009268907638868) (lf 13355901063) (lf 13355901063)) (node (lf 846771849111306380) (lf 7379508373079091216430) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295916691) (lf 738667310608580620) (lf 14295916691) (lf 14295916691)) (lf 66528440393833)) (node (node (lf 7527046286980976582788) (lf 918813494055895056) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 65424767508503) (lf 1130512367516958732) (lf 65424767508503) (lf 65424767508503)) (node (lf 6376054815) (lf 891802891542118436) (lf 6376054815) (lf 6376054815)) (lf 3318163)) (node (node (lf 954862087049461892) (lf 105564793733166) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12685058221) (lf 1130512369127571492) (lf 12685058221) (lf 12685058221)) (node (lf 128108474212521) (lf 129749620555856) (lf 128108474212521) (lf 128108474212521)) (lf 3162439)) (node (node (lf 99517413531813) (lf 7895963154052764991516) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729259986953) (lf 138004279394384) (lf 57729259986953) (lf 57729259986953)) (lf 16309182643) (lf 116561319460899)))) (node (node (node (node (lf 548871) (lf 13423370312) (lf 548871) (lf 548871)) (node (lf 126456052433030) (lf 6641602578033813061672) (lf 126456052433030) (lf 126456052433030)) (node (lf 7181295691) (lf 1130534363923857512) (lf 7181295691) (lf 7181295691)) (lf 136905641205941)) (node (node (lf 900812293645844612) (lf 6346382602065745772560) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 385041) (lf 9150548947436481200212) (lf 385041) (lf 385041)) (node (lf 134154714497172) (lf 8781388847497343172622) (lf 134154714497172) (lf 134154714497172)) (lf 1121531563521933496)) (node (node (lf 783713206245908614) (lf 116558702215196) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 35737953542185) (lf 137998239301646) (lf 35737953542185) (lf 35737953542185)) (node (lf 1876069) (lf 101160439021624) (lf 1876069) (lf 1876069)) (lf 3162391)) (node (node (lf 118209782145159) (lf 112162400469046) (lf 118209782145159) (lf 118209782145159)) (node (lf 17114325167) (lf 138001057972280) (lf 17114325167) (lf 17114325167)) (lf 139104127639757) (lf 3440987))) (node (node (node (lf 4630585349) (lf 878307490923020316) (lf 4630585349) (lf 4630585349)) (node (lf 12416524425) (lf 9298023796645367906344) (lf 12416524425) (lf 12416524425)) (node (lf 129756131049612) (lf 6789140484234552836104) (lf 129756131049612) (lf 129756131049612)) (lf 66528440148023)) (node (node (lf 42333143932939) (lf 756683907470262288) (lf 42333143932939) (lf 42333143932939)) (node (lf 1482805) (lf 891797947497889800) (lf 1482805) (lf 1482805)) (node (lf 118211594469526) (lf 1107966880113098772) (lf 118211594469526) (lf 118211594469526)) (lf 16980484285)) (node (node (lf 9731940489) (lf 136350046027806) (lf 9731940489) (lf 9731940489)) (node (lf 94905178124558540946620442) (lf 85222083919892) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1099008067021611172) (lf 8781713129760258621496) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3227941)) (node (node (lf 10478164998020038606860) (lf 13422411848) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 46734412128261) (lf 16845045828) (lf 46734412128261) (lf 46734412128261)) (lf 7449731119) (lf 3408241))) (node (node (node (lf 4764803079) (lf 1135014320024813612) (lf 4764803079) (lf 4764803079)) (node (lf 7315234859) (lf 9371909852132142661672) (lf 7315234859) (lf 7315234859)) (node (lf 100949364644899552838074382) (lf 74772696924168) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 135805995245751)) (node (node (lf 95118293082253) (lf 810727102998806544) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915996881045) (lf 698136016963354636) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728667) (lf 1098960780235833366) (lf 1728667) (lf 1728667)) (lf 16980582593)) (node (node (lf 46731190509573) (lf 98967589650476) (lf 46731190509573) (lf 46731190509573)) (node (lf 1548349) (lf 1044920335768289302) (lf 1548349) (lf 1548349)) (node (lf 2023655) (lf 108857557385286) (lf 2023655) (lf 2023655)) (lf 3350935)) (node (node (lf 1286289) (lf 17046683726) (lf 1286289) (lf 1286289)) (node (lf 8486466154191170060422) (lf 1130531063107223622) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 909393) (lf 3416479))) (node (node (node (lf 40134926016521) (lf 86871082516496) (lf 40134926016521) (lf 40134926016521)) (node (lf 8707709974640019669132) (lf 9298059828740921819182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8929188018558074372242) (lf 828739302619283468) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 66528440295481)) (node (node (lf 43433863553039) (lf 1116971880478785552) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416639127) (lf 1130531059214909452) (lf 12416639127) (lf 12416639127)) (node (lf 843877) (lf 8781541981979301953572) (lf 843877) (lf 843877)) (lf 3482023)) (node (node (lf 30238650327059) (lf 116559910174766) (lf 30238650327059) (lf 30238650327059)) (node (lf 16980091053) (lf 137999715794980) (lf 16980091053) (lf 16980091053)) (node (lf 1049465172316979368) (lf 1062977062656868432) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3293511)) (node (node (lf 125906229502117) (lf 7527046286976412385308) (lf 125906229502117) (lf 125906229502117)) (node (lf 57730333745221) (lf 138004682096720) (lf 57730333745221) (lf 57730333745221)) (lf 68727329415253) (lf 900799095143424016)))) (node (node (node (node (lf 1138821) (lf 14227767363) (lf 1138821) (lf 1138821)) (node (lf 7046766629) (lf 774711500119310376) (lf 7046766629) (lf 7046766629)) (node (lf 1053954476615417994) (lf 1071986464089030764) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139104664330421)) (node (node (lf 2885787659) (lf 9297861653864642740240) (lf 2885787659) (lf 2885787659)) (node (lf 4362412049) (lf 130852286586990) (lf 4362412049) (lf 4362412049)) (node (lf 48934106488855) (lf 828740402130911246) (lf 48934106488855) (lf 48934106488855)) (lf 1007723)) (node (node (lf 1140973581) (lf 139648446742556) (lf 1140973581) (lf 1140973581)) (node (lf 11511308769138242404392) (lf 1130531059349127182) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7047258149) (lf 9076689898154307928120) (lf 7047258149) (lf 7047258149)) (lf 3391773)) (node (node (lf 963870385950048390) (lf 136351656640566) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187619047702584) (lf 1130531062167699512) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 139104127590573) (lf 3318163))) (node (node (node (lf 2483200005) (lf 878296496611885096) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 7896107275837910876200) (lf 128105521160357) (lf 128105521160357)) (node (lf 61028331806791) (lf 7305739390291907379208) (lf 61028331806791) (lf 61028331806791)) (lf 113039213253971786519461942)) (node (node (lf 42334217707533) (lf 9297915697060171284496) (lf 42334217707533) (lf 42334217707533)) (node (lf 64325255864341) (lf 85221278679048) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882133) (lf 738672807629848598) (lf 66526426882133) (lf 66526426882133)) (lf 14093884496544902529118)) (node (node (lf 3422740499) (lf 95668786282536) (lf 3422740499) (lf 3422740499)) (node (lf 1548443) (lf 1130531059751780372) (lf 1548443) (lf 1548443)) (node (lf 7047274567) (lf 1044943972181000260) (lf 7047274567) (lf 7047274567)) (lf 3162411)) (node (node (lf 846763051944411276) (lf 138551887888456) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1630279) (lf 138004547862596) (lf 1630279) (lf 1630279)) (lf 140203773452463) (lf 3309941))) (node (node (node (lf 9597689991) (lf 918844288233209928) (lf 9597689991) (lf 9597689991)) (node (lf 7315234829) (lf 7084360466799689891884) (lf 7315234829) (lf 7315234829)) (node (lf 5436465169) (lf 6051171644292049518604) (lf 5436465169) (lf 5436465169)) (lf 135805189939383)) (node (node (lf 112710479093893) (lf 9150404794865009737744) (lf 112710479093893) (lf 112710479093893)) (node (lf 9002857885867424759972) (lf 1130485979237498892) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6241820749) (lf 9076897045045469675542) (lf 6241820749) (lf 6241820749)) (lf 3162371)) (node (node (lf 117108525670547) (lf 112161729380396) (lf 117108525670547) (lf 117108525670547)) (node (lf 8389140541) (lf 1107970730551590934) (lf 8389140541) (lf 8389140541)) (node (lf 8121032777) (lf 1107994367903793222) (lf 8121032777) (lf 8121032777)) (lf 3522881)) (node (node (lf 303139) (lf 139652339056726) (lf 303139) (lf 303139)) (node (lf 48933166964805) (lf 1130534361642156102) (lf 48933166964805) (lf 48933166964805)) (lf 860241) (lf 3539325))) (node (node (node (lf 9740205152082650513412) (lf 98965710602256) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049810447) (lf 9298023803242437673012) (lf 61026049810447) (lf 61026049810447)) (node (lf 46734814781461) (lf 1062926485121794060) (lf 46734814781461) (lf 46734814781461)) (lf 66528305946681)) (node (node (lf 81604190059559036492267526) (lf 9298275985030361579536) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 16577388723) (lf 1130534357749841932) (lf 16577388723) (lf 16577388723)) (node (lf 843811) (lf 1044925280483409956) (lf 843811) (lf 843811)) (lf 3211529)) (node (node (lf 47832446984199) (lf 139649654702126) (lf 47832446984199) (lf 47832446984199)) (node (lf 4362592287) (lf 1130531060825522212) (lf 4362592287) (lf 4362592287)) (node (lf 16040960235) (lf 1071986461069115472) (lf 16040960235) (lf 16040960235)) (lf 3359055)) (node (node (lf 1026919682362613892) (lf 9298023790048298139676) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 48933703852041) (lf 135250333057104) (lf 48933703852041) (lf 48933703852041)) (lf 66528305913909) (lf 10603749406)))) (node (node (node (node (lf 1204359) (lf 16643981379) (lf 1204359) (lf 1204359)) (node (lf 3825541129) (lf 7379508369780556333096) (lf 3825541129) (lf 3825541129)) (node (lf 44535388872717) (lf 1108015261108060268) (lf 44535388872717) (lf 44535388872717)) (lf 9298276040563618382004)) (node (node (lf 11476770955) (lf 7379409277394614468624) (lf 11476770955) (lf 11476770955)) (node (lf 11215908652483279650832) (lf 698139315229851656) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 103367511432038939215151174) (lf 1098956382189256718) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056427)) (node (node (lf 5435957263) (lf 98966650126366) (lf 5435957263) (lf 5435957263)) (node (lf 106115288719529) (lf 1107970730014720014) (lf 106115288719529) (lf 106115288719529)) (node (lf 7852564517) (lf 1071957873766563896) (lf 7852564517) (lf 7852564517)) (lf 3359007)) (node (node (lf 253979) (lf 112163071557696) (lf 253979) (lf 253979)) (node (lf 581699) (lf 1130537659237564472) (lf 581699) (lf 581699)) (lf 1135037413930598572) (lf 3309923))) (node (node (node (lf 10000343173) (lf 918826688060915747) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 7822338313941447966760) (lf 11745468587) (lf 11745468587)) (node (lf 43435743043599) (lf 891787497708224520) (lf 43435743043599) (lf 43435743043599)) (lf 136905775538391)) (node (node (lf 81000833945388945089052676) (lf 774698305979777040) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 101716973740181) (lf 1062934733338279944) (lf 101716973740181) (lf 101716973740181)) (node (lf 1549304248486510664) (lf 9076626829067826954262) (lf 1549304248486510664) (lf 1549304248486510664)) (lf 17114783935)) (node (node (lf 12013723795) (lf 109962437656616) (lf 12013723795) (lf 12013723795)) (node (lf 1564827) (lf 1130537656821645332) (lf 1564827) (lf 1564827)) (node (lf 16040927463) (lf 127550328799300) (lf 16040927463) (lf 16040927463)) (lf 3309873)) (node (node (lf 10551960982613777399822) (lf 117661435084876) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 98530627489893313900199942) (lf 138005084799044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 139654017663150) (lf 3277175))) (node (node (node (lf 10134610055) (lf 1117004865827602499) (lf 10134610055) (lf 10134610055)) (node (lf 130303739125901) (lf 918828887218683948) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 6789140486433576091660) (lf 1728595) (lf 1728595)) (lf 9150697582724241866934)) (node (node (lf 7526974222789667537028) (lf 7527172381168909221904) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 9002857885867424645268) (lf 1130504670935449612) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241755165) (lf 90165322743844) (lf 6241755165) (lf 6241755165)) (lf 3227907)) (node (node (lf 117110136283269) (lf 138550008840236) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389107757) (lf 137999715696676) (lf 8389107757) (lf 8389107757)) (node (lf 136904835915945) (lf 9076843028238220197958) (lf 136904835915945) (lf 136904835915945)) (lf 3227973)) (node (node (lf 88253503491431971867082756) (lf 6198817663272125448220) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 57729796874311) (lf 1130538759688732742) (lf 57729796874311) (lf 57729796874311)) (lf 16577896691) (lf 3441023))) (node (node (node (lf 110510650499207) (lf 112159850332176) (lf 110510650499207) (lf 110510650499207)) (node (lf 16040583343) (lf 9150539929242110165056) (lf 16040583343) (lf 16040583343)) (node (lf 64327403610133) (lf 6051207674188580175886) (lf 64327403610133) (lf 64327403610133)) (lf 136905775554745)) (node (node (lf 96216999387275) (lf 94568469331996) (lf 96216999387275) (lf 96216999387275)) (node (lf 9076653869361651925142) (lf 698139315632504846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990885) (lf 1107975676206120996) (lf 1990885) (lf 1990885)) (lf 3178765)) (node (node (lf 10256777044238822162438) (lf 112162266251316) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4228243487) (lf 1098968479434702884) (lf 4228243487) (lf 4228243487)) (node (lf 9224444023324234301610) (lf 1108013059601662040) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3424599)) (node (node (lf 12282306695) (lf 6715371534432717832222) (lf 12282306695) (lf 12282306695)) (node (lf 15570903238) (lf 129752774836312) (lf 15570903238) (lf 15570903238)) (lf 112434528969722038816768052) (lf 11543273516))))) (node (node (node (node (node (lf 155653) (lf 12214362166) (lf 155653) (lf 155653)) (node (lf 126456052433064) (lf 7379481342685233922078) (lf 126456052433064) (lf 126456052433064)) (node (lf 15570903176) (lf 1062977065811017832) (lf 15570903176) (lf 15570903176)) (lf 139104664576181)) (node (node (lf 110512261177481) (lf 138548129792016) (lf 110512261177481) (lf 110512261177481)) (node (lf 385065) (lf 1144024264971239496) (lf 385065) (lf 385065)) (node (lf 16376307922) (lf 738668409583337486) (lf 16376307922) (lf 16376307922)) (lf 16712114361)) (node (node (lf 711647915559436422) (lf 109961632350236) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 35737953558569) (lf 1130493675953225742) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990891) (lf 9076861023945032040484) (lf 1990891) (lf 1990891)) (lf 3244303)) (node (node (lf 100615985488007) (lf 139650057355316) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819292319) (lf 891813891691561016) (lf 12819292319) (lf 12819292319)) (node (lf 8389500973) (lf 9076870070726705397868) (lf 8389500973) (lf 8389500973)) (lf 3342681))) (node (node (node (lf 872488965) (lf 17046683715) (lf 872488965) (lf 872488965)) (node (lf 12416524453) (lf 7896026211044618059816) (lf 12416524453) (lf 12416524453)) (node (lf 130305886871693) (lf 1108019659154571380) (lf 130305886871693) (lf 130305886871693)) (lf 69827109511283)) (node (node (lf 1155085) (lf 7084306408210998558736) (lf 1155085) (lf 1155085)) (node (lf 16308953267) (lf 1130504670667014152) (lf 16308953267) (lf 16308953267)) (node (lf 118211661586583) (lf 9076536755975767752724) (lf 118211661586583) (lf 118211661586583)) (lf 14020088513050138345532)) (node (node (lf 79724190736521) (lf 10603839518) (lf 79724190736521) (lf 79724190736521)) (node (lf 1116994424628740264) (lf 85222083821588) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 16443613413) (lf 1107986671322464312) (lf 16443613413) (lf 16443613413)) (lf 3522847)) (node (node (lf 1286173) (lf 138551351017536) (lf 1286173) (lf 1286173)) (node (lf 1728707) (lf 10402529348) (lf 1728707) (lf 1728707)) (lf 7449960527) (lf 3309929))) (node (node (node (lf 1105927) (lf 900827139401121836) (lf 1105927) (lf 1105927)) (node (lf 15771984011) (lf 1116985074618318888) (lf 15771984011) (lf 15771984011)) (node (lf 100949364581849158054887438) (lf 891787498379329544) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 136905775308983)) (node (node (lf 112711552835723) (lf 9150368766067990708240) (lf 112711552835723) (lf 112711552835723)) (node (lf 101716973625493) (lf 1130537656016338952) (lf 101716973625493) (lf 101716973625493)) (node (lf 104576584825608356753915930) (lf 82469278318614) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2089209)) (node (node (lf 29139004465171) (lf 138549740404776) (lf 29139004465171) (lf 29139004465171)) (node (lf 1400987) (lf 891797948437413910) (lf 1400987) (lf 1400987)) (node (lf 16040911047) (lf 129749620555844) (lf 16040911047) (lf 16040911047)) (lf 3359035)) (node (node (lf 12953313425) (lf 14362001486) (lf 12953313425) (lf 12953313425)) (node (lf 1035945575462789314) (lf 108862053744710) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 909421) (lf 3219847))) (node (node (node (lf 1630343) (lf 1135023667417153620) (lf 1630343) (lf 1630343)) (node (lf 1062952877763674276) (lf 864786791201767470) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16309215443) (lf 8560027917512914272268) (lf 16309215443) (lf 16309215443)) (lf 66528440393817)) (node (node (lf 1171471) (lf 9298077826646756917264) (lf 1171471) (lf 1171471)) (node (lf 65424633258007) (lf 85221547048972) (lf 65424633258007) (lf 65424633258007)) (node (lf 8523604047) (lf 891802892078989348) (lf 8523604047) (lf 8523604047)) (lf 3326211)) (node (node (lf 7822230220957683957892) (lf 109962840309806) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12685058205) (lf 90165322481691) (lf 12685058205) (lf 12685058205)) (node (lf 136904835670185) (lf 130849266401360) (lf 136904835670185) (lf 136904835670185)) (lf 3211591)) (node (node (lf 95119098552453) (lf 9150341751067296202780) (lf 95119098552453) (lf 95119098552453)) (node (lf 48933703852101) (lf 129752774836304) (lf 48933703852101) (lf 48933703852101)) (lf 9224480056519836713138) (lf 9664225296)))) (node (node (node (node (lf 155659) (lf 13691805772) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 7084324435803647606824) (lf 1384489) (lf 1384489)) (node (lf 15772262603) (lf 1130537662458789992) (lf 15772262603) (lf 15772262603)) (lf 136905641074869)) (node (node (lf 900812294115631238) (lf 6420169578360718196752) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 368681) (lf 9298276023513268551766) (lf 368681) (lf 368681)) (node (lf 16376307860) (lf 9002749776382260445198) (lf 16376307860) (lf 16376307860)) (lf 1024123)) (node (node (lf 783713206178758790) (lf 117658213859356) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 66524816023605) (lf 891797947900542990) (lf 66524816023605) (lf 66524816023605)) (node (lf 7315726437) (lf 1044936275599589432) (lf 7315726437) (lf 7315726437)) (lf 3277079)) (node (node (lf 819742003734659206) (lf 12214452278) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 17114325151) (lf 101165472350264) (lf 17114325151) (lf 17114325151)) (lf 139104127639725) (lf 3473755))) (node (node (node (lf 1409392645) (lf 107212853329948) (lf 1409392645) (lf 1409392645)) (node (lf 15637881001) (lf 7527172394363048755240) (lf 15637881001) (lf 15637881001)) (node (lf 129756131049612) (lf 738665111048454152) (lf 129756131049612) (lf 129756131049612)) (lf 69826975031351)) (node (node (lf 15944059559941) (lf 7822176171160722800656) (lf 15944059559941) (lf 15944059559941)) (node (lf 64324987412501) (lf 1130512367248523272) (lf 64324987412501) (lf 64324987412501)) (node (lf 135254360342678) (lf 9076861015148939018260) (lf 135254360342678) (lf 135254360342678)) (lf 139104664527037)) (node (node (lf 79724123619464) (lf 138549069316126) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564861) (lf 137998642053140) (lf 1564861) (lf 1564861)) (node (lf 1892455) (lf 9076861034940148318264) (lf 1892455) (lf 1892455)) (lf 3309861)) (node (node (lf 10537312397) (lf 116561655005256) (lf 10537312397) (lf 10537312397)) (node (lf 97926090784102505085681668) (lf 127553751547972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 69826438324303) (lf 3457393))) (node (node (node (lf 1543626759) (lf 900815587817930787) (lf 1543626759) (lf 1543626759)) (node (lf 3020201997) (lf 9372062974519473537064) (lf 3020201997) (lf 3020201997)) (node (lf 5436465229) (lf 1044909887320621064) (lf 5436465229) (lf 5436465229)) (lf 140204310323415)) (node (node (lf 112710479126669) (lf 7822230214356251344912) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702859460757) (lf 1130481581190922252) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056395) (lf 1107967979624792086) (lf 2056395) (lf 2056395)) (lf 2072769)) (node (node (lf 46732801187861) (lf 100067101294636) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362575925) (lf 1130531059885998102) (lf 4362575925) (lf 4362575925)) (node (lf 1892551) (lf 1044943972181082182) (lf 1892551) (lf 1892551)) (lf 3375425)) (node (node (lf 1581213) (lf 138552693194836) (lf 1581213) (lf 1581213)) (node (lf 1035945575395639430) (lf 1062958374113345606) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7315726417) (lf 3441021))) (node (node (node (lf 9740061023700435124228) (lf 92368640737296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1062952877763625100) (lf 963865983540903982) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1744981) (lf 76971720081420) (lf 1744981) (lf 1744981)) (lf 66528440164409)) (node (node (lf 43432789794827) (lf 1134986279256702992) (lf 43432789794827) (lf 43432789794827)) (node (lf 16577405111) (lf 1062934733606715404) (lf 16577405111) (lf 16577405111)) (node (lf 942181) (lf 9002902910864219226148) (lf 942181) (lf 942181)) (lf 3514795)) (node (node (lf 47830836371475) (lf 117659421818926) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091037) (lf 90170356072484) (lf 16980091037) (lf 16980091037)) (node (lf 1117020816129196200) (lf 1071984262045827152) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3342663)) (node (node (lf 810742502202318980) (lf 9150359765465805717532) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 48933166948361) (lf 134150821412944) (lf 48933166948361) (lf 48933166948361)) (lf 68727329415221) (lf 900827137522073616)))) (node (node (node (node (lf 1204357) (lf 14228676692) (lf 1204357) (lf 1204357)) (node (lf 31338833158153) (lf 7822194198753371848744) (lf 31338833158153) (lf 31338833158153)) (node (lf 1679437) (lf 1130534364192292972) (lf 1679437) (lf 1679437)) (lf 134705544077493)) (node (node (lf 2885804043) (lf 6420178585559972954128) (lf 2885804043) (lf 2885804043)) (node (lf 532521) (lf 698134917183275016) (lf 532521) (lf 532521)) (node (lf 65426915254295) (lf 1107963581578117134) (lf 65426915254295) (lf 65426915254295)) (lf 2072827)) (node (node (lf 44531361898509) (lf 92369580261406) (lf 44531361898509) (lf 44531361898509)) (node (lf 106115288719541) (lf 1062934733740933134) (lf 106115288719541) (lf 106115288719541)) (node (lf 7315693637) (lf 101160975990840) (lf 7315693637) (lf 7315693637)) (lf 3473693)) (node (node (lf 963870386419851398) (lf 138550679928886) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12953559225) (lf 1062950677531951160) (lf 12953559225) (lf 12953559225)) (lf 130307497500845) (lf 3514795))) (node (node (node (lf 4630683653) (lf 810740295393411107) (lf 4630683653) (lf 4630683653)) (node (lf 128105521160329) (lf 9150485872852442087464) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523106831) (lf 828737103596027912) (lf 44535523106831) (lf 44535523106831)) (lf 113038991888536552793096246)) (node (node (lf 42333143932933) (lf 6641602564839673528336) (lf 42333143932933) (lf 42333143932933)) (node (lf 64324987297813) (lf 137997836812296) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426882121) (lf 8560027923010472411158) (lf 66526426882121) (lf 66526426882121)) (lf 14093884496544902398014)) (node (node (lf 10134659219) (lf 98967321215016) (lf 10134659219) (lf 10134659219)) (node (lf 2056381) (lf 1062934734143586324) (lf 2056381) (lf 2056381)) (node (lf 7986864231) (lf 1062958370958917700) (lf 7986864231) (lf 7986864231)) (lf 3195179)) (node (node (lf 1302559) (lf 139651399532616) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 130852286480452) (lf 47834058006599) (lf 47834058006599)) (lf 139654017663206) (lf 3162487))) (node (node (node (lf 10134560903) (lf 109964249645128) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 9297969755648862617644) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436448841) (lf 6789041407241773760524) (lf 5436448841) (lf 5436448841)) (lf 9372063017957968363734)) (node (node (lf 112711552835717) (lf 9371765723749927010320) (lf 112711552835717) (lf 112711552835717)) (node (lf 9002857885867424759956) (lf 738675560435449868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8389369941) (lf 828752496758816804) (lf 8389369941) (lf 8389369941)) (lf 3187075)) (node (node (lf 117110136283283) (lf 11543363628) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074909) (lf 828752501791981604) (lf 4094074909) (lf 4094074909)) (node (lf 7047028777) (lf 1044943972181147718) (lf 7047028777) (lf 7047028777)) (lf 3547567)) (node (node (lf 352291) (lf 138555109113976) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 1098987171132375110) (lf 57729259987013) (lf 57729259987013)) (lf 1657385143260479568) (lf 3359103))) (node (node (node (lf 9740205152083120300038) (lf 100065222246416) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 11745452175) (lf 7527172400960118521908) (lf 11745452175) (lf 11745452175)) (node (lf 51133264076869) (lf 1062926485121859596) (lf 51133264076869) (lf 51133264076869)) (lf 66527500640313)) (node (node (lf 81605370723237347941498886) (lf 9372062961325334003728) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12819292311) (lf 1098963530625744908) (lf 12819292311) (lf 12819292311)) (node (lf 106994141370981130044981282) (lf 1062939679261327396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3260681)) (node (node (lf 10256632915856606773254) (lf 100067638165556) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8523358271) (lf 1062939682415673380) (lf 8523358271) (lf 8523358271)) (node (lf 15906726091) (lf 1108015258624950352) (lf 15906726091) (lf 15906726091)) (lf 3457359)) (node (node (lf 12282355881) (lf 7527172387765978988572) (lf 12282355881) (lf 12282355881)) (node (lf 57729796874249) (lf 138005219033168) (lf 57729796874249) (lf 57729796874249)) (lf 68727329300533) (lf 11274616867)))) (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 7527082322370501181480) (lf 7046897705) (lf 7046897705)) (node (lf 59928820162573) (lf 1130538762238869612) (lf 59928820162573) (lf 59928820162573)) (lf 9150688575524852891828)) (node (node (lf 13624254603) (lf 9150296708473952649232) (lf 13624254603) (lf 13624254603)) (node (lf 12282405043) (lf 698140414741495816) (lf 12282405043) (lf 12282405043)) (node (lf 103366625961301253300994070) (lf 1107963581578215438) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 2072701)) (node (node (lf 1140957193) (lf 100066161770526) (lf 1140957193) (lf 1140957193)) (node (lf 136902151184567) (lf 1130485979774369812) (lf 136902151184567) (lf 136902151184567)) (node (lf 6778560549) (lf 1098979471933440056) (lf 6778560549) (lf 6778560549)) (lf 3408159)) (node (node (lf 1286299) (lf 12885540928) (lf 1286299) (lf 1286299)) (node (lf 614467) (lf 1107986673805738040) (lf 614467) (lf 614467)) (lf 1067481769849749676) (lf 3342691))) (node (node (node (lf 11074084997) (lf 918841537642201128) (lf 11074084997) (lf 11074084997)) (node (lf 11611234443) (lf 9150503887250951602216) (lf 11611234443) (lf 11611234443)) (node (lf 52232104501263) (lf 74772159954952) (lf 52232104501263) (lf 52232104501263)) (lf 136905775538359)) (node (node (lf 81000834017446539126980612) (lf 9297933711458680799248) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 99517816152213) (lf 1130533257969762312) (lf 99517816152213) (lf 99517816152213)) (node (lf 1549304248486494280) (lf 1044917583901917206) (lf 1549304248486494280) (lf 1549304248486494280)) (lf 17114718399)) (node (node (lf 14161207443) (lf 112161460944936) (lf 14161207443) (lf 14161207443)) (node (lf 2056383) (lf 1130538756333289492) (lf 2056383) (lf 2056383)) (node (lf 16577798375) (lf 130849266335812) (lf 16577798375) (lf 16577798375)) (lf 3473717)) (node (node (lf 10671546511) (lf 136353133035596) (lf 10671546511) (lf 10671546511)) (node (lf 98531217785703672605851654) (lf 135250333057092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 139654017630382) (lf 3309943))) (node (node (node (lf 1171591) (lf 1135019269370642508) (lf 1171591) (lf 1171591)) (node (lf 130304812884133) (lf 9298077842039919706156) (lf 130304812884133) (lf 130304812884133)) (node (lf 5839167571) (lf 738667309266403340) (lf 5839167571) (lf 5839167571)) (lf 9372063017957162926262)) (node (node (lf 7527046280383705464964) (lf 900799095546380304) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 85221546950668) (lf 1499191) (lf 1499191)) (node (lf 8389369885) (lf 90165859614756) (lf 8389369885) (lf 8389369885)) (lf 3260675)) (node (node (lf 810733704834072708) (lf 139649520484396) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8389107741) (lf 891802890870751259) (lf 8389107741) (lf 8389107741)) (node (lf 128108608430249) (lf 9076861042636729712710) (lf 128108608430249) (lf 128108608430249)) (lf 3260741)) (node (node (lf 88255274414894044227608610) (lf 6641584557038233780252) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535120453641) (lf 10402594896) (lf 44535120453641) (lf 44535120453641)) (lf 16443662547) (lf 3473791))) (node (node (node (lf 110512261111943) (lf 9664315408) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040452239) (lf 9298113881832055013440) (lf 16040452239) (lf 16040452239)) (node (lf 64327135043605) (lf 675618014800035854) (lf 64327135043605) (lf 64327135043605)) (lf 16712130793)) (node (node (lf 96216999387271) (lf 95667980976156) (lf 96216999387271) (lf 96216999387271)) (node (lf 1515577) (lf 1130484879860072462) (lf 1515577) (lf 1515577)) (node (lf 1876163) (lf 1044925280483475492) (lf 1876163) (lf 1876163)) (lf 3195149)) (node (node (lf 10256777044239291965446) (lf 12080234548) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 8523341871) (lf 1130537657895387172) (lf 8523341871) (lf 8523341871)) (node (lf 1941613) (lf 1108015258624950360) (lf 1941613) (lf 1941613)) (lf 3178841)) (node (node (lf 15503646889) (lf 7379454321087469649950) (lf 15503646889) (lf 15503646889)) (node (lf 13490503816) (lf 138004547862616) (lf 13490503816) (lf 13490503816)) (lf 139104933028083) (lf 11677319203))))) (node (node (node (node (node (lf 90119) (lf 12885426211) (lf 90119) (lf 90119)) (node (lf 126455515512966) (lf 9371765731446508404766) (lf 126455515512966) (lf 126455515512966)) (node (lf 1663051) (lf 1130533264412213352) (lf 1663051) (lf 1663051)) (lf 139104933028021)) (node (node (lf 756683911430455428) (lf 139647641436176) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 4362461201) (lf 9298122893429356281928) (lf 4362461201) (lf 4362461201)) (node (lf 14295908500) (lf 738668410120208398) (lf 14295908500) (lf 14295908500)) (lf 136905641238713)) (node (node (lf 783705509597364358) (lf 112160655638556) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 66524816023607) (lf 828747553117241358) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925315) (lf 9076897052742051069988) (lf 1925315) (lf 1925315)) (lf 3195157)) (node (node (lf 118208171532423) (lf 105565330604086) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114325175) (lf 1130512370469748792) (lf 17114325175) (lf 17114325175)) (node (lf 7315497005) (lf 9076897092324469669996) (lf 7315497005) (lf 7315497005)) (lf 3359067))) (node (node (node (lf 1409359877) (lf 878288799225069596) (lf 1409359877) (lf 1409359877)) (node (lf 11342749833) (lf 9371765736944066543656) (lf 11342749833) (lf 11342749833)) (node (lf 15839371466) (lf 6789041405042750504968) (lf 15839371466) (lf 15839371466)) (lf 69827109511255)) (node (node (lf 15944059559947) (lf 7379454313390888255504) (lf 15944059559947) (lf 15944059559947)) (node (lf 16308920467) (lf 85221278515208) (lf 16308920467) (lf 16308920467)) (node (lf 135804116066455) (lf 9002839851673342902292) (lf 135804116066455) (lf 135804116066455)) (lf 114852565098911132447113276)) (node (node (lf 9731956877) (lf 116558836432926) (lf 9731956877) (lf 9731956877)) (node (lf 1116998273120780456) (lf 137998641954836) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 15906676901) (lf 8707908139066776682552) (lf 15906676901) (lf 15906676901)) (lf 3178789)) (node (node (lf 10478164980977407000588) (lf 139650862661696) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 46734412161093) (lf 16844980292) (lf 46734412161093) (lf 46734412161093)) (lf 8523735119) (lf 3342697))) (node (node (node (lf 1006706695) (lf 918841537910636588) (lf 1006706695) (lf 1006706695)) (node (lf 1417261) (lf 9298113868637915480104) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465358) (lf 891787498916200456) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 140204310421719)) (node (node (lf 95117487743109) (lf 9297942718657935556624) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702591025317) (lf 1107970729612066824) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728715) (lf 1107967979624726550) (lf 1728715) (lf 1728715)) (lf 2089153)) (node (node (lf 46731190509587) (lf 139649252048936) (lf 46731190509587) (lf 46731190509587)) (node (lf 2056363) (lf 85222218137622) (lf 2056363) (lf 2056363)) (node (lf 1958119) (lf 134148203937860) (lf 1958119) (lf 1958119)) (lf 3391803)) (node (node (lf 1302673) (lf 16643981390) (lf 1302673) (lf 1302673)) (node (lf 963880284776317062) (lf 138001997561926) (lf 963880284776317062) (lf 963880284776317062)) (lf 7449944145) (lf 3375485))) (node (node (node (lf 1122313) (lf 1144052856904466556) (lf 1122313) (lf 1122313)) (node (lf 1062944631225090188) (lf 9150449847353957941294) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14430134419) (lf 9076536751577721241612) (lf 14430134419) (lf 14430134419)) (lf 66528440393785)) (node (node (lf 25840603766799) (lf 954842291477528592) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639155) (lf 85221547114508) (lf 12416639155) (lf 12416639155)) (node (lf 6375989279) (lf 8560181053094384680996) (lf 6375989279) (lf 6375989279)) (lf 3350935)) (node (node (lf 954862087519248516) (lf 112161863598126) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 16980091061) (lf 90170356006948) (lf 16980091061) (lf 16980091061)) (node (lf 1117020816129425608) (lf 134148203937872) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3227975)) (node (node (lf 125905692598437) (lf 9371702679952213475356) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729796874309) (lf 138004547862608) (lf 57729796874309) (lf 57729796874309)) (lf 2007157) (lf 878287698908119056)))) (node (node (node (node (lf 77978150488493595035746308) (lf 639043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 7379472340983537303592) (lf 3825541157) (lf 3825541157)) (node (lf 13758980235) (lf 1108013062084804712) (lf 13758980235) (lf 13758980235)) (lf 139104664461525)) (node (node (lf 900812294115631236) (lf 7379400270195359711248) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 532525) (lf 85221547401228) (lf 532525) (lf 532525)) (node (lf 1761367) (lf 9076536752677232869390) (lf 1761367) (lf 1761367)) (lf 1040507)) (node (node (lf 1187857) (lf 136349911810076) (lf 1187857) (lf 1187857)) (node (lf 66524816023593) (lf 85221681266702) (lf 66524816023593) (lf 66524816023593)) (node (lf 7852597349) (lf 891813887195267128) (lf 7852597349) (lf 7852597349)) (lf 3326231)) (node (node (lf 963857191810515078) (lf 116560447045686) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1581121) (lf 138001058037816) (lf 1581121) (lf 1581121)) (lf 130307900154029) (lf 3490139))) (node (node (node (lf 2483134469) (lf 1144021518205829148) (lf 2483134469) (lf 2483134469)) (node (lf 15637749897) (lf 900812289685913640) (lf 15637749897) (lf 15637749897)) (node (lf 15839371404) (lf 8560027915313891016712) (lf 15839371404) (lf 15839371404)) (lf 65427854778423)) (node (node (lf 24740957921293) (lf 7895963147455695224848) (lf 24740957921293) (lf 24740957921293)) (node (lf 31339638464533) (lf 85221278613512) (lf 31339638464533) (lf 31339638464533)) (node (lf 135254360244374) (lf 738672806824542230) (lf 135254360244374) (lf 135254360244374)) (lf 1139548161054703804)) (node (node (lf 1204243) (lf 139648580960286) (lf 1204243) (lf 1204243)) (node (lf 1548467) (lf 137998642118676) (lf 1548467) (lf 1548467)) (node (lf 7449944167) (lf 108857020432452) (lf 7449944167) (lf 7449944167)) (lf 3326245)) (node (node (lf 12684861589) (lf 117661166649416) (lf 12684861589) (lf 12684861589)) (node (lf 97926681079912863791333380) (lf 138004279394372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 69826438094895) (lf 3482023))) (node (node (node (lf 4764852231) (lf 1116988373153112110) (lf 4764852231) (lf 4764852231)) (node (lf 7315234853) (lf 9372080988917983051816) (lf 7315234853) (lf 7315234853)) (node (lf 44535523155985) (lf 1044909887320686600) (lf 44535523155985) (lf 44535523155985)) (lf 140204310323383)) (node (node (lf 112711552868493) (lf 9150395787665754980368) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322458773) (lf 698139315498287116) (lf 134702322458773) (lf 134702322458773)) (node (lf 1663131) (lf 9076843001849941131286) (lf 1663131) (lf 1663131)) (lf 2040001)) (node (node (lf 10182981046450943836164) (lf 105564659515436) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4362575917) (lf 1062934734277804054) (lf 4362575917) (lf 4362575917)) (node (lf 1908841) (lf 1071965570347958342) (lf 1908841) (lf 1908841)) (lf 3408193)) (node (node (lf 1581201) (lf 136353804124246) (lf 1581201) (lf 1581201)) (node (lf 1646665) (lf 1130533262130511942) (lf 1646665) (lf 1646665)) (lf 893033) (lf 3473789))) (node (node (node (lf 9740205138888510980100) (lf 94567664025616) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 7822284277342989189172) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 76971720179724) (lf 48933972369477) (lf 48933972369477)) (lf 66528306077785)) (node (node (lf 43432789794823) (lf 9150539902853831098384) (lf 43432789794823) (lf 43432789794823)) (node (lf 135802102669463) (lf 1130533258238197772) (lf 135802102669463) (lf 135802102669463)) (node (lf 827459) (lf 9076689887159191650340) (lf 827459) (lf 827459)) (lf 3547567)) (node (node (lf 30238650327047) (lf 136351119769646) (lf 30238650327047) (lf 30238650327047)) (node (lf 4362592311) (lf 137999715860516) (lf 4362592311) (lf 4362592311)) (node (lf 1117020815994978472) (lf 1099005860212703312) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3375437)) (node (node (lf 1026919682631073957) (lf 9297933718055750565916) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 57729259970569) (lf 138005084799056) (lf 57729259970569) (lf 57729259970569)) (lf 68727597867093) (lf 1135014318145765392)))) (node (node (node (node (lf 1597573) (lf 14362001475) (lf 1597573) (lf 1597573)) (node (lf 57728185999397) (lf 7084333443002902364200) (lf 57728185999397) (lf 57728185999397)) (node (lf 42336231399437) (lf 1099008061853302892) (lf 42336231399437) (lf 42336231399437)) (lf 9298276040563618513108)) (node (node (lf 5033287691) (lf 6715326490739862650896) (lf 5033287691) (lf 5033287691)) (node (lf 335889) (lf 1130480481410842632) (lf 335889) (lf 335889)) (node (lf 65426781003847) (lf 78071231807502) (lf 65426781003847) (lf 65426781003847)) (lf 2089211)) (node (node (lf 1140973577) (lf 94568603549726) (lf 1140973577) (lf 1140973577)) (node (lf 101717107974313) (lf 1071941932995690510) (lf 101717107974313) (lf 101717107974313)) (node (lf 7315693605) (lf 1044936275599687736) (lf 7315693605) (lf 7315693605)) (lf 3490077)) (node (node (lf 1269787) (lf 139650191573046) (lf 1269787) (lf 1269787)) (node (lf 1581241) (lf 1130533261190987832) (lf 1581241) (lf 1581241)) (lf 139104127393965) (lf 3162467))) (node (node (node (lf 4630814725) (lf 810740296400142376) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962452104) (lf 9298059825442386935848) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 52232238784527) (lf 828737104132898824) (lf 52232238784527) (lf 52232238784527)) (lf 113039213253971785714155574)) (node (node (lf 42334217805837) (lf 7379472327789397770256) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568007182266614972436) (lf 1044920334828765192) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 66526426865737) (lf 7305739397988488773654) (lf 66526426865737) (lf 66526426865737)) (lf 14093884496544365527102)) (node (node (lf 12013707411) (lf 100066832859176) (lf 12013707411) (lf 12013707411)) (node (lf 1564851) (lf 1130533258775068692) (lf 1564851) (lf 1564851)) (node (lf 7449927751) (lf 1098987168514752580) (lf 7449927751) (lf 7449927751)) (lf 3244331)) (node (node (lf 10551960965571011592206) (lf 13690847308) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 56630687948871) (lf 138004682096708) (lf 56630687948871) (lf 56630687948871)) (lf 1144045712696983726) (lf 3211639))) (node (node (node (lf 1122439) (lf 1144024269602144328) (lf 1122439) (lf 1122439)) (node (lf 95119232770189) (lf 864785691690139692) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448785) (lf 6051198665889813790732) (lf 5436448785) (lf 5436448785)) (lf 9372063017957968363702)) (node (node (lf 112711552966797) (lf 864770298527350800) (lf 112711552966797) (lf 112711552966797)) (node (lf 9002839869819446395028) (lf 1130493675819008012) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6241820701) (lf 8560118002699601379364) (lf 6241820701) (lf 6241820701)) (lf 3195139)) (node (node (lf 117108525670533) (lf 117659287601196) (lf 117108525670533) (lf 117108525670533)) (node (lf 8389107765) (lf 1130504672546062372) (lf 8389107765) (lf 8389107765)) (node (lf 108807751456828358694338600) (lf 1098987168514900038) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178821)) (node (node (lf 417827) (lf 139654620758136) (lf 417827) (lf 417827)) (node (lf 40136939708425) (lf 1130537660177088582) (lf 40136939708425) (lf 40136939708425)) (lf 1990771) (lf 3383707))) (node (node (node (lf 9740205152083120300036) (lf 105562780467216) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 16040452267) (lf 900819986267308086) (lf 16040452267) (lf 16040452267)) (node (lf 64327403610181) (lf 9076861010750892507148) (lf 64327403610181) (lf 64327403610181)) (lf 16712130805)) (node (node (lf 81605370723245044590043146) (lf 86871887822876) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 16577454263) (lf 1130537656284774412) (lf 16577454263) (lf 16577454263)) (node (lf 1892581) (lf 1071946878650286116) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 10256777031044682629126) (lf 105565196386356) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4228309023) (lf 1130533259848810532) (lf 4228309023) (lf 4228309023)) (node (lf 15906726059) (lf 1099009158747635792) (lf 15906726059) (lf 15906726059)) (lf 3424597)) (node (node (lf 11745435783) (lf 9150548916650155622428) (lf 11745435783) (lf 11745435783)) (node (lf 57730333745161) (lf 127553751547992) (lf 57730333745161) (lf 57730333745161)) (lf 68727329169461) (lf 13087604776)))) (node (node (node (node (lf 1204363) (lf 16912449571) (lf 1204363) (lf 1204363)) (node (lf 7046766601) (lf 9150395800859894513704) (lf 7046766601) (lf 7046766601)) (node (lf 59928551661581) (lf 1099009161364930670) (lf 59928551661581) (lf 59928551661581)) (lf 9298262528114529304756)) (node (node (lf 11476787339) (lf 9297870661063897497616) (lf 11476787339) (lf 11476787339)) (node (lf 12148170899) (lf 738675560167014408) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 9076861011850404134926) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 14020088513050675347548)) (node (node (lf 44531361882121) (lf 105563719991326) (lf 44531361882121) (lf 44531361882121)) (node (lf 136901614297257) (lf 738675560972320788) (lf 136901614297257) (lf 136901614297257)) (node (lf 15906709733) (lf 1107986671322398776) (lf 15906709733) (lf 15906709733)) (lf 3440927)) (node (node (lf 1302683) (lf 116561118134336) (lf 1302683) (lf 1302683)) (node (lf 680003) (lf 1130538758749208632) (lf 680003) (lf 680003)) (lf 1135037413930401964) (lf 3178857))) (node (node (node (lf 10000375941) (lf 107213658636328) (lf 10000375941) (lf 10000375941)) (node (lf 15772000427) (lf 9298077839840896450600) (lf 15772000427) (lf 15772000427)) (node (lf 61028197523471) (lf 74772696825864) (lf 61028197523471) (lf 61028197523471)) (lf 140204444672183)) (node (node (lf 95117487743115) (lf 6715398548333900709904) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702322573477) (lf 1071941932593037320) (lf 134702322573477) (lf 134702322573477)) (node (lf 778333) (lf 891795194960723990) (lf 778333) (lf 778333)) (lf 1148555360443678910)) (node (node (lf 14161436819) (lf 11274928168) (lf 14161436819) (lf 14161436819)) (node (lf 1466539) (lf 738675561106538518) (lf 1466539) (lf 1466539)) (node (lf 15638257863) (lf 134148203872324) (lf 15638257863) (lf 15638257863)) (lf 3178809)) (node (node (lf 855771350710796430) (lf 138552156323916) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 98531217821732469624815622) (lf 138005219033156) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1144045712696983726) (lf 3342711))) (node (node (node (lf 13355835527) (lf 117660831105102) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 1135001672419491884) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 7305649320498383061004) (lf 14430150867) (lf 14430150867)) (lf 9372058511608756486326)) (node (node (lf 7527046286980976582794) (lf 9150485859658302554128) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65424767508531) (lf 137998105083916) (lf 65424767508531) (lf 65424767508531)) (node (lf 6376054863) (lf 1044925280483311652) (lf 6376054863) (lf 6376054863)) (lf 3285391)) (node (node (lf 954848892909928580) (lf 98967723868206) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559221) (lf 891802896575283236) (lf 12953559221) (lf 12953559221)) (node (lf 136904835899593) (lf 9076897071433748742214) (lf 136904835899593) (lf 136904835899593)) (lf 3293509)) (node (node (lf 88255274378863047984037892) (lf 6715371533333206204444) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745223) (lf 16845045840) (lf 57730333745223) (lf 57730333745223)) (lf 16577880275) (lf 3506559))) (node (node (node (lf 92918464454789) (lf 116557896908816) (lf 92918464454789) (lf 92918464454789)) (node (lf 1071961176664260750) (lf 9298276011418640646208) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632900) (lf 6789140487533087719438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16712130745)) (node (node (lf 96217938911371) (lf 98966515908636) (lf 96217938911371) (lf 96217938911371)) (node (lf 35737953558581) (lf 698140415144149006) (lf 35737953558581) (lf 35737953558581)) (node (lf 1925351) (lf 1107975676206186532) (lf 1925351) (lf 1925351)) (lf 3244301)) (node (node (lf 100615985488019) (lf 117659824472116) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341855) (lf 1107975678689460260) (lf 8523341855) (lf 8523341855)) (node (lf 8389501035) (lf 1108019656671527000) (lf 8389501035) (lf 8389501035)) (lf 3211609)) (node (node (lf 15503532167) (lf 7895963155152276619294) (lf 15503532167) (lf 15503532167)) (node (lf 127556839325832) (lf 130852286480472) (lf 127556839325832) (lf 127556839325832)) (lf 136905641320661) (lf 11677491246))))))
set_option maxRecDepth 524288 in
private def p24080 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3abe0fa8ead851225ba755c39b077e123c32c86b91d413aa60158cda9caf14ec2dc48df99c6012c67888df1d4e33542a0822d04120bb472b4ea78cc2012c1cd866d0ce601d467d8cf90df214f429085db0e961db474f82f91966124c1df853719ee1ae42b481f50b753a7e1cd865b1cce123c67b8537077d395e67d8e571d45237e67a8ce3009633c403a86f90e961db47518cfb0f0a150446f8c851d3e32cc17c820b04fa3a862e28cf691bf338c0258cf100ea1be43a5876d1d4633ec37987c50eb20e6c03380e51d4232cc46f812d19b600ac1d8847908da328c752c1ad007e038a751c39b0a7212441df48df87fa19f446f4ea199c6012c67880750df21d2c3c28e9f892612ea286c50d0aad3a762ab83bd1c761e7a74dc6a91d33166c28286169d2f0e6428c847707613a4e08b8c85037a3a4a74ac1af0c353a4e08781171cbe3212748c8eb0b4e23d2747c0651be53a3622f84ac9d1711e41d84e89809205ec00280729d0f00fc731c1ad1cc53a1624989ae9d0714e424c83be9d0339d402587a51cff01cc73ec7930ded39ee2a480590795037601c812501b900ce0e980329cf3185c15085a09cef1ee43824a55802a00440c6467b8bb619ec32d43c587420f12529c7a90e190b6e02f83c885af0b6c19782d68ef701943bd4195832a29cc1ad8a52832b0d4c1a6834f14a906460ca801b03211886185862086030c0418589868c43260418789768c3704d40ae45a18c4213ec30d459f8b4213e42cf4a7d8be217cc53e4e758a66155a739c09901b139c62ed86189a3b0e141c4820a9a33247c48d82ff1239326668e8d1919323582737c135031d095622982549a33347468b4c998ce635ba2e0cd171a36170468c425581d616ac64c41df83a600bc12a81de9a3b34746b386711a29347633a866f1a3939b62ed8e6681bb026406e465d8bb6187232cc6590a021972735c54b041539a61c08dea9ccf150c35c86569ccb195c32a82f90955398e04c80da9cc3068c0ce80da9cbf02640824e5d8576057272dc23d004139661de8e579c9601d2726c04b1c990ef61cd83bc9cab0a741a44e5386660d1413148f18a8e1422468c22b0a8e015c10348cd91e223442f788cc91e317c42f988f09ca301c4394c7291c9f1f1437947398f721ce2726c39b077a01c4725c7631c931f0c3784e4797360abc59d4e4586c2374a3e6c47f0f831f343bbc7c10eed390e28486990bbe1342720c53b0ad138fe1a883929c7b0e641d74e3b8f861d8a71cc4cf08511b9e37387609c6f074c0ef46a18d1a1a8271ac88110ea05c44354e338a76159a2eec6990bb938c61cc851107ce0eba717c6ff0e5517762ee84d080670abc289803303c138b628883eb0aad038e09a815e81bf037c00980e29c57066c1bd80f10375180e30786030a111ace34786270d6508c61ad85890d4905860b0801502cd023e01e8529058e08c40f9408d811e004404646d9801e1b6436b4e298af2104a713c0631c4d375600580011ba9389e1d084a70a920f32712c38b0d7d37fe29182290ad51ed6175822d04111d0603b84b91bfe1bd239fc51303bd1b7e2a082088dab1cfc3a086d50dbe1ed43d18e238c6a13b42ab4e218a4215a270fc1bd031e007c0824e1d854a0d2270dc60d0d15386636f87810971385e09a81928d7f1a5c35f4e158f521d02709c45f09a1384623684b89ba708ec13147b3801200046e946e38dc61eca58ccb19162e1342707ce0b0f4138363c9875e9ba705446e984b89c171f143944e098db20f343bf848f0971381e17f89349c0b14fc6fd4e03826e0d226cdc1bd1b351cbe373872e9c03068c0514dd5897237541d84dff8f521e026fec0a102090f1e1d083c69bf70e841e44df3874237ca6fcc5a304fd110e2218df78dd61c8234fc68d0d3d366e082801f03191dd66cd87749beb15cc2da4df38a9a0f226f8c54b041104ee09d818c9bdf04d40c64157923e070c481415382ae054c0104ded83ca098a6f5c23b04fd37a61d083cc9bcf07240e688f69bcb0e842a683cc9bc715341054de18eb61bfe3dc86fe8ee71f5c3b947098f521c226e9cdd30e0d377e3e287588ef7153410446eb8dd61dd2374c6e90ef537763af87930e59376e1b08db69bb315942024dd7897237563ac8dd38f8a1dfa6e8c23b1b59373e3ac87c50f4137360cf81a30209372e2f883570d4537262b9859a9b8f150c6e186569b8b14f42b3456f847616540f382648907120c268456d8ada13dc2b74dc38a0214142da4dc189ee13e42da4dbf8dda1f426dec0a50afa36da3d6c6eb0f5936961ac8da49b771f543e34db98d1e13942d386b29b6f08ec1344db5881e13426d9c69506d6165c35745bd8d1a16f26d8cd9d072536be3a787138f961c4a399c6d50e6608e26d6c1e306c6098a6d5c3a3074a13426d4c2b91b41369e0a185e70911369626e85850d49368e14e8da184760d8c1a44d9f833213740d44d9d8f921d3a3a9c30d12f116f626e86a28b7716ec27f85bc821703a46c841098212006408546ef8dde1d4a3cbc6d50f2e13d26cdc7af0fb936661c583810da1365e22f84888f931f2c3e44d9580a604126c8c68f1b21364e3a6871b8fae1c6a6c8c4e70336169c1bf86b70376363e3ef87238f2a1c8a3eac7d70fa9363605282689b170d8c13247178faa1f5c3a646ed8dda1c5a6c4c40d084d) (q (ReplayFast.packedGroup 6 0x86c08b811d19aa321463085410f6a082465982ed02fa33ea39dcea900e505d6087806919c6045c642811d02ea3182130c04b1d461244336876b0ec61e4c3e187bd0de218d403982dd05c6009c6598ca3037a37ba0bac09900963aa403986f90de21d2c3e1876d0e16150439d8cfb020a041c0da8d1d037a09d4659826105ba07d40ba812f0262328c01f87f70041098627784eb077e123c2858b6b16ce196c28285e11d560d2467a86ab04c2166a3d8c11d1d263182034c0690def047463046e38592058231cc3fd0ad90ebe098817a80d31504371820d04120b74034810f0436045c66a8c850f6a0bb404c8cb319f605f467183a119e20ebc24a87570f861c2c0bd812f026218e4010417d8a82083410482dd0e7612643b487a90e1a05f40da8e5e8dc7043c3718049008e04746598c850dee31823d5c1ad03a11b8e75486e28ebf06f40824749822e32121d7c3af19e11d0e28180208e83012c039473b87363a0c65986f7837a397a373c6f300e51b8e3718cf0875f0ebc66d46e380e6336c37c86e7075d18e601f8ca2875f00ac1cc811d18c20ebc1d8841508f2328c2d2c03f021e045c7318c84849306b401f80da813733cc04d82490b4a0924106850b0c6315042b442498492336c341851919f1128e2da86390a110b7e0258ea28493142c12482df19e214fc251839119aa000437b87930e861be43a587bf19f619b45b58b670ad2336c28c8cf90c620b746f1802b074201d423686e30e8118c627684eb0c620c4c358838f0d5b1aa436844a380021bcc3e287590a16092416f8cf10a7e0e845b58b6719b600ac28c8cf90bb614242ba85770d5a0bcc75082f789461342179c2f305ee0d22356c50b09de1ab430c861706c611b42cf841507590b7e2a0850b00ce0b7a39accf90a32336a124ccf50a2a336a04dccf30492169404d40058a720012371c48f0799026e04d85410977147c106856883631b8c3af409b897606c467d820d19b633c429f83a119ea0824103821b05ba0e0c66a87b505ce32cc24a809a8baf1bcc03741b18a7e08342eb8208813701245b58b67073200ac03786f30de21f143e187590e163a5c1d783b102f633e420f846d08f204bc6308ca3007e0b240108165013606c41a445d785da175a32ece4f00dd175e10d8cd48b4b086c2d244bb99c6086c66a820d09750016025839b092600141df44bb80960e6c2a087b5041232cc16e82ed19f63a0c24c80058ec61da43e187a90de21c34037800502f5096e5b58b67075e105420f8c61007e06b40b3815f1b46007c070424999e612ec12d82488b4b1a2466a425b99e2096c00086f30f8a1d6466d802b07320ec423b868319f1096e29f825b19aa0e4628f8eb484b733c400086f30f8a1d641c88cfb0cda14fc28f8b6b16ce169416e8de30412336c1cc802b1d2e0ec467c846d00e901de2b9859c80eb3a7c74d86a904c2096c73c8d990691000603a800100ed169637986f70f8a1e4c3ac874306220aac2d2839919b5169666d802b1d2e0ec467c846d0d5216821c8c53f07223354116849785da08221c8ccf107220004024807719661bcc25382f90f8a1d64750439199e2147c03a86f30df21f143a587590f0a0e4424b8ea1091e12e42368cdb00563a5c46f8cf8892f33c403a86f70f261d0c37987c50eb20b7418882ab19b60e6432e43918a3e19cc67c88df08da336c1cc802b07610b862b985b8849333cc1248ce3009633c403a86f90e961db47518636849333cc2a084bb0a3e092475a8cd485bf0ff42b3424999e6150425d8e6719c6012c1cd851f0afa2da45b28ea900e21bcc37c86f70f8a1d2c3c987590e6a1ec43b6873b1d5e0b74105826f19b60ec41d7846d082a134c2eb8cfb0a720b7c1708e4d077e102426f8497098a1e243c787870f961e543eb87ab0e921dbc211824905360e442ea832b0b4a0754049823884930944124832a9d3f3a6c354823b1b5a16822ebc26f05ba237c67c85d71d3d17e6123859c8baf14142eb859d0b32091c34e829b05fe17e2757cce300963aa403886f70f261d0c73389930a82147c1898eaf0ad1399e6718e6719aa198428f85411d6b08b42b44e679d4e33c246fc5db0d52185a25dccf30976237a31bc67d19f512ee678853f09763354116820905da33ec31b8689128518de116853f0cc21994319ce2119f112ee67a86371cce12ec6598cf119b600ac03b86f30f8a1d641cc83b1075e11b423c841f19463a9463044bb8c6e33c402480750de61be43e2874b0eb21e1431982e319f619f4750848f09753ace12183489d4314fc32d85db1d71399e67a8cf10cc219b43398cfb19f2176c7338ea08c6f33c41d082dd1d6618dc65982f105ea336c0158eb500ee393e72787589d6b2dac5b3839900560ec41d7847900ee11b420f8ca30dee318409a8793007e1d0c010831101360aac1a481b102c918de16e863399e2012403a86f30df21bdc37887c50e961e4c3e187590f0a1d0c385831105563ad475d8cfb092a12ea278c63709e218ca75dc6791d7333e466d8eb780563a5a75ac04919e2336c1cc802b07620ebc32e846d08f2107c67d8ca318c2125401f817b025e06b40b2465d80560ec474b846d19f2148432e4eb399e214fc1d0866d0ce633ec67c85210bb6142467d853f16d62d9c6f484a309a215e475048df91be33ca758c5410f69) (ReplayFast.packedGroup 6 0x338c03a80570456125c67d8cf107be124433488de8f6b338c6788ca319aa30b43da4c61806a38b46e787b0985b000c33a83df0922237e75187630f861df425c847919b5207617c8df08e0f01540948e1e85870b0c0d7816702ba11b409787068f7f0bb42a5820482cf0b0c0d781668f630e642888e8a8f4f00ac0394785873633ca39dc5dd09a204f423546f98a621be21d8c39907611b7e35c865482230444038450d8a4a237a03acc2d0006087c67886df091e20746718c6100ea143237cc7a70f7e388a286c00307ee1dec5b282dd1c8a32cc3a586f90e1e3a2203acc61185a33c436f848f103a338c2868cb3094e000c67d86690a622074671806505d6378c1fb821f00ea1d2c37c87b1000101d60018b6b16ce1e143d380748a1b000c1fb821f00921cec247881d19c6019400183f7043e2dac5b386f90e961e143d38e451bc6398c67d85310cd201d62ab850d0972142c2878cf508da01d2731c48f103a3926671876d8a9a1db2722c7bf0f4e000c16e82ed19f614c43348e22903b000c1fb839b0a66012c40e4dd7835a05726ccce2d19b51b7e3a286de8d0b009c039407599f21a1403a4c618006153c2028cf1185a000c2a78c608dbf30b46788ce30096000c1fb86df1d461ed2679c493077d31861fb821f046e24ea5b4c5450e092d96175877a935b017c6f444978a96125a40ec6df077d1ed667d854b0edb000c2e785c919ea33dc3a4c5730d7216d2380ce490e011d160328de48e6b373c73a470b8ae61aa42cc47058b9233da36fc00307c6087c3b187c30de21cea31cc53f07930e841e44177822e01b2001ccf302ee14fc1d08003079e18e21e4c3cf079118e603283c88c6f0e3c0e8417782ee338a2fdc51908fa17ea192c7c30e0105de0bb8cf0857700ec04541fb81120716009875e82ef000c1e98cda80d31f5c3a2832a800701a4032800281471584284400380d2015c679800300d100162ed8654800730b4051868900c232cc678805d190a028c116854119c6011408b849316d62d9c0e281770006328c0028325064e081415d82c3070209bc1a4827719ee10fc2d286d6800b0b74176800519f507161cd8b6b16ce01bc37c874b0eda3a0c36b8cfb19ee0bb41928327040a0d7c1c0827706920aec1508ca30cb6123c0bbc027026205dc03740a380ae3354616806100ba32cc64281c5022e338c6788c2d014618da0e2cc2d00ba321408b8c2d1d52338c6168cf100c232cc249805d190a3354022806f02ee18e40308cb3041a07ec0fb8ea713263ab4441816b1346071449540778a3e01da36bc537087e0ef20bbc6f10f861c2c37c874b0eda1bcc3e286d707360efc0bb83bb09e603b4007425b8a0a16e2051c2e3000901a66798069185a088c051414f87321cf2099c03b0111028e0518069185a33cc0a78eb100d230b467980a3029e1a24099414f99c6043c66a814f196608bc043803b19e2336c36f8ca2829f0e6c0878051045e021c12d803b19e2336c6518493029e198438646df8736150410482dd05f233ec29c84910cda1cf212dc2dd0dbd053e386809b0a16053a051c069185a33cc0518223874214fc1fc83c8814701a46168cf30146338c11187350aca1564678825b19b513b601d808684b719841cd820905ba0be467d853909221cf4651803b010e081c13782f502fa04a46308c850062013c0488ea30eca1dac3b187670f8a1e4c3e187b90eb21ef43be870509e218d425c80f50d6213b4236843f04b633dc6fa8cf48e7b11e401a84b90efe1e0c3e287930eb21ef41d884ed0c691cd61118cf119c608bc2a0820901160be401d8cfb19b6328c2488479135a26bc15bc45f090d088e6718cb3056e33c424985590aca08241038223128205f414a828d134239144ab473186c2098a386c13108f21c1e0bd84b90e1e1d2c3c242b79966338c1178541041233c474282238c8a12ba051ccf300d230b40518eb119e601a461680a30267338c6788cb3092601446798069185a08d417e839b0a82082416e82ed19f612bc7418941139e1da411186650f521cc467c870d0f5e05ec39e813302620adc65182c912fd1bde1de85a581ea0e4673b8766829f19b42d28cfa814733540a78391196608bc051856c8c6713e42dc45a58a7a15a2051ccf119c62d9c2a08209040e0be467d866d0922220c04089cf103a060c01080fb0482028c277c4c709510e46117814f19c633c4249854119aa33c46308cdb00620e442b4852119f211dc6eb8e96872319cc3194261883e094c4a9414f829e08340bec0390256021a0bac039025602220a7c22f025621b204dc03508f204c41d8817b0eae1f0c385406999e6026c034814f02ea1a1c39a4175829e05d4034853f19b614541c88cf4829f1bdc66a821b029e01a427684eb02fa1984754804900e61be43a587bf04c233ec1718635092a33c2130c6f30f8a1d6475d8cf0829f086c37b814f02fb3a4c659414f80d233c475484ed09d6012403986f30df21f143a587590e0e1efc0a78cfb0cda12541718634829f05d4754853f074201a428584ef021e336c28a851919ea33e42ed850902fa328c23c8131075a053c0a88415034a0aac06f858d0c3105f608b8c85021e00fc0d685a50b1e39ca0bac1750d12335410d8cd519e2338c03484ed09d605f467d82610e9105f633e817599c605d4106804b021e))) (q (ReplayFast.packedGroup 6 0x1f1638389aa801f3854007467b8cf603d2383c7070005001629e8679000919ee73b867a8f87121c26384288f3b124c54147818926125467747078f0201643b6879d19ba0f9c67e44c58e0e13123decc590926318a3ddc439086a33aa3dcc059078d1ed62078e008f5f2d7c5b184d08f5310d402781fb0a82081c13780f90e0639dc6ef8767077a13ac29c8ce118ce1e8e20d8e3c8f2b1c0c73b8ddf0ece38f43c7c4eb0779063e3c7808d0f2a005402a81c7031d15ae28f856a8f1f08bc3c780028f3b0fc41f28cde8f3710d44d547998a660ef23cac0030f1e0154117808a8f1b10e4675853b0f1a147c2b985b50d8a159a3c9c41b1c611e3e3c78055078e26ac3b884350f23174c644478d8f1a317a3c7c78f07b60f4466f478f80aa0f1c67383e719b11e3604d8ce904a625423c5cdc30a851e2621a843319151e1e2a382068f031e0467283d119b91e061f283d919b11dc62e98ce68e131c24007476d8a7e0b3239dcdab0e751d662a58e648eab014c6fd474b87c63a023a3c05b1b351cfe1cd8e828c430e3c310473d826e397239bc1d30e7d08c634682308d67138435941579bce055a0d4c199035106ee0cd81ba8d4f1a3435341dd83a607720edc1d303b507860e981e0835706640d541a78332069a1d6c399075906e60cd81b8836f066c0db43bf87360efa35ac68f0d691c963468da48e331a346e546a38d1a1a8a1ddc39b07751a9634686a48d6f1a3c35b470f87d633da286c6770a191c1e3aa87248e0b1d5438c46d38f2a1b4a2bdc74b0af516f63c985bc8dfb1ebc3b846af8f961aba195c7cb06551b563eb86d48df31ea43dd42398f7208e2372c7c50df917963e185e489eb1e7427a46e18f3613d236ec79909e913163c884c48db71e2c26246d78f1a131236ac78709891b4e3c784c48d5f1e24262432b8e8e0caa11cc7370471003e36e800e8cf71b6c00745e58da6003a2dec6e1001d15ee372800e89731aa42928e9888d714142cd44138a8a0f121e6c04f0dad0f2e02a817c85bf0f8416f42db87420b6a0efc51703bd0f261d18e28875f139c7154033842e00ca18ec5411bfd05060d0814085df1a642f242e98746104a0d9c19d03650b9e34d857a859b0e841e542c3874a11aa0dfc19f037d09d634a86ae84db0d742de41fb80c220720e2c0611d6100260328de28007000c671831d009e321403a81290006338c18e8075001201540fd804f190a071404341fb8006338c18e804f190a01d4004805504da07ec0428d9b031207d408441fb80ea000c671831d009e321409480750006338c18e804f190a002402a81fa84db01d40018ce3063a013c64287070011099e22f84a882f30b3474a4167864a1d5a001c0030f79002e1f58c60800701d40048cf102ce099c66a8179026a00ec2a6800b0006336c28883cf0742015471383cd19f6123c298826d0aae1b543d183110f520aac3c08e1102c509b603a800904ce335410e800284cf08ac5b2417980ea33c40b3854d0006336c1e783a100120154651847919ee38243ac41678012000c33a86690cde335467d8cf9094e1524177867a8017000c03a8cdb0a2233c41e783a1001201545b38b6b05ba15343bd8de3041a08ac0418cd511be389c1e68cfb091e14c42ab8c610f46328c3d481351bde1e040108d1d09720904236847701c6058c67c81af05820d22004c07500ae32cc0b3805119c615346fd80030016335403a8cb302ce0134642805119c6153410e83a10012015c1e78cf119b619d42888267079a123c6ea846d08f2328c01d826d010a09d467d85310daa1be4188874b05561c3c0b18179003e2da213accb300a23922136c54d0742015c3bd82071286021c1c1864501f60bec151802084cf32cc0b3805119c6002c66a82e30eda33ea0b3c00b00ea015c18e83af0a9a0f2204dc267066209b2005ccf1000632cc04d804d190a01d4115805700a2338c2a6820716d62d9c3bd82e705d209d41a482dd00161d8c67d84950cd237ec1e782c319b6328c2888dd5007611b40b342c3800619a429883cf0e7a336a04dc07504560c743bd82dd0ec633ec6598495000619a45b38b6b01360f3c66d870d194600ec16187b50e092da60da81048f630fac3d847bd80ea01646fd8b690005026e18e87bd00ea016400182bb1946336c1cc851107d6026a3dec3a100ea123c24a8e7b19f51e0e02c8dfa875f000c66a821d19e232cc33a80751b3214c424a82e30daa1be4188874b05561c3c1d7817b194604bc01d816308da12e43c087830f521e4c3d187bd1c45368e04880f49b3333ec3b6831c99ef00d43d84cf38a8a37ea46fc0030cea33c2468c3831b451ed6115805711a2151c13b827b11bd1dae1558162863b01d4001831d19e219d43348cd519f61d8e02b822b092d0c76001854f19c633c41ef831d07f626c218ec07500ae000c6718cf107be1ed401d876b0456125c0438cfb09223a8c3b187c30efa12e42368cf3095e01d4115894100ae000c14a85c9134233dc18e8cf58a8e0822679c2eb01c607046f7476b99c633c43da8cd519e632cc001853307360f7c249876b077d33ce66a8cf119c604d4679876b8ed61e4c3d280030a6608746cc4cf380ea015c00183df0a660e6c1df8ea3091e33ec17c8192985b103c21548df84120b9c1a446df850e25ba2a1c5430dbd1ed63da8ca30006) (q (ReplayFast.packedGroup 6 0x10de114843696c310c462880230052009c6828cad046708cc2918b5d858a07ca582c02b1a91294e4748d870f530ac43d448e98a421a0c2b347d79b0a172c6ba47cb886201b462847bd9cfa01b23ddc0631c091ede28e8e3c8f53146c0f047a38a3a1e8a08fc537004a047c2198e4c85cf1034173479b879e11ba3cac43118a235243c9c3ed1af91e4603084368f1f1534103478b8f0a0ef23c4c047079a1e16725806e8f0304ac04647718bca1dae37d80bc8ed3106c49e475d805e093471b475b806a0abc0f0473b8a5207ca39ac03707aa07847078e74886310c425e408b807a022a398c3631b6d10c611184308c6b033c21744318c6a341411384310c6a3414386c03d00ae022a37cc52303e110c6218808500f618d4682803d183a306c21b83fa8c6b352401b851d0862043c6be81290256327c6ba8c7707ca093420d80910f1d16966a481d918ee026c217824d0836254a2a7c0370a3a1bdc15784f18ec21cbc0f044319afa10c42788d5d0a9e18d468285a5004600ec01c8d49195a31dc1e98479049a11ba2d2cd7d086213c46ae86350b491aae28e8d488b4b16943558d828def11e41d846ab80aa08bc04345a59a0a153c29983df0a2616943558d2d0cea155c3d08ddf1c1600cc6568135038235222d2c023007600e46a48cad18ee11e412685a48d5708ac4c84635886200f411389908a9f08342a78d05007a26422a7c213041e360c0e28d2c89e310c402a8d7d0a9e008c01e803b007235246828cad18ee11e412684f1049a16947028d828b4b084c1f5846e89e30f3c1fc846f0426360a218c43118ee00e42788d5d0a9f01641058d8307f20222278c4f11afa0ecc2578cd10926327c6ba8435023623a2278c43118ee00e40298087045e12f61058d8288eb00e4044446f8a3a38dc6ee83b08863029421881211ae910de2a085230412081c0f988d103e110c66a48d75085e106c43d422380b2088a1c8ce190ed1094601e80868417174c6ba41c1806e0ec40f0846d0ed506be35c878a831f00d45b3417b8a221cd43c9417984fa151c105416784fa1e1a0a7c38505f503de32f84690bc2050205dc5330f421e7c6ef8e3b1c62113c1de400d81ee043c0068057000602ec04380390242314a07cc0510f0903de0068c85190603dc63d8c870926000c3cd87891282015c2a3820704ee05f4146829512ae1cc44d040f7801a32146418b051606015c0c783cf017607ec0be8c8f18a614e4643849101ee15040e282070412320463f82dd07060bc4018866d110202040b38c8d029e31e407c81790e75053e336814e82cf176474b86350df21d7207bc00d0f22000a05dc00d0f36000a006c00302361dc4117805702fa1504103826f031e0fe41e78003017610d402780f702ce00346318091083600c43ca400d80ae08bc2a0820704de05f421a8167009e082416e81af0f7a31641dd87670ed239dc52980f5001a05ea0d7c04f086a024401880f50fae39dc24987670775059e0278c6519460e441dd40f78176013c00184350ee208bc02b817d0a82081c137818f079e07140fd80f718c633fc04885390ded03de0278435035e059c73781b501ee1ea473b80310ece3a8c6334167809e10d40b38c5b18ae322c25e4167809e10d4048803101ea059c73b84790ece3a8c65241af809e317467080910b4a3a8a07cc057007613b409a8e6f033e070413f861b06620d1c12082d300420e8c07c40bb8ee208bc02b817d0a82082416e8207031e0fe42a783cf00062dac5ae8b6119b2317c048841b0062328421884370f7609dc5b48ce90ae61dfc2da86610d6218fc67781af196201343c0870d09e21edc6ef86e5075a02f405d847508de09443e581a8835f147c117805702fa317c5b18b5f0a82081c104838305e20d243ad81af00761aac30d4ca187f23364117805702fa317c0188003083602442a78b6b0a82081c13783cf195e09dc5b48ce90ae61dfc6508cb1009a059c23b868319d9328628f822f00ae05f41fc8c5f19b22d8c5af854f16d61504103820907060f3c00182f1069221f4040875b026a06bc0ae86ab8d5623442cd475b8062106c6508479075a1d6c37f86ab017a091c2cd4caf8006172c6754c6599ba124c65741678122106c0b347718006046c3b8804f000610d402b818f079e1f1467e8cdb010a04ac632809119be34042a38207041209bc07a8e770ece0eec75184931a060be465a4cdf809e0f3413885a499b71dc40018cd5886a21f2659c54b040d1dc60018c850ee1328e6578c5d009a368a39dc2770691120e121850881f3120c39d40f781f2001c07b47bb9bca1eea645c6610ce619b47108d06918709c44614c898a66144474e4c8580ae3792630c87f0966220a5b5cce507f233f25b4c515012200c4129878f817a378471e477f8a761df628f8568897b00d423c84bd0efe1df46ef8e3b0f1e0ec25b3c479075926be34184b89323015404348df80aa39ba40ec5451bd11f2e36a87108f131e244e247c58ba6000a3c6c1ad02c11c1e17184951321063e0c7870700ae0f1c3c68c7b19061f2c4d7479b845e1e423c6c057078e1c1c001879b045e022c01c87c5086a1e320b3c0f502ce0eb23ebccb1195e316421a804f0122106c3cac79501e91e6e3838057078e000c3cd87708a1f143c33885568f2700c43c947cb8926321a28cc5190761) (ReplayFast.packedGroup 6 0x373e587851b17811a16130884706660d1413483411bc20bf46f18dcf0086148c3d8868505a9378e13082291bc637c60d1819f1bcf09f40864de39bc20474129884700462c0c0488de30436008c0bb4de38de61b9405e841f16b137866f08229045a2d526f0c2610a7604741298333068a09a40b382091bc2148c3d88569063a0c641e78b0717022da620f8b689bc3059c0338333068a09a4267842b025a000c20e88b894ab0bac52a4dcf9b0a133c2158003083a254a130c333068a09a4267842d0b8a2ed41308af090971504103484786660d14134884b1b9e36944238de304a637826f1cc13045237562e48c04908f0ccc1a28269099e10b44234dcf86660d141348dd51b0a211e4238d9b1b9d37862e28af09b9f2bb46c38bb09b0b373c6c28aec9bab133c2164dcf849a094c5ba4da58342068c6d24dcb8ba22b926d2c1f109fa00826d1c3730725211e0d081a3108e00826cdcd9b083a106456e4d9b95ca107c5d24d9982523732425c333068a09a426781a10346151c01083a109fa141c216884b15da2ec45e680311b322dd40f8820d044a089c1148b951576301408e83ef009614cc28880711cfa1e942ab866b0b6a1ae460d4d99976209344238d8788362f92425c4cf085a366412788471b36361c267842d049e211c6cd8add006e0e84570851709fa151c1998583109609d434288e9041a08bc1e78e37152a1cb40258e7e9b37093c28b84fd0742151c199802f083e2e842e78bad0b06212c13a868511d2083411783cf154e012c3e54d9989fa36641298847083e2d640f882290b9e2eb26cccad503e208a46c3c5cf15d136161278ad49b07068c0cf800102ee043c0828aca872312441c88ea29afb0b1c0f74d7583ee07e46f44d5d816e06aa6a4c525090934b632281890959347634d857909a1341e0c08187004134161d184268c23181430885089a0710141fe853f1bd134061e083fa99ff131c25640af86b202bc0d54cfd8d1a33f21e4c3c909a133f666c86a48283119c0a04cfb8b5233e61bf84e90d6d32360a18c8c99ef13643524cf185921862161c5df058504de2f0813699df03946fc423189b208c2211c409084533b622e84b3093d32b62708cac99d7179c1364ce986ea1ad2658c4e51961339e1ab85f70d452c16271837f0c4e2c143bb40bf818e02fa672c23b071609fa671c4e706fe32c2670c1e305a133762d486b6817f02fc0104cdb853a0b5266cc6d30fa13346263842a884310242104cb580ba09fa658c5a70d6d32be3e486a2995b189c35a4ca584c6149c0f94ca386ba13742be86a49943078c64f86a904c9327e0f182d2991f117c2554c8d8bce0b52645c409088d321e02e8020990b033c1344c8380c637ba640c37f0d6a31ee6c781ba98f315241e24c778eea1102633c5af0d6d319635b8775088d317e19f826498a313542f786a28eef17bc136447f8eee11fa60ec62d0d692d861bc86290d692c166dd86b494a715243c1494185d213423fac5250c3214142cc47d7808607b23dec1690c460bea3d8c52303dd1e5603183c68f2714743ae473d841e10c22d2c87d10e203c44354177808e05da25ec75b0e520002218c0370f52377474b4313897a1cf4189822d1a590c4e3ca87b1160a1f5c3c985a5097a14ec189843118a201cc3798e0b14a51e4e05c805d1a9210c4628802b079e169418980b90f26341428e87cb18ee026409380b90f7a1f5a3e5c75d023a39423dec27d020d1ec66828793897a08a439e45a58fae12f429d873d017210c462880450092012c6688d5d045234146f4878d1aea02642d24137826e0aa20bcc05d02f11e46014811d1ca2314a3c6c17904fa0624086473d8fae059c05c46ab8a421a1629d86830ad1146e02f8cf28a33009c3428e4f0f610e5623e8518862702e43eb820d02cf01740b3425b8a02096a13dc02707da1bda13bc2af03b5082e73e8070817310c46288c9f008e1f5c08b820b1b0602e46968b6118ca361c13b8cad04f6341418e83cf00de35f43798ddf1d2e352213dc2110a360ad43de42778416360c05c8d2d086231441198d05042209dc6a44233808608ca13bc20b1b0602e46968b610862314464f8117008e09dc3968e7d0f2601c213bc7d70416360c05c8d2d18ca361c28d8b611c6e1d7463b803f0416360c05c8d2d045a1f5c60e8c1b05060a3c499893904f609dc0d683950e7a0d2205cc43118a2327c08b8047043602e468280290f961bcc6ef8e0b0d56352415582af0a3a32b43ae8c5f0f1a31da0e0c51d038102e62188c510436082c6c18c9f022e1f5c2a38047183a306c29182291c8219846a4839900561f2c37986f50dca38544a080610f220824020804305ba31dc65680910fea0c4c18886d9051e051405c49418416360c114843118a2086c64f8117183a306c436894100ca10dc020812c928335f46ae84af19a2124c4a04c658a4208b43438e4098c708a40f94c5f88623144015846d0f260ec2355c43118a2086c0148117008e01b43798e0b0d56078262ec20711a2082262cc06105d60822582c431160a31423dec1e10f7a1cb262bc0430a520b3c0f94c538a261d721e4c09d07910446012804702212dae08e80008c37105471e44f1807e06b4752861b08da0aac27883b096cf0b140ae4b638a22134a36bc51d0ded134e1d88e3d09a6117421186fd0dad)))) (q (q (ReplayFast.packedGroup 6 0xccc26589f504c61ebc02585d704361e143d145d7823e175a4fac165085a01bc428c3fd06391e8e26784cb0f5e2d54025822d038a125c59f873f16fd175e5bc8e3900ed02a65bc8b9904662ce2037c4cf034206740d18ae9156e2f845e480250dfe0f741cd804b0f4601bc1268b7108520ffc5d689f510a2214c054802100862cc42eb8ddf0db2051c1d6406f95d22adc5f08bc90dfe1e8c02583dd004a133c0d0819d03462b9c5b8842907fe2eb44fa8a5910a6008402181e9166229d40a6806f1c9e0eb2573c7a300960f7401281a3033e084408f807118121bcc372875d1bce2c423d1c41b175910b60b2842d17c21e8c2e58c088f4705942168ab70dfe2f8457481a303420e840108023000e133c2148bad08361db45b887a302ce04b443d47a38ae6149c0f2859c8edb0fa46298b1a885b001c1a283330a3e10b42b9876d0452098c71c859c8edb147c1d0857311e2133c1a084cb0ef61dfc31e842905de17f42cc4681845a1a02216c4cb085a08b45b28497095a340c3b6442d8c7233c42678429034606841d080210046001c26587a315b22b74573821b1b061bcc6ef8e9715ea1a0c354842d0fea2b1e0ad84868f4733c4003851f034606841d08021004615343d18ba517122f7410d8d830de6377c7058e9716362fb40018683158d1e8e67881a303420e8401087a30b962ed23d1c7a30b962ffa3d1c41b0046172c5cc821b1b061bcc6ef87a3031e2de40218b3899e32abc55fc5cb157d1a0628f8341099615cc3bf85090d0e1a041774cdf8b962e92629cddd0f45309610d8b90983f29545a54c13804a00ac56e47b18422086c5aa460786660d042a082290ad21ec46d282090c0e010c18c82d497b31a242b44b9d8052009456a46c18d8216d258dc2110f252b1e114856882cb059456383ef07ea2e92563caaf07ce2a9a561c5c91769211e2e48bfe8f1b17245e8416582ca174c5ee47418b922fa237fc123023a2b92337c091022610fc66f452f8426314a286c5d3155d05960b282cf8ba62e920b2c00702ca198433a866f0cd2143410f82ce8a1b132c5518ac3158e149428685db0d5233c424342cf800e0594334866f0cc200ac16785c90dfe1d042978bd48eab151c2a58c208dff1e342a28549184114be2658bd117b21ae42ed8758859f00ac334866f0a221bcc6ef83b10b9212cc297852d059d14be2e4802b0a221bcc6ef83b108da1d543788e3b02f214bc37f47559842143460f452f8a8a17243798ddf059f14443aa417980960efa0b2c165043e05e43798e7d1bbe1e946098e2c82f3059410f82cf0a2214bc6ef87a10b9238b43428e750a5a1b8c3c68ae117a22f6408882ed02f22c323c6c4cb034637a442384ad18422be43c681111635211e3a48c248dc72e643a48b9c8a5f087c01585110e1e0ec474b846d0a5e2dac56c452f96d6067456786e315e905961678a95154600c40b2820d04262a7c297870f1d2e2a6c62b8ac28a5f125c563853109961d5c71d85c9157e151c62c8a9d095a03e46f48aaa82cb05942988ac7092e089454f8c530e5a38346094165806214440d0819d0aae002c3d08a9b1bbe382c1d88e970f2611b45618a9f0592010c0b242cf8a2206840ce821d0a5e155c00587a10f4a377c7058e7d1b062a5454d80310f260ec474b8a9f08da2b0c02182cf02c914be10e852d0a5e14c46c286f31afa360c4234d859bbe304a6c1c02b16d6360a6becabf184b2dac5784c138a6214bc29685110eaa2afc423c749158d1d560158eb71c7a0ec420a846d0e171c2c60f874918491c2e292850d0e1630823a1c57311e11bfe5ec850d17a91a1629886690aad146e3c2873e885b1aa41a28333097216841fcc1e904c50986025821500e507be0d081a30e85001e4238333068a09a4267800715da10b45d881ef157600f46c2826107f202045f285198242106c45c43f9979a2f9420d83d114b109860038333068a09a44238bb103de2aec01e8d85099e10b4576826107f22c540898cf30102361c45c43f98346067c28d8081020909860038c131baa001c42381ef157600f45ba8bb107f2008c6c2803b166a18e413043f9868a0cec1068213180a150410383f90eaa09fa130c46f08f22fea0f7c00706660d14134884717622bb401186ff16ea010c0f78c0504c237c42e48c1284c3001c199834504d2211c5d8802315da1bfc5ba804303de30141f7821f166a2c54023851917f507be5d886ff16ea07bc34283cf07ae38145e641ef8a46083410d81ef172a150413082088d0b2ec437f8b750a462cd434286f30dea377c70a8395182e08a42a081ef1afa08241558b951b370b7418886610ad11a163428bfa8dff047410887930e5a39f46cd8c050dfe2f3402583d700e1366e10887930e5a39f41f781110b922c546f88c128dff08443c9872d1c1a18e43d18be48d0b2dac1f98be4800f211c199834504d2001c267842d0dfe094c342475d8122044c05e46ff899e2a5401e842d1b0a1a166cd8952800f001c6e54261863215a2036c3d71759001e00385d10b9e2f82003c11d04c2211c01186850a2e08443ae872d1cfa37e410885170eba1cb473e872b0dfe047412980231bfe0f3c0368007008e02f420e8dce9bff084428b875d0e561bfc08e82530f96001c6cd80bc9bf3012c0364de39bc62f041f98bc49bc70f746f0c3e117b9) (q (ReplayFast.packedGroup 6 0x37c020826482330f5c1de4115807e036205cc1a10346019401040078bae2c5405c8b75000e2bb42678345066606740d18bb1084e00dc08a8bcd086a0f4413280e1023621440088abb023208445ca8e4d0a6614e46028c1b045a125a08cc5d7162a04645d88115179a0f4402780b916ea14742678427000e2bb40ce81a3042a12f432e8b35048e00fc070411581722dd45d8851d006e133c21385d7162a001c576819d03460454087885115760fa4023821900e2197437982471bbe038401f8b3504f62fea428c345066606740d1803904ca038210cc20d017208645ba4115899e109c5d885d7162a02e45ba800715da0454730824700722aec08c83e9008e197410682198432085460288591729197628e80371ca238da2ebc0b9000e2bb41a2833304ca049c08ac4cf033a109c06f40b98172175c55d8057022a0e845d883d11799175e42880b9800e2bb402080b9008a017402b8065162a2aec5e684350232175c42f852318c62c5455d8119179a10d45d8865d172a086c1fe8a2e8cbb00ac11982c7166a305c32e839490bf2aec602821f179a10d41ff8a2e8443088400045d7841a08a460285331cb102e60038aed008206840d1802107422f342eb8b15086a215405c822704520ffa05cc1a30342001c57680410042133c1d08bcd162a10d42138e61107e04ac55d821b172a125c05c885f038a0ffa42fc3a1179a132c2588b4f0932217a2ebc00715da01042678427024e3982003c0a5000e2c540b2c05d006104560d081a302c9001e08a8abb014a015c0034115822a039426780a508560d14199819d00ce00c4134812d00ca175c5e64859838a15042658065092e12b46f4485187d22ec22ebc4350bad20ce27481ba8fef13741ae86a48f1f05c43168b528e13364c1c944398a3610e421a8bd08dff01943c746c189ba1a922ebc891117602dc471451b899e132c5878b1908662c3228cc19d033e0742286c7050fa61a92216c10510d9047e018811f00ba2a620a8c70902a1047e018811f00ca2aaa1d3c50d156d047e0728105155e04b466a411d8e920bba082c105023a044c08b8a94823b00c408e805d1595009e0d0819d004e2e745b38ace823b0414090811d155d041602b803080ff00dc28e88590f2501be03f806f07aa0fac5e2407f97422eb41ef8ba880df2f241e98bf6806301bc00384cf08520414018807f17c208bc360407f80de00c45d281050a8e001c0d084cb034601fc104811f0a4e00f40f9802107422f043fb821d1712125c62c808f058a0c645f98b4709622fb4595848b0932198c23e8a8a823f00c4572810500fe059c587811300de2e940038573099e10a41a28333033a132c13188330006084c08f8a110076146c50783a70b3a2854292848a80ff01bc0188ae5000e04142b984cf08520d140d08333034608ac1138263106601fc01084fd0b3901fe0018b89066606741a0803b00fe2cac1688953055e27a405888b48063133c0378429068a0684199819d0346175c0908851041a08bc113826300620e84010807f01061bfc28c83e7085a21ba28ccbad16e2093428c40318ba62eb45b88bc9083600c4126851d1c6e0f4442ccddd1c7921462e98007099e01bc21481050d82059c2eb8121068a068419981a3175a106c42883a1004200f41318b71049a254a428cb11175a06840d18bc907a210d442c8a8111c6020401046c18a8e15cc36045d7820a151c0038573099e10a42eb85d315d21b0628f877f0d8216622ebc06f045e22a2082c851020a2ba40f7c5c915e104160378851020a089c0f7888f099e01bc2148851020a0ccc1a2822704c607bc4508121000e236c03f85d7117522860d081a30742153401080831bf50416428810503df2fa42e48be0820b01bc1a2833b0346067c450803d03de0412450c06f10a222842678429000e0d14199826311b627d42a688a9142614640408dfa9427337c5da49f5899e10a42eb8a5b142627d420d8ad504262ba24facbad04262d622ebc5d713ea106c28c808114b20f441f38bc893eb2e842198bb491b706840d1802109fa141c2ce48a1848e236c450883291b700f46d248a98ba62ba2450c88f15d2171c578488f849a172c5bc485180de0d1419d81a3033e08bc2a08105840e09fc094810490672b941268002885b10b456e47a3899e132c570824d0f5d1db62b98e568dff236c44780b7116d146e0418081111222a405b88a0885b09345ac4165807a008208fc1a1034620cc010406f823e2abc2168bc10096304c37f8ae502ca01bc28d89f5000637843b647858562282a3b6c7cb0a3a2e9228dc04b041a086c5c481c5092e2e945a38bf307ae146a0eccba1086610d45da8b090ae614ec13e85b8823f047c3b68c13089a07622ebc5d715c107663b6842d03b22b841ee86ff000e1e1429685370a722bc43a48af88f0b012c3c541d982ca10b4037811f08361054003851f0b962ed42b9853b03b11db608f8a9508362a9a08fc00702ca10b403784cf023e10a455f853b0a3e15cc0ecc5b50d86166208fc42d1bc61bfc0b2842d00de047c57081d90422214456a45d788662bc20ecc04b18262b7403886f31bbe38f42e584eb15e2393421a8df11595047e0b2842d00de001c2678345066600942eb81d904221db41318429174201dc08f8bb48baf009437f8165085a01bc00384cf068a) (ReplayFast.packedGroup 6 0x945d680f5033e009c1d080b900ca00fc0208b3116e214740ff84bd023a2e440248c1e83ff043c08b8dcd162104760048025175a009c1d080b900822dc428e803f03fe2cc2013cbad005603d4003819d03462f24025811d16e2097c02080e101b2009c20a807117c21bcc6ef8e3d024e13ac5888221886a393208ec04b175a067c08e8011007e2cc4110810f022e397c58842218a3a012c0ffc02b01ea01c43798ddf0dee2fda08ecbad0a3a00ac07a819d0346009c038865d0de6091c6ef861b01c1009e0918be08013009c1d08009004602e2004c5d3174a174c01383a1004a02e4020811d03fe043c0328067068a067419d819f1b9a09fc37f8009046e0c6c0e841ff80ca37c40f7c117161d065e08b8afa823b009401383a1017200fc2e98b2b01ea009c1d080b9004a01042e9800700021bcc6ef8e0b023a0e5438788470ae6000c5f687370a4a17e2088c127033e397a013c025004e044401582ce8223019c07a8007033a068c0cb85d30222043c06d80d9023a091c12f876103de01d2088c5d3032e03d45e0804b00e21bcc6ef8111023b105408e8ba4822303d402580710de6382c6ef8007014a06740d180e1048e097c39b811116b1040e0238103024e2c320cbc0070ae603d40088221032e105406481ff1bbe0474167422180820044052806701ea133c2658247018e07fc6ef8e0b0e6e1ebc5ac8111024601d20ffc6e70207068c0cf804b008e2c3413e8102832f010401f80a501ea06740cf80df021e065c3798071009601245d08b2916be2d1428884bd14aa2e120cbc0f5000e382c0cb8b2516b2144c0f0859d056a14945dc41979bbe001c0888b29072a2f54292859c822314441cc80f5032e012c29980711c9a1bc471d83bf02221a443498a9103a61e5a0f7c72f0e6d009e01381230e81009e01280270f1a029407a8197009614cc72680710de61bc46ef8e3b077e172454981111769046612380e08223137c28885d31c7a1024269402780562b0a012c03100ba0b8408c8027004a2f22036c34109961aa41774025961a03d457080070e06044437986e5004a02442938031002200740828341099607fc3c64027823200c40228011020a03d403683e30a66009c01280711c9a1bcc3788e7d1bbe1b9471d87a5044207bc2e48b1683df018457f85a303dd08860188061000e149c008801d020a0d042658091087e07bc5a881ff8ae6151c47885b90b6a07dc0f981f1048e02f420a85990c221ae417741ef8a6601141df848f0e7e07bc3aa8007176a1d245de41ef8eaa14cc00385270022007407a83410996144471e83b11cea1054236866103de1b8c11281f3058e07fc1778743184107fe0d7849683df1d5407a80070a1e1c2a013c53307c603d40cb8a8f1596009c37986f11bbe38ec1de83bf087610f421a8c1316c62b72013c02704422b6208ec5111c7901b6018806d00c22d2a036cb1115d200c4082806d0cde30242a38045023905b60fb85b8823b001c01280f500e21bc471d873f0e92303a08cc2e10062011408280f5033e394c5ce876700e21bcc3788e0b1c7604741cd811904de080403081f703de2dc45748b111696074c3e5824d01221b6427589f902da0efa0f7c39b020a00c402280f5173a01c437883251c7614cc1df81ef16062b5459f809101e605b40b888390bc907be0828031008a144c07a8533032e1e442e98a8f159609ec56e411d97921e8c39b8b5e823300c408c81ff020a011407a8b9d05c21d9c03886f11c761e2c08e842d0f2207ba3c5c031020a011407a8b9d05c21d9c03886f31c162dc4574879317591d9e0368bc90e070fbc5d0406d87c601b2216cb03079a2de218ec43f1c99046603380f502310b860328030823b0b84003402780e204440134119825a10b207ac007041a0c7408c8703115200c4032820d063a04643818527115200c400884bb03e60b1c02e8061003a0d1419d84cb043e2f245a58b11023a03d424b827f181212c4607827110bd04765e485270682132c21f8c090ae6151c08e88f08e07087c1088b7082330c74448820d023e2adc4548213153d03d62b9831d041a0d0426585470976316410f821117922c445a58b710736012c08b8527115200c4574801d0022009404888f103e60b141638b3105de04c43df826f01ea1c0c73b86d90ece13cc08c8bac8977087c612431d841a147c3d888a90062007425d853d063a15cc251877e863b08343d888a91122047c45a831d04362e6218ec891041a1ec4454811f116a00c403288db063a017445d843f0f15236e10d8b84863b0f3c18e48bb84362c1a3c5c537112208343d888a9023e22d445d802500620114082878a9177086c56c48b5897614f410685fa897712ec10687b11152018401844bb8a8208342fd820d0a3e1ec44548031002207cc00e834506760d0426582fb09760174102827f0ae6142430082ee9153010445447b1912208342a087b1153e083c2fd8aa28f6308343d885410bf7147c5ec4497868a0cec3df8cb5092d06c60d885fa9153149c12f81f091232244450c011007200c2448c057041a021c447c12b0061217e24c8a6c90b3015c0434007800e2f92428c03b02bd155e3358556872319b41c845d7874202e213dc04b005601c472686f30de210f421d8ddf1c76134c0bc4219803a004405c4215868a0ccc0ce81a301b6))) (q (q (ReplayFast.packedGroup 6 0xb9a2cec36f1b61150e37783928a730dcc0dd451b86d2035c13444f3870a0d22275c17109a7138c0dc44bd898e109a251c36302b2125e06b81b288df160c67b444389ba02ba21fc72509ba36fc057443d8406142221cc63d0c8614220a7c29d029d10b60f18236879b08ec13243c784221f2a05dc3d1017501e61ea807884c30f8413043bd8a3a1cd20bdc3db02f50eee1ea8c88874f0df466e439582262da219dc4e919010c761b18c9e863700dc23742e183aa1cca11cc1d5047107061ac81c0831f13a40c7416586f20592081c35d02050b3e01b87b684f71354673427187da3ada110c03507290816028873e83df01941e341d986fe1c6c3ea84e9031e06e431181690959070626d8d5c832f13a43e3871b0faa06ec1388cf8831f0dfc35a416d86ba137438987c903523234136416589c230720a8c4e90e361f540dc82e30d6903d626d80f4823f02440168150823b0cfc19781e304c9046613f8099190d04461b1832103c6317c64f410586a63142081c4dd035503d605881aa81730e340df40a98a4a1d0a03cc02b0a2214cc039874b0de61bc46ef8e3b076212cc0bc4077824e3a1a03ac4e7088606da037cddf1c160702024c0551c2d00960d081a3004900262b980078a8a16d2001c00900062acc557806f023e001c0248aab154e0f941d080f5017201d401f8a9f1536153c08e8aa2809301bc0018009155e012454c811f01ea001c21a8075153e2a9c5598aaf07b20ecc265851d006e0ff4517822d1546153c54d84f1153a12ac3ce406f800600241d3404980ba0024001811f033e397c0048003024e047a001c0030092223c02c806d80da2f145e083e5174101b60368ba907b22e92036c3d307a22f72024c00301ea223c03d80791275000e45080f5000e06840ce81a300ee0f3c02b80311cc203640548415048e00841d0806f1b3208bc3f4804900da000a03bc8a100ae0222037ce61000e068c0ce80d9048e105405480f500de01dc5b88bad00db147403640a9833a068c12f80d880ef06740d180db082a036412382cf0a221f14036c03700ed01265d2811b1611000e001811b1605009e01b851d1c6d002600481111bc500260368111178202a4088806d000e0024082807516be009c07a8ba11782048c02480450205012601480710de6377c0ce81a30cba01243db41118742009c05c4105804e00c400e80b9004e01b40188119000e0024033805d020a0d1419d8b0d025a04445e8843904fe230a08cc01d01722f02054c5cb17a101b60368c1300da00a40158b59000e01d4004406d80da02a402583b3004e002407a800700ea059408c80710de238ec216816d0a3610e41e68be882db012c07a80710de6377c0ce81a31c9a063c29b824701c210543db8bb482cb067c02e827680eb08a4454406d8152001c004851f01ea15cc29d806d0b32166c20a824704be01d4003853b0ae616e413e81970233048c0f740758096019c03a8b59024601c43798ddf1c7a13ac72684350b7209f4581406d801214ec00385730152012c013851f00ce03d40ce81a300da04640b2810f00e21bcc6ef816d11e208140708607082a07643db8e3d160601d4275822083b3012c07a80710de238ec00383b3174a076472683bb10aa20fc29c848f0aca150c5de4205800e009c0548165048e097c08783b30012019c0cb8b0300ea10d41fe8854832f012c07a80710de6382c1d980071c6e19742758ba503b239320b6c007004e049c0b2c19d0346036c2cb80d882330074284406d8a7601b2054c0070012009c05481118062147c29d801d0ae614241a084cb02221dfc08c82ef0c0217f46318e530b35046628f853b003a15cc25141118a7615cc0b680308153012c07a810500e21bd470a86f11c761bcc018839b004e001c004851f099e0d1419d84cb02ca09fc2a08061022213ac279853715e22c645a887cb012210b436c822918c604c410282ab1b3602a2088c4cf099639340888b19086a2fa2088c433087e2c3a03bce3d1bba38da024c4150231009e0088031008200fc011800901ea0d1419d80270a8201246f1811104fe081c116827b009601dc0cb82e100e607fc3788e3b08590b865da8b09022e1e220cbc011006200fc0118b39032e2bec29b831c80ef2e64583853700ed07fe0ff8e7f0e5909ee5d08b2916be2c345c2851d022e12f213bc1271cbd063e37986f11c1638ec1de84eb0a6e38dc5bc4111802204440184049801215040088031002e001c28f8573009223c203bc11706390126024806d8e9201b2024c59901aa166a013c027001214fc0088031008200fc07a800700ee048c024822d0bf501de004801100620104013802301ea01dc08e827b00021bcc6ef8e0b031e2e0436b8b54831f0044018803f00820ccc1a082d10996121c011800704ee2d641ca818f16f6105434186a90fe909de07a800703fe09dc3d48247135e2ee213dcba916da2e3428e84bc83ff14743ad41c590e60534434411d8996004429f8017023a001a03bc02700ed047611681c50d02125c2568de480ef00440188041007e2c7c592851d1656008c00480f5000e00043798ddf1c161edc71b8415048e01dc0088031007e172c59c4049974a2cac0018b890a9e2f72013c0110c72002600483cf004e0f8c1f78ba10bae00446f9402780122eb41f48be0804b010401040098012) (ReplayFast.packedGroup 6 0x89c4504729849e084439442c7858e1cea15dc05505750336066842e979310342154073841a01ca3c5c78b19d12f162d389c89783131c2424bbd825610ba54fc01b153d2ee6067809a8ccf1ea43338392878b14fc1e24bb58ab20fea588c58b05cd183e2c8860f04e92bee1a68afa8f1b0d540d441a789b6069a03cc04b00f10986014826086fb19dc736434586fa1e32153c2a716210cce1a280030afa0ccc1344bb186a633f2587c3631941238e1a888e286e30684587419786e2065a5d6c33d09a12d7e5ba8b5f175330fc1f38c4e9743007c0af48e391c606aa118cdbf04612e760b68103067e36325ccc3731c7d2e5600c801101b12e462a68508971b07ec2544b8998620f546194b859a1a0f5c6884b8186ce09d2372c33f053a1b9230dc3650c352dfe06d81e918be2a9a5bdc3ef1a7113ce0cf84f296f30d440d54b7596ea350c1eb8d5496eb0f8c1f78d3096e32dc410d821d189d2dc661b821f1a412db6290852305a52da638b8ce896cf18ac6664b6586ce184413a474b8ce21d2a070caa701c12d8e064802096bf352c6b083e318952d661c386be96ab0cdc19682d893df0d441a7835313dd2d4e49b8943060e24e25a8c33f06620b625a7c6f706912d2e28084f70c2d2d1e08283531b612c66441830710e91d563ea871b04760e0c3aa4aaf8bfe2aba360c35d0e261f2408186c1014a2c621d3c3a71b7611ba5a2cdbb0d491ec628f8dc883ff00ac0ff472980e61ca471b45df83ca1ec22d7cdab0bbe1342075c4e501d616ba24bc369092d2cfe030813a889f37dc2274aed87062bb259cc3530d492cd62a48e428b5f16bc2274b3181a206ca58ac1e516292cae1b58348965315ec38e4b2584c615cc58fc5270b312c6e27c8618963315f404d4b1783ce165404d40f586ba03d258ac0d504c52ba61c0836115d12a2e1ba8a8a962311a41774b0f8d320a9c1a44b0d8e361f543aa4b09869a2bfa583c35708dd2c0e56e8dbf04f5150e1ae87d90fc215ec2a1444f8812113c2234aff86ea2bee186839295f31d343ea8cac8f470e1c3d14abf8a7e14224fcc38513f115ee1ae8abe828b05140a4857a95eb0a8c1a44af1847636dc13280410a4607ca576c71b0faa1d6c19f875495d308ec56587d90e3a1d52573c5210ad2140430c4ae58a46026a570c57d085d2b761aa84d7029a06a256cc36f07252b2e1ae84dd0e261f24565475586fe1d5256ac03b02b903d607a8dbf08dd13ae1bb84ea959f13dc30c4acb820636f43524ac386f232c255fc7130f92367c55dc2b304d92ade29086189567005400d8086955f182428446a789ba0d7435381028e77010439d4aab8426084461c4aa7808200fc1684a1394261d32303c375196116c62d886069547151c2da4a9f8022057a385c3670e1609d254ec2d500860b4a0a8c37902a21c4254dc4e906fe06e2419c37f10652a662808568952b0dd427283930e2e2d82549c50509fe196a548c5250b352a3e2a5865a95171e2c35b4a8199f20dfc2748c7a94eb09fc02e8e5e94db1a6c7594a5b88be12120c2c4ff0b3505fe0c2817f004129661bb864285cb0de4274818f05ca06e2349c6990d25295667a827e8bd317a43cb46818d020222517c46709a11ebe1c287ae8eb713a41bf871b0faa1d6a50ac2d10a520b52279c29d09e51c2e16985270e15284e3ea818e9423367413649f9831206fa4fac54b0cad27a637687de8d4f1c1435349af8992121a42fc53b10bd238e6d783928f6f228401c87b691b7139463248c38a06141c2da47cb86c607a43e548bb89da00ec00d815e834f02c40d340f586ba03d245ac35d1b3d1806232863b0c021c3a3b0c37f09d21d8467c44bb89762adc10e8aa28d03015434047e9814a1fa23a4c35d09ba1d22353c7d30d4d228601c8086912301540c6488f9c8215a442fc53d0d7d211e33986a2907f18a419d4839867e098a1bdc4e306fe05940b8876081cf0dec07347f5857a0d223f4c6ed0205064e02a81928f9700e413147bf80aa014c0df47bd80ae08223dbc01901b513c601b84f081cf16a40738d8f19f116ce1c585b288f711ec35147b181a2098a3d7c64503120bea21ec29d0e6e234434c843c8f530d4c35147a38ca21afa3cec623031d10f6468869b087916ce2d985b10de91e4e05281aa8f230d4407a478d89ca319a3c5c5430fc11e263bd84ae8ecf0f0c25747619b1e06e23adc18f0f7a06e2396c3750e591d5667c8cef10651d2635287419b7e040a39fc69b047e0d2239bc36303d6182c16940e789d2039a396c7c70fa605442a14663814a10aa14fc1a1053e36822ecc4dd06ba17640d4410182021cb22eccdbf04d906c62ec866303610f2606b83c8840f018410347358f9233aa399c363067e0af4131463389ee18ca241c33f06620d14241472f867e0cc4169472d81fe0082387c2a105dd06c60d882208e170b4c16a804303e11c0e00b80868def0a7c01046f59b420a8428446e7897a1212286c35b09ba143422145fd8c9e17f2372c6d704fd120e24183488dc7010437c46d780ba0822349c2a10691039e07381ba8d2313ec27b865a85730d8c15c45df8bbe1422340c053017119be20283fb00b237a232ec23b06c6000c6d482628c8703a427381ba8573099415c83488c730e3435f461b82b206ca303c5b30a1117f632485088bf3113c21145d7847e)) (q (ReplayFast.packedGroup 6 0x22a4571841b011d02ee01a8ba301162f2c022805100ce0ffc16f802b00021064047c21f1459022e02880351746019c02282df00561a6c34c852301162f3c20c85c317a614ec28483fd10a5022e16f82ba80a300d40288225008a0b7c2e880bb179d014602880351796011401a80cb0b9a2f3a028c08f01160142065c2df01750146028808f80560004047803d00b2032c5d7808702522c4c095839515d5032e2e68044811f01142e68ab880a30144603408b8d361a5c00385c9182a01462938072808b1a6c34a82df011600d45e1822501c500d601a804502ce032c5f1808f17de06c401580011152149c10f821d15622e2c01e87630cbe07b45fa8051165906c60b38be70196038a047c21f043a2ac40478b8a81970b7c291850f0a461a6c34c85e90002005c37c816717ce06c45f585710a6e011428a8035073600ac1a383350d2a132413480cb171608cc34482c7165a122c5f7847d044221943f185bf10c5032e000801d068e0cf410d8ab1019609fc42541b18d3614ec5f64125824a22820b3c20502cd032e02980010195059e2e582df0176174460a4051855606c2022c2df0d361a545fd8baf0a46011402840cb824a0942027c04f086a1e62028c599176500d601a82df0d361a540288b1f1765014601a80458ba22e9a01ac2df073600ac000869b0d321a5434b8045006a014428a80cb0a46059c20c8a2d147e20f441d8a411c7a14243ab852d0ab214ec29e8a3d0b8615fc61186250f2d059e065852300a201140a182df005600040b389af0d321a5430b861f0cc219e434382ab17be2fd45c584790721059e0a1869b0d321a54264848b17de059c23e820b0b06291a065c051008a050c16f80010d2a13240fd852909160b142e68bef08fa032a162cbe3181a106423e8a3a83f7014416f80010d361a640fd8be3083220f42e188f1181507ee2e7805185be1a6c34a805101172c7c5f34051808a050c16f83b30056000434d8699135e0144294808b03f611e45188841118507ee34d86950b322ff2028c045028626bc16f83b3005600040fd82c508fa28c41fd80bb00a107ee0008768808b000426481fb18ae121402242c5800230644548af68577148c287420b947e20f451d85090bde156451e4167946211dc5ef40e38b9e2f8a022c04503f60b7c05d8be70002315c5f7869517be11dc065ca470b0628ea05dc69b0d2a2c7a022c00103f6315c16f869b0d2a26a420c80450a461664028c52300021a6c34c8c190bd2210423b8bfc808b106c20c800118ae00ac065804514620ea41d5805101c62b6c57b8aeb152e19c402585110f4a02ec10540e38002315c4548b97180e30643a58abc80a3000462b82bb0f020142022c4190836032c0008c5700860ecc1ff804501c6057c559812b00a32bac56980510b8e0b140b38af2808b106c0008c570086072c043804500a606b4162cadb15ee2bac5668671086a0eea065c00118ae0ecc01586950cbe0b1429387d718322bbc3d383ff0de6032c0b049a980020b7c49e41fb85be0ecc0158001165a26a451689af03f628ec59783fd08ee023c59d49a98002106420d8b3711522b42421c5cf166d07ee5978b23076600ac00083350d2a0d0c4d781fb0a52148c50a8b3b07f61e9a0fdc3b30d361a6426481fb09522cf4248866d108628cc52488c3976a14220fdc8c307661a6c34c84c9135207ec25549a9908628cc284853d07f5230e24981fb16391ece3ec8db8811714a4045439189221ecc1c847a7946e28c42fb8a1a8de700f41628ab302c50b8e5c9862307660cf41a184c9169a12c417d849905c6289232fc04316b917a62a085088b7f17a43ab408b80021a6434a8c57135e185a015c02b01162ad2287c69b0d2a166216fc001099a10a4454842684ef09dc55683d5155109de0158b9e8117015c045427197962ebc1e88be281170f3c04541f383e609c45e383d117bd09c61f283d3178507ce5d18ba707b22eaa0f6c001068e0cd40f681f30a4e09a2045c001011508962918abe80570f3c7474001845200040158bcb040a2f92015c229005601cc2938be30b9e2f9a0bcc9b3135216244a840738d361a641d08b90805717442e9800104521a645e58c070b960e84293874318150006113800104522ae434d86970b922a8c5604001876608a4113800117b2012c0008229175e00ac03986f11c761bcc6ef817917f209c416f8c0d0cee30420bcc6f11c7605e460882df17f1081634d8697154505e634d86990d2e152c5ff8657091e07d40bc85370b7e302a000c20d000201e42e98bde800300045dd85290d321a5c2e78bb30b922edc461874280030f8c2998225041a1a6434b87a71706143c3cf87a51c7639f40bc848f16d6000456f810f022e2c2c02e8277013206f40838b4303ea07e4102865e8f4f083411283e3009601e43d38c0497ff1a6434b8bfe980b14cc2878b8e97ff152c32a4bfb8ba62e9a5dfc5cb18152afe34d869907422afa59ac3a116691e9e3d28e7d07de1e9a5cfc3e307de2e8a32fc65f177d2ad65cf8ab5178e0f5c5d54b9f973e2aa41f08ba2973f0f4c1f68aac8cd319a433a8b9e97ef17245f54bf397e60f541ef8baa97e72f1c1f58ba297db1a5c2da466b8cd619a45c74be58b922f4a5eccbcb175e0f5c55c45118a220f5473a4bd58cf239c22d9c6970b652f361838ad88e77) (ReplayFast.packedGroup 6 0x382c71d8e7d006603e41308b2716862aa401d8061011214bc0958ade801701140278b87042614cc28980791cea002c55287a10f3e2c8c0378e3b00a1011634c8697099219843ac8044809f144c34c8697099219d410b8431009e037403c8bd702f200dc28986990d2a377c705808b004e078423682ab0c3e14941278bce81bb144c34c869509922ab456283bd1cea0aac3d08ddf1c16022c167802708da187c2d085250cee2af42548ac90b121244543404f842e10c428986990d2e13240278bd701ba05e63d0868517b619dc3ac40dd88622f5c01b86990d2a377c705808b059e009c0f0846d082a091c155861f0a4a05e45e7404f842e153c21886750a261a6434a8533077a39d415587a10f3e377c71d808b01f211b402780dd1676187c292884281bb01bc5a4404f8a2639d43d08e0b004e091c6ef82cf082a1e7c71d817b009e03745698ad100df04d401d806e81bb037458084f115f905d600087c481470bfc56c408f80523a3c5f940738cee121c2d0402f971e0ac46004029805201cc34a869908fa05d405180010d360d1c19a808f005e06c428f826509921214000869503b607fc0e9820516de2df45ad83ed0f4d074e26484850d2a2e6c0e987a6840b08141278bfd176630641f6873c840b283c50582b117760fb460041ff83b600045528aa109fa1e1456241db8002076c552820f1541076e000821104362d5a017c017005d023e34a869908fa05d40518001068e133419a8697099206c428f848504ca1b440e781cd084e058406f808f04a6252a0e9cb8f17060fb455241b1802e1a6c34c85e882eb005c34d8699066a0d0c5b685e8825f1a6c34a851f0b31028e3418ab6811f00040478b5716fa0acc590408f9c8e0ac415a8b2280ff147c2cd407380520d1c19e80730a8208bc103808d0252081413f4073899201cc33e84791d1e12aa039c47d067a0d0c17d804b8a8208bc3de402f8ab6028a014c47d00020cd41a1802900ae012c01782d102ea00045b98347066a2bac131824d129500be02580290002015c5b98b93041e005c01d800116e6074c1a384cd011204a40958b131c022bac0488021005e0934097813503b62d34393804d0bca0e645d7404b8052000402b8b731726083c15882af181a2ccc5d7803b00960224094812b16262bac5f18271011e01cc2928c06809700ec0008b73011204ac575807f17c500a60008b731726083c19a8343046e00a41698c0d0562286c747827680533a3c0008b73157200a411b8b93041e2f2c13b804b175e14740ff83c716662bac0d88c1109e20b8a0d8c01700022dcc014869b0d32152c28485250362301a138cbf304e113f60008aa1049e2af2129c00109fa094c5bb44fd849e0934577447d88fa13f45f18205177d13f62e9820517ed094e1298ad688fb1a5434b8689072e1b4223cc6990d2e14f432a4477802e0e0c14e88d1053e068c1998aa70402008221ac33f06620b42211c01701822d8a20ecc3318720f6c61a441b9272250c18689348833005c293874287ff0ffc20d8c6f083231b220dc41d083e34e21ffcd6318ea106c6a243ef868a363c1d743e386a22f32163c351058d0eee6b985c91ad50ea61a383a88763033c21443ab968a33e2018c12700610ea6000826484ef09dc5ec435986b2094c0d543a580020d1c19a8264872b0e545c28c388747113421143a19b3a368a112c37504490e565c483e307de3422112c34d15f22bfa0f9c4991995077e08e831c80db36bc0d4401783be005c36483950a0613f41d085670ad2007604283fc802f077c03683a103e634142cb801707fa1fb41488844802f07cc6828017045e0e5200bc3950a060e8400e80170ad6021c1fe41f383be1a541d28daa83bf077c0f98697072a140c27e83a10d8e1b146d585670ad2067c1fe808503a1088622b8c7283e7067411241df8a0e140c2da806d0442077c42a885710a6169c2268beb03e5077e110839507420ff428385030b6a077c42e886110ce11342d38beb17d236aa0efc1df0752073c0e481cd07450ea636885650752072c415829510510ea600e87028747209c3f3882f021620b2110cd050afa13f4283859b074610a400180d7019e140c2da83a910ce088441743a9875608843f783a910c10eae3f3882d0753114c2d38beb1b550e9600e80171cc200c21cac3a107f601b440541f39b560e840cf8be903e62f421c8cb7507c20fdc1f68d3286570f4c1ef8c4083e7215c42a8831086a10cc540406d874207cc0368daa83e70e840f942df87ca0f4c62242bb857622d2162c29d06c63382118c231038108ce0ea81d70655077e16281df17be2f746d541df84660b7c0ef8814863703a441942df858a2e9c5d28daa858f0dd41c942c5844220342268810857736fc3fb4233874a08cc24382498bce050c2ec4233874a1212112c6971b5508861d18d05041710a40fdc57d03db02943a441df88ee11e42ec41b18a2e1ca20b3c5730aee09fa071c1ad0492037c00f824702be11b418d40cb8a7a19f42b340bb8cee14943548e70811f0934017841d03be38bc3ae407f883601fa045c0370761019e336867517ea14f45f1405181f22d02022c66b0cd2300a01ac35d1b621fda015ca83150a29dc1bd8a0880030004112805100ce1014747400180a2019c02282df006a00ac0008ba301162f2c1ff80bb179e))))) (q (q (q (ReplayFast.packedGroup 6 0x7d448a42b183ea0ac448a83830476080410b804505360ccc1a48361069601ac6f5801904ee07d44a282b313ba0dcc33082b50fa61bbc20d8392856b11bc3fb8ae114390ace1b985f1061a368c061874f0f9211bc3508ae113c10ac61c1823b0402085c022829b06660d241b082ab83ea24e214dc201008a033c052806b04ee07d44a2829b0b0624f214dc74911f101161c186990d2e37ac34d8dc10089085e1c1832f05460a94028821684ef0e0c11d82010d2a0dac13b805103422bd213bc36b0d2a0e0c11d83331c3a085a00cc3630031081e000820684c3015c39d425f80762642013c03f004d094e2908bd482330ce408c41db884a076a10fc58f0bad08760ce83c881f30c6407c4119868e046210dc2a505dd084e2318486841f0dac2cb8c8483ff1a5459541eb87160d220f4c4db11c507761ba826083a70b2419141a786ce13ca0c6c35109b606a20afc5f50bda13d20adc1891d1902fe2f380be823b0b4c12482d081c72ca40dc40e185fe0d4c2ce86a281a30d4c18683a10e31030e5088392817f050c6cb40a987fa08d41fd408f94260b1a03bc67d0ad101ae1c1823b04fe06741b4834905460a94109806781860344010405d889a322a015c53f135900960d081a3004100360e7802b0666019c1c0829f04760d7c1a08aa7017e003416a82d103c61aac012805700ca11dc1be80770976023c363837d0b4606741a084cb033e0d7c02e806b1402289c52584eb0c561c74526816d0d96293a047c4cb095101ae1be84cb033e01ac4fd862d095227fa03bc0030b9e303a035c5a309961d8467c81690fbe12c4391806b0f1e228c18d8a2280d722bc18d8a4280bb279c4ed89df0ec20dec0b484b113c50106054827e80571b3411d805d1b1607ac015806707020a7c02080bf1b420d7c08e88d10d2608ec1c081cf039a09f452a80451b12004202ec02b070208ec1af869300ce003414f825f05ae149402e80d5011d0176006802b04be0b5c29285e70afa02941c080671b42234411d835f0d260a7c1c7859909fe15cc0b386e5017e039406887cb085a1a0c30b81c90d8e0adc02e86a702ae2404489833b06f618a44fb405d925a26544ec833b06f618a4546402b80ce08ec02e835f04c600ac0f4843680570e041af823b04c636b40f480671b4201740e988d114aa03ec128806707020d7c11d826303d20a7c6d688d100ba29540808da103a603ec15f87310a4e1a4c05486d70ef6152c363840301c22dc4201868b01ca1d1c257802b00d632642e5807680d7038c035829711e9038e14b889c80d72dc419d88330e461f7c67c8e9100d6107410e8707185100ae01580e31b222482071c29711c10386072868b005228e451089fd107e28d203bc3f107b2356202ec35f04760e04349821300ba39a2006c23b00ce0d7c1c0800d0e660ccc1a4400d847600346c5835f0702019c15e834900ee133c2134077870208ec0068d8b06be019c15e8349034606b40e78b7e801b019c2be800311a2097c07084f70a3e00343de877b0802056c49d802987222d7c16f832b1875003611d838106be03842ca80770a3e13dc28580670afa000c6d082c111a21a4c12f803f035a0a7c12382ab071e09bc106842d03ee04ac044815f079e1b3c0e486c714b6195c0c6800d03ba038c3958e0b0e721e8414d81ff0052324408d8d0a805300a40d38d4283ff350408d8c94834f1c1c3428cbc82b7056c0d3821d043630ba0d3c15b19ae087c615415b841e2aaa070c38100ce15f4001823b06be1a4c01f829f011f02a405f406786be0d0c34a8699068e000400582d305a2073c03383a904c614940d680e10c2e1a0c158808e81c30d7c1a1800105a20e041a3806704c62a9c16983a90a4a1a6c34c815504ed036e01781ff0a760fea033c1cf06be0d0c00082d102860b4c2f3869b068e133434c86950d2e0e0436781cd03922a4406d861702b60554213827704a6038444589ed13d600bc22b83ff00ce2e2a070c5d914c222f45018a5d161a1c440d340db8d360d0c1af800105a61a5454881cd05a2050c2f384cd0c2a109c06d825301c10ac634d869903f200ba157c10104fd09de02280be81c323ec2ec895a81b703845538ba0811f22ec2024019853a11dc34c80010752023c16940118032004406d42718e1206e2130c4db0162238a12ec5970a3509661218b10849f119c0c084ac849b1934323802e846f02946d642138476084a10bc23b1bd6084e6db841904c501b61a8806d058d084638987c9116a369c351420784b209741a442058a7a178401741ff8ae61514017411f916a047c08140d381a610a20f0c5db0cee196a0edc575013a0ba200bc01716c9074e00b86f68363005c5a7417f802e2aba0bdc01702fd05e600b85b08203005c0804175802e16ca0a9c0170de9046600b848281f3005c21e40dd802e17f205fc0170231009600b80248153005c3a1408f802e02a2045c017087101e600b8d0680df005c3084061802e054a028c017017d013e00b8e5a808b005c4784033802e180a017c0170a11008600b8020805314c42ab4027826a375a005c08f005211f40058bab1d1e00045b78b8f042e144c34c8695178e01141de8e75055600bc3d08ddf1c16022c013846d0c3e14941278bfc8017023c014847d1d1e05d4289804500162e0c5d182170a6639d43d0879f0f4a) (q (ReplayFast.packedGroup 6 0x40c4b845c98c9600ba2dfc4650b7d060e145891901d225a2035c18300d516fe325821a8b7b1a6428a83a48b671eec25445b18c02142a1ddc3bb0b3b17142e78d6c8b1f0684701458b8aea16622c4c1e30e5e36b22bbc2690a4e098a2b5c44b0a29156e01080671c0115661ab835513e50fde1fb83eb1879155e4ce810b123d14de35c85368a9f117c25480631d19152e1ba836f140d14de10f824c8a67296c12482b682ff19040bf42bd84760af216ac8cd05a914c606a842e85ab0b54477452f86a60d44449452d834228ba283c5070a53031401041c5838a21fa0f5c697047607aa28ec37315f5145e58c887685a3145c16889868a2f0b4428b451b8316060c010451793260c344ba4347868e29c453f85f714f50d1e53e8a730bde29ba139c2ff10e508e618c8346812b09cc04a823885ab23cc2fb88ce85a30b5416845158b2a163c01745078a0e0082240c5ef0901144e1e0855d07f5144600087f48a1f265c17f89848a1715642af802e85eb0e2417a450988ca12b20bfc45f02fe1212283c04f0f69140e26484a8869b08ec1a644fd8cee093a27ac46505dd13ce00f846712810d361b485de81470d3405144f187860ff2265c3c30955131620d86cd083112ee0e6841a896331bc0898c968907169c46d444f939e0c344bf431b81d2139c18d85a7089d11fe2c9858d005d11f61a9857b1b450bce17985e1151d11ae27d846a887336ec6714437886e10e221ec713173908e611c843c883327444408299083111e62728a8a88971a6470e420f83c6362a100c20f0401038e10780e282bf083c0af411f841e047a0a2c20f0289110e10785e4887b083c36e4439841e1b8221bc20f0b7910c610786d885b308f40bd425784ae0b6220cc881134210640e6890d086210fc4ab4431839a24340e4892915d210c220cc88113420724494841908631b1c4e9442d871206fa212c235011910761fd85490cdd106e4408299134103ae075877506890cd619a86a282db0a740b6441981ce25b2078c7d50f39017627385ab01e20ebc6fb805c823b0d8c0f1829d02390ffe38987c9041e0d7426e88b5035611bc098802d0ee10b961bf868f03361c6c3ea82e500d10f261a98b610e2e2f321acc4dd0e221f1c1ac87f6878f08ec12e415189b60dfc0f4815116f10ef62a48de91c4e02e602f80b8862b0c5400643a986a205c4271827087430e1c32486be873f1194387439d80f206fa022c5210a3e01121cdcbc108510e6603c8e8c87230d4c5e6437d8b2e18d21b6c85f0acd02fe3e48713116a02fc136435f8c2636ca19dc4dd06750cae2d38a8a841f083c0e3832a869706243288e8c86571f9414c832a868f0a743d7420b85c6179c3738bc104150cf61838b4686770dd41a9806d017e030a19ac5e70d4a15f4373432b9012072410742e98bde1f32107c7f305d21b0c41282e90d9a202440783350676338c3f086ef051e0e742d3839b09d21f74375844b01e2110417486c90d9a0cac0da81a50ba2000c0e88695067a213c424823b041e216a19ecb0907c620043fd87ff11a22012195c32b101d0cee3f881cb0fc90cae274839b073a113467185a718ed0c46375844086070d4c6d142e986222084181834b0d1a066c19582e906960dcc362881b067a0cea195c821104a0cac1a542e98e3a0ba426e87f103960d1a19ec4dd0fe2072c19e87e486970d2c40486c710490d2e1bf84e910121a340cd839f073a073c0e687f10fca203c26e84c50c850cee1a9868d03360e7c1ce86d50e9a1f1c6d186730f510ce62c187f68623139c40743038622205c410833910360c0c404834b0676204a1a5c399073e17bc26a87cd02090cee404882106760d1e14c87e4867b190c407433b8d1a066c1cf839d03961fc426e880f09ce1b4c3e8826d0bce296a181c3391036066c363882509d20c0c409845f03b21c440e781cd0fca1fc407384430ffe2ba43fd43398d9e2024362882509d20cae1bf819b067213743f881cb06550ce6346839f073a1b4c5d887df0b8a1ada195c80f02161f92188c31110420cac26e87f103961f9419a86c510490cd6085880e86571a34271819b073e0e7436987df0d8a2094671880e8623206c1cc8821062213743f88d3903961f94229880e8623066c271868d073e0e6c1ce86af0da61d3c3bc87d10936189c41286c710120d4c1b98666860713541cc839f073a1a342f7847f0db50bee2a0802e85eb04040df42ed8c42106a175c2eb05da33fa174c39d073e1aba171c5d904da050c3e887e90f850b7e2c5802e85ab0c1c181897685a3260417f89a2859f0e5c00642c9892a124465b42c7996e32ec2488cb88583089c38642078a4a15d401741f1840e07c215fc58300690af61c481fe8563079c1e6429b8ef62e3210bc2f505e20d22100c131009a1792071c04d012219ea035c2a3028101161b68274803306840288332801f071c1c1823b0402085c022829b06660d241b081f512720ac413b81f5056625141c1823b0402085c022829b06660d241a5806b1bd600640fa800f057a038c0b482fb0c7e250a071c3730d8a287c52284e701c609c215ec6c513c9003e100804500d607d447c83831bd6006410082170b4607d415a837305ba1d8467c875b0fbe150c388874d0e4620d441b8103116a0b1c4198091026200b4188804d001d0ad60fa89468567) (ReplayFast.packedGroup 6 0x1dcc3d68443086206ec378876501ca33942d18441046e17542be829502ee026c3988945044e08a41918c38846f15442a983be832f25c402e89c88263065c0888697046e0acc15586c5137a0f241ac81cb120e1374068897b05b2191a08fc131023d0b661b18acb08ee1d3c17e830285570f241ac81cb120e13744c583530d8a26f45e680d105561d3a159c111032e08dc16c8391056511be186895e85670acc21e444f8be20c34061443d851210f2159c1c7052a0aca1c8c2370722113c14782891291113e147829503ea24c21c8c6c503960e441b984d906a611bc3e887d305120a5437686ef11fa25bc49981a9072603440a182fd058a257a1c8c37306a61a5c2c1846f00061f1c3e9829511a21c6c377839305fa003c07281bb09c618d422742d98222065c11b84d906a611bc3e887d30dda1bbc14482d9072210f60e389188723071c48e8ad9051e0c1468c8917122a0d8c0f181cb1ba61e4c47b42d98fa61bbc14487d10dda0d4c147829506060bf416c89611292072c49980a311fa175c4af81a9014a078c0a185e885b31f4c37782d90d8a0e4216cc3530fa61bbc18187d10dda072c11d843d0cc20c1c168890105b224da21ec23b06a61f4c37783030fa21bb421e81ab014a1b141688dad128510f6362890e846f08dc16542ab887a25ea11bc35308de1f443768289055608dc238891910e21e440e188fc88e30a6414a842183ea21b211bc289057e0a3c139823706770a644384273853221ba11bc35308de1f4c37785830476070c1a98299052a21d4434886d15b209cc11b8748857f0a6443542ab86a611bc3e986ef05121a5c1478303053221bc17e8871055621d4362847711060c3443942ab8fa61bbc5e686c51105065e4cd8197120603d443b8439133613641ae83390fa21bb40d487cf0dfa1f1c2c181990d1a050c4ce84e70812113421086d508b611cc243899e832f072c4cd8877032e0aac145896285570a5c1554197834a055c43b898706ee065c38d8a591339065e0cd84570b061364346876f0f8e2c1c34f8977133a139c20486430bf2108438e80a50d5e186c238899e822304440cb89a70532072c44341978222065c0e582bf038624b215fc885056b042c4e44197822206940cb82b502ae21dc085899c856b0cec0cbc1cb022304440cb89a7051225cc14a82b4832f04440cb82bf13490ee60e3892c857f0a244b8823183ea0afa0cbc2310676065c4cd433b85960d4c14c846f0f8e1f54303887c84630cec4cd8903067208c43e3894f077210e60e3891e87731f543aa8cfb12c50cee19d83b88793071c49143b98512259c0fa83b7852a24f219dc35306ea160c23787c70fa21f4c14482950faa1bb4377860707260bf40e3833b0cce23f219dc4d90e9206a405a871b021e0cec5768924867724643fe8a9b01c620ca092c1691d19044608881251336071c165c29910f504960888125134e0a640e38886824b049416581970b060dd414c828f10d221d44378289052a1d2401a887110da02946e88272824b071c088c12502210c664d382d38532221a165c9a504970a64442419790ee03d44814125824a247c49788f7125a160c1ba82310e9200d448b8289052a029468c89191ba22452092c1250496265c4808987132a160c19c82310e92065c4a68295014a25846e889368497092c4ec89a51222054414480a5016e25c44ad823b1b5a0afe14a89448497092c4d3891313960a3c2c1805d12ba1d244b9823b0cd1092e125899d1206338c6dd8338824b04941bf82bf120226344c3899512ea150c67142bf89d20afc4d2891113062f141a882ff15150afe1258977133a10e4583424b89b20d4c396865e824b269c48989d9024a143c15f4111937e266c4e089071316248c26e824b06ba0dd4274837b12a60a2439683c91376259c59c87a9137a15f42f382cb12f61cc408880a5127a0c1447142cb96060bfc19d89b882db0edc1dc8436829f0c640b6408b86c6067c1c28319053a336c54e82d30e7e1cdc165808b029d1a860bd82f480df0c740fe806e85b308dc0d5414f85b2053a343c07b02590d66147895284970d641a9872d05ca092c3fb46858b4e1d8233dc8fb07c6253233ac99d0ce70a3c4aa4671851e245a335c28f12050e464ad895907222532334c295014a36b44a3466783ea23e22cec71b153605a43c4455b870639522a5c16919fd149e027855a87530ddc1d441f18a4e07c2288c5d10b390b2e165851085db0e3c17642f185e22cfa092c3730a95014e029812481870d4406140db8ae6036a138c37304e10abe1c482ae88ef0d8c23b465f8b062ce2071c13101c510f61b186c1087a078c193465586c610f2140c28112a9192614489688c8f0a244b3464192de0c1c4b0463f8c02182c01745599a9e35b41ea8d3c832b27bc2ac81948c6b09f43d1421580060854199443d8f9210f22fec7bf0bf9177e2ef85e1010d10f6651843c8283019c0d681408c4b017443e42b9874a0ae2310c6110acd15be11d8b15047615bc0fb817906e2141a30fc10b135504ee2c6894080b7016c09d42158afa085230ac5a712d1184e34b84d08c23147c5724603878214f425741139926044c63545fd89da094416b41179926045c61a45e9886a36b22f2c45f0bc2177c04445e18076121a2efc05500b2323a200c0330782157420045d791fa))) (q (ReplayFast.packedGroup 6 0x7062078020832f18141cf41938b22005a020c33f05420102078c0f10b3906360ea81d700d105de2d383aa82df0d741ad88fa82d7138427289c482a71174240415188ba3364628413185120a0c4a74111920218b448640eb81d60c1470340eb926e0c2c4ba40e392020c1447c40dd83f6083a05bcb6907c5004e00989a681670d74108409b860a264a037c8fd07de2422036c1e31b5a1624124843480bb037435f400981361b34004402d8b521852004c09b001200b402e894f0506258a02ec359005a0a3c4a4828710de0a0402e81c7122d00b6016899b129e161c0368877016601bc48184db02220702037c02d00da21dc4cd81c30d86247c4d3831b133901b6016899b129e161c0e5890309b6070405b87150dfa0e8c4ce402d8d9200b40e58010805b1b0c1ac8011051e0a544ac88fb12ba24c401681f50cf500b61a8874d0e9e1c6c3ea871309b607040c681ab005a038a008c28f04e50026008800902dd01460e3892a8023026c36480090022259c144899a8023002404d81310022269c4b18013123e071c43b80eb1339004e4b183ef1339004600881cb0169004605a8011087a004c17e828902ee05ac028829d047e01ba028c2fd02ee05ac14e8b0e802713a414488fd12d20d441954011851225ca004c011002600244cd893d052621ea004c09b0d86004400980090386014443b8557134d014614c8019852a21b2008c09b0d92004c00c809b00a2004c03681c3002204ee2ab8876802301b40e186c303ea0aac09d8011057d04ee14c887c802313a420485a719c600443ee83b3062100462d3810b0ec205a40088e3480db1b0c18c40518026002400cc2cb1335004e00981cb00120edc4cd40138396026c36180091336270448389b709ca0d440fa85a71516262c18386c91379004625584af08ca27d2004c09b02620044364801900a200ac0e886310476067c1c481ff06d61a542ae81970b1a11fc10283710896178c03680090276004c157406d87fa12a4041819305e901460e88389033e08ec1b5869507f6101402c805109da0ca43db825104d61aa42fe848d02a2326422b8877110e21a40e282ed00d905464d189d7121e220c17681dc80a30e2411d836b01061534028800908fe0dc41574051847636dc13082648033026c09880110d9205440158153044200642b4402b86d6164c290827480330dac0a983fd04761a540cb858d00a200640938dec8033006402880fb01fa00ac279802080a3006409680651aea13cc0284197847608a41324019843200620a9c12b010a1844318415182a2026a036c4db00d905461fd84050252021413b877a8023004405a80110d9203fc22a8151032e04ac0a985530a82079669d8d6107da31320cbc6c90a8211540a985531ac234ec63883d3083e35346b585490d5235c43328d6e82a73ab44d1415181fe1b240a8812b074e1b241b5856711d2164c13a41518c4203fc0a88153067e08fc2db83bb0d5211fc16d812d00b20b3427a864b1cd5054e1b5826305b60b0409641518052054411f85b7032e15620a8c36b0582098a07fc99905122592008c151059e085436481d102a6140427b80ff002211d42a68541005103fe11d838903fe0dac34a8db704c6010407f8e8f027604fc080803d03ca15b40144153871208541b58153002211d46fd82b10051054e11d81ff05b20dac34a8db70aee163423f856702a60a9416883231a16345468b83eb059d0ac62b685670b260ac20a8c3390a82071c0a8836b0476098c74782c107210ce636483390b26159c1ca43298652156c1934395838e0dac1ca8151814a049c095827702a20e9e7478028872b08ec13182c1025a0b6c1c8433986d636dc052827511d208ec13281c70d92049c0958277067205443bd80288673078c19c4391825a00a407289b5124236444d54339814a049c095827706460b44747839502a3266448289b5124205444c4422590ee220c443822510e50b6622a845710f10b3e4cc82b3853221e20cbc1970c2a25ca155c44d08ae21f2125c903046f267c0a68976846325ac144899e8443101429f83fc83d326344ce8307138d065e2d585a9139505de4b1846f12dd05be0588933052a258a0b5c64112c504c6361809a816b02d419d8962816b0a24145887681630a2414289388137026c09880b50162254c2c281cf10f614340b540b1813604c405a859f039e07342c180df01621d24110886881c71fe4087826f038e245c54d883319c6038a058c16f016602c447d416f90d202dc43740b58262073c05a816f0392248a0b7c87b0d8e2704073896715d205ae0e6890681eb072449740b58262073c0b7816b0262073c0e68177016a23f40738868816b03d405a417782ee1b1c489417781ea1894438416b8262073c0b5816f871e07240ab80f510d505ae11d8381026205ac5748b0d0f8e2c1c0e682cf11fd05ae0e781310d8e221c07a81cd122502d6274858306ba0ce43a483a70f8e1f4405a87fd0e361f543768a9b1066338c07188b482631b1c4ec89bf039e22140e4892d06362722088c7150dfa17e44ce409b822204c44d2809b04960ee44df8231032d026e4d2824b0772269404d80ab851e256a04dc9bf032e269412581cb12220d444ca836f103e26fc4e48409089a139c36289d5060e0f8c0f483a904e21d343a880a5016a02ac0b5816f0e36) (q (ReplayFast.packedGroup 6 0xd218bc3db00690c461ec8034861f0f5c01a430987aa00d2183c3d300690c161e8803486030fc401a41fd8aa600d207fc1fd01fd0be61838a94855b0c3415641498d060522160c38106510aa61a082a8851b137414642b387160c12149c0690b5d03ae0758301127109961f2803484bf11242608444848b3a3422f85b2842f18ec28441fd876e332424c8d7a82c7357c6ab8cc3095e125426240778a7a01da07fccc11aaa12546ad403b880a04d401d80ff10a20574306816314b601220b1c25f06420be470d40ff84be04d407f831f02c503fe09a80ff02c7070c44840ff81fe19140e188de81ff070c3458055026a00ec01081a31cde07f40b183a301fe099c30483c100d2099401741fd80aa39bc345825f026a00ec01083650526140c0d181fd042e091431f42938c16068c1e084a50c7e01a4132c41109a108462df864b0bba33fc207851a81e7011c07941df99a210ac256840d0b9107063018d0083570f8c091418186fa0022091c123080a00d2090c4550069046e1da8034822b0994440409b96a6045404d89a2822b0c3c18489868227044c08d812118a903fe2ff83768053100c014803481bb174468a40b389ba0d7438987c9016606ac3fb84c7042101b608a848a806b00d44cc81c9124201b40e7861f10f101b636389b4806b03fc361800905120acc0e38035140a06044828a6b0582213407f810f071e29a40c3830301ba0a5417e8a6300da0eea0c3c28f0e9a1d3c38d82048303072c1594035851e00d20afc19f0d2e384c0c081870526070201ac29901fe00d40e58878806b1b0c01a40dd8a3a0e5201ac90502be00d43a789b309ba077c45b889b04760a544538311119203746d6431181a20e520efc15f124224141a88da3058201043a98394806b24144d9815f03be0664490831106e600d2188c2c1008225e201ac57b0069077e3e4826d0bce1fdc2be87eb116e226c46e82050e361d3414a830308fa229c17e81df119108162738373040a14e20afc299038e21e207fc0ff1369047618b811c81ff0acc00481c7124210040cc83510d1e0dd44d586070fb208cc2d3828f021e0e3c6c8876101de03b41ff89b301fe0c444a84145828a057a200c1cb12090fe621d86ae810f021c046805907f50fde1b08af10a3e18c2020c04100110d5618985c506a9071619185a102c2071416a8ca687eb0da459842df8b220b7a162c31705890f8e2b482210ad90f262e083c91a56173469443c98b820f242e38d268793170c2e043bf8b2a10ba1dec57908550eee514828914310c06075830112ed0b261648d12877326944bb85f7133d01761c3805c86170c2c4d043b78922124c667406380c6340a1d4c4dd07550e9e1ba878a8747117c2338162855b17c41a9830304e20ab43a7439f95762e621cac6c513610d562e88d78867f139c13842e18a42185a0c2c4f703090ab625f8cae80db033c036422b8a220eec2e585d31b01083e1978838837308ac42c40bf86fe13a405f87d90e3a063c0dc8623024905265a588e8823308ec5928db68187194419f40bd856e04d46f7889109e1024e08c827e80d31a6434d802e806b13741a9868d1732238c06180350e9a1d3c2bf85830e2622d40a482ad00d2024c05e86fb05120b82102c20f037107fe1aa860683cb36ec303404d86e613741a88b9904e201343a6412383fe081409181e507d2350a091c3f516f5045e08b811b0246309a027c369009e019c13143918512231a1bbc63d043509ae271819b02a31a3426a815082a712cc3e0815284cb0994135435b94b60214200835b04b10dc60678dda856b0ad4496435b8ae636221acc28b110d0d564f48adc828b1c4c1aa878d0466051219fc51b09590ce61b181e303f214541e641738c5e05cc21b424d881a093219ac291129d0cae15186a0865308ec1b08ddb066615aa135c26b11e90c6e26184408623033c2cb836b1b6d004e009891e86170a244b642f38d7212b2026c04d0e9d06a626e81a882a713540a942a997fe0bca063c0c705510af60cf82bc84ef04fc13b423d818a08f2182c27d0add0bce19f82f285eb331c6b484931aa50a363e387d10e361bb4146404d8e260132146c1b9009b1c6c346819b0376063402641a986ba1c4c3e4847b035109a6147828d1149010634b838b053e0d8c0678041066607aa020c3630476033c06082a904d215dc020802085b30dfc16c42ed85da24c414a894e85db0a3c1468938848319c448f40fd86e60ddc4c340fb8e8a0ff2060c24101f6103c0608e00808303f402042db8b0a1d2216cc377132d0b3e6fa82ce832713dc27c8192859f36242da42cd8532247a165c295051a253a160c28f12a105960b289a6857f331424c8d4a856315742b1802e855f005c2c8802e85570a5c146886e855308ec1b183f8854b268414789568543018c139429388be2b1a143c17116cd060e0c185a4823f247c2758986809b013408f81a8842b08544b142818a022b3a13bc5e3055109ce1de881d0c7109ae31588d484cb189c31688d28117022c0b2c165130d07a6330838f03d10986147895884a30a3c47d42498a9e33cc277423d847a1ed211fc307129908663e48334842b0a3c4a442118afa198a107c0ed009a0ffa0ffc1ff040b08141fb81e4840b0f941f883f3188107fe5d48c4a83bb117c30941d7810a04b20eac40d0065) (ReplayFast.packedGroup 6 0xa440ce836903d60e2c361869703ee07d411d858f026e019c08c8e24852306741b481eb03ea0acc24b81371c4909ce0ce84ab04e61342145c059103900de01b879a850b035c28a842e850708ec6528db684f7061c5e6420f8ada01142b341738d6205da0b6c4df02da12740b9849a82bb163c0ae8043007e083a13ac1230a3e06aa139c05f1bf90936712824d05ed09ae16782f308ca05e2050c0a1013210a2130c6c504c109a614c8390812b0254134886e84a312e4174421986ee0c441328c3a842b15b40228dc484272a7c09941ed86de0cf2090c36d008a15b2026c4e70099047e08d8d54819b15b40228e32818f0a541424045808a158c747822f006b00d469c8c3d068234ba01ac0c7006a0c3c6a540c7988a0c1c62540a3818e236414488c480e3028c16a406d8e821dda022c06d0a3e148c0048bb9019a01142b18071023e17440f6842e823f0eec12889f080e3073c036c563023d01162b183bb076a011403686cd11d901b60e780458ac60eec09083b50ac201c446b804511ca00ac14788b8808b147c29084f7097a109c217840f11da23ac6d98b81008a2e5403688cb1bf6239c2f983d480e3084c2b183bb0242148c28f807115122ee41478a5e80e3147c2b184f7030201c46fd81f7026101c61dd8071051e0a24528407183ea012c2e880708427158c1dd81210a3e14844d28a79030209d42178a570d860cb41988dc1024e09fc1418a6480e301c4182831f188501c669a83951891011e02380708417072c4844201839623ea0f9c41318f21afa0f8c77b053612aa0ddc24b02c20d1c653419b86a20d3c47d40b9854202e4139418d838e00240e481c3031a082c481829910d105560aa8212831b06340e38884831b072414c89a482df107431c416b815e0b3443540af839a07240b58909124a02bc4aa80e78d9a272436380f502de039c5748968815f05ac0e689090d9a272439284dd0fa21bb4057816f839e21f20b5c16b039e07240e6818d03361614123816f0b4e0a4443583a910d1063636381cf039203d4366818c82d7073c0e481cd0012066c2d381bb0d9a1064367816b10d621a4441888519f22c1426e835d0fb2086443f416b8392073436780090d9a10641b085a702d6114c08588f7125624b435987d90fba1f2437587f70afa07c4565818283e3111c2038426837721bc085891683371b1c07a418f84760d8c3498338826304c410a418d856a22120bbc6c501eb03d44d382d302c7058c0e3892e82c703d44d3816312ba05dc0c089d9021e0a2414a8973128e07d40a2417781ea0c620b1c0f5051e269a07dc35b010a03ea07ac0f512ba073c148888681eb05dc07a816302ef073c1ac897282c715f40e4892f00121b344ec81cd12261fdc3e3871b039e221c4e584e701d206ec3a482d9014a080c16040f58d9a27640e6891306c2376c56580a50e3a040c38287d304da058c07a800906e2221c16c86431395058e36689d90d9e0c544eb85f11309051611d8887039e072c4d389131396002444380cf1046061c14a8303128e36b4287411f876a0eec43e411d80220cd443b4111892e0022078c2f5057e12542488cbe81df035c0e840ed85320a5c49c40e381ae0022063c6df0516299a051c299068d025614b829105322832003c6b9000d023e163808f1a1e1264692408f89260b22037c37f00de023c04a81cf023e150c67c802d0eaa1c443a687c7073e22d204ac06f011e072c0e7811f12120fbc47e81f5052a23e2037c1cb012a04440e5809511fe002406780e300de07d40514095812a038c063897d07de257c0fa82951269031e1ae837f09d204740638a8b0d6e0bf4070c6550fb1031e00480cf005a028e14e8363066608ec0638731070607c4131409589ba0d740e781b50d620024067801312ee2674398857d02ed023e27486b105b206d400481cb011e200c4808b03131e26340e780b3017e047c3ec871d032206ec07780ec811f0d5c274819b0d1a091c07884dd039e047c051872d05fe03843a687f71516023c2f685f50e36063417285710a6a02540dd40f1839603c4088c1cf120503c60e580a30e9a1f54671890881c7002406781cb02220dec0a2890d11fe0a2447e823b1b5a038c078874d060505161a9872d00122b843fb4111839624044ba8363131a0fbc4b08acb0fb2338a076ccf9031e0dd40e580ed0e9e028c671898c81db14d40cd868d0f9209ec08889c3121603b42d684dd028a09b2088c623001202cc7468110823f058c4d1811f0871058e0048181134a072c48185f116060b8c4cf41538776267208fc1cb120606044d281b500122c0c4cf80b30d8a1f6438e89a719f220cc05f85a301ca004c4d08deb0706047a0a5c1f302c5021e0438122820b119c061409789c613741b9819b06a61a343bb815304d6117425987c70fa2052c082871b031a1bb426981bb0206025c10084170ed50ba62df82de82a7054c628410585d204120f9c3cf03e635fa1eac3d507ae34fc1838d6687af0c441828d4687ab355c69b82651aa10a1e1b28286879f124c2488cd2850b0f3c452828511810f3e14b828b142d01c61e78070875b0f3c1d6403587da00d21e9c55500690f461f580348777114401a43b7896e00d21dac45900690e561f4803486fb0f9c01a437787e600d21b2c4b500690d061f0803486530f7c01a431f87ba)))) (q (q (ReplayFast.packedGroup 6 0x4c00781cf000606046b083b706ca011448f899d134a267c4d081dd0166117c38e83af12c601041c589770be217646b7814300e6092435f404580060d941db800f0302004c1448295008a24944e4896906e60104227897c808b06040228041123200944b840458012033c0c08045125a246c49385f105c501161a8800909ce00944c189cd13a225141868b1704e214dc092402586e6139c1a884dd089e013414688468027003c35881770012073c001801d04160eec00981cb120623ec4878181019e0ccc0fe891105120a540e388fd11f223dc6b08041162e0edc1b288ff1216243415681dd0a6e152a009c1cf0089003e0e7800f038e058c0128013008b072c335402583960092009c201001f071c0b1800f039e004c492899d00de19ca009c1cf001e0d740b18199038e1a3c001801d0012043c1dd80130b0a01141ba86070b9e1f643ef82330e4608146b080b30352249a022c91f00de253a009c5a706ba13741d587f703ca247a007c1cf038e003c12081811259003e00e800302c6004c00781a505da01144d281f5133a169c1dd89870d92268c0fe86291ada371c6b84045833602ac339828f03ea253417c86c912b1003e0b184e9002600240c080cf047627244d285a71b220d4454580e5052a0bf44a2800f1b5a265417f8982804b060447b806f1221000e00e8025010a000c3bd83fa80070114012807b010a000c0098cb316b1000e004801d008a08ac2be8003004a04ac0e780810182080c02d866f0852146c1088cff05be1914368405b8f4619ba022c02500f60214040801d0012151c3c38cf50182008416781050cdd00c614789a2804b048c00ec009003a14ec01280cf006216d46fa83bc8063017c01280b10012033c1df801d0d8a0e2c447827d03ad009600e8009004a00c436187b1024e10ba018c025003a14ec00485b51bea15e4093842a804b0074058800900be03040e381cb039e0094042804503ae029406483fd0a76002408886c30f6212f43a286c300b6002413580c302d200c4130828f047d016e48189a505b6253a018c9ef0ce203f413884bf09ce238c4844025801202c400e81cf0396017c06081c70d560094111812d0222032437186c50d860e2c35c877f0dce12f43a283c3095a030c0b48c8301360c9c52a8b5103760a540ca8675067e2452012c01d0a76168c05881c70012072c0e7805b1c8201dc0bb86c50d9216d41208df50af21d842158169014a12bc15280f10596174447c874912890076058805f001200c42a0801d019e37ac0eb86870706082200ec00900be02c401280310196016c0e780a10039016e28f805a8143096412186d105ce159407b83fc803b009405880a10d92007431840a1801202c401280a081971b0c1c58ce504fe090c050c07f00b72ef41fe4031804a02c409483fc804b073c058805f038e002429f8745078600940728127006210a421784c7099a103428f824d005e058c02d85650da2060412080a11501016e2b480770d06085c10d805b05dd0096058805f0e8a0f0c1118009025a032401280cb01ea1a5c12687a30ac61dea065c05f0a7e1d1400480b10786088c096842308ce033c0e781cb038e1ac4120837f03b21c443a680a10ec205a4256867d0da21a5412c852d03b6005c16580cb051e066c1c9893101c707d416840cb839e072c004890312ee24e456e80fb133d02860e780a0816302c402f80cb0d62044400440b18162017c0e780cb038e0282065c0f502ee04ba058c1cf00be071c004810f1d1e02c41dd8925133a0a3c14a8955127e0604067861103ea2724065806f1c4a0512058cd651a9e0c1c69e40a18b4e24944ce828f12aa060403789c880bf017c29d81cf00121db42dc857901c610aa02fc009038e017c0e7810f00261b1436181cb0ada083c10a8121008a13fc29f8387014202c40c884a909de12f41d8859a816312bc18580f10512054a02fc00900261b140e381cf0396043c361813101c60efc10f805f00ba028400e80b0814325a43fe896f12c6246447e897112c20d4c13d405f844604b4050805f021904be1c58120823314ec3b68d890b71044629d82ce81ef147c03b8541009618c42fd83830d92059c033401382c6073c0e380f70512004a07bc1c7039e24644b1828f129201bc0c0897081c70024067813080cf019c2cd404f8222013c0e581cd03860da411d87ab04c6010c14140678a3e1494345404f838607d40e5804f032204dc0fc811903ee073407180670d8a1eac07b40e386d2374c11482270245013e09b81f902321b240fb834d06d208ec362863b009e04bc0d980e31b6e15dc28a858a825f07e40fb83690002374c1d285bd025e0d0c0a084a7005106ce1b4819d09a214b41d180670365013e0fc81f7069a072c1b4823b038606741138dd3079a013c2338df503b62eb453a413783f207dc0fa834d038604dc004819d092e16f46f783a319fe134209bc21d03d604dc08c81f90d920da40ce822f044e1a2c6e983cd0a4a035c2cc80690aea134210ec3690012035c6e98745045200a20f5c1cb069a06e41168745005104de0fa81f7069a0da411d819d098e132413b834904f2149c09c81108233073411d811900120974368411983ea072c1b481c3033a1a5c1c581eb04ee0bc408c81b3026e0aa410e82731bd5087634b821c826f1a5c10e8e248233) (q (ReplayFast.packedGroup 6 0x340b986c3048e02fc001838f051208c413480a3012e2232013c003017e0e3c14480a300820a1c45f4019800614ba008c69514b6144c0ea8e12801b03d400881c30006003443e80bf0032000c2d3835308f20bf4147860706ea21bc43480df0a8621ca00cc00311090036001800d017e0e3c14780190d9221bc1af8db30b2e10bc6c484bd0066121c01381c1044a220200cc011021202fc14786070fba1bac3ed86e909ca169c34a819f001a006407286c900060eec008800d017e0e3c437835f0b2e08f42988081085a031c2dd82d10646346a040c00302d201e40bd8881022a038a00cc00307760dd41c780d101ee106c2038e128023044407a800d000602fc00884a301b100460408010801b000c05f838f01ea003400c811d017e0204001887f10fa21a40ff88728103000c027886b10fa060c6c840198006003405f80f50022020406b886b10fa36440c18dd100310206001800d0219004600880be801b000c00680f5010202fc43e8003038621a41a888830c0e169c272828f05f21f64545828910de0cec43a87c9061a08ec07d80c910e502063648003017e070c434887f110a2c0c147887310de1804040832110fa037e0708606801b003407a811f01be0424001819d017e0e3c1478d910d0a38d40c1886f078e013c07c86d0823f0034088c003021b18dc05f40d18236181c2d387dd0dd6097a006c003110202fc0e1810d0d920344006886900060e3c1a880f509c233a41d387d905fa1c4c43f8885023a2b7432a8872801b000c006829500061082086c10d01a202fa087c00318c1043608680bf071e1b4400180bf051e21bc2cb836b057a36dc29880c50655043600180bf071e1b440cf85170cb20454147886f1b66165c18983550ba216ec6e18dc11a3e0e2411d82b90c390426001887c802f0d9c14e8695040623445368251002d04160c5876681fb07f4090836503e6047a05fc00310ee1b1c00186cf110602bc00181c901ea1b340e68869110a21ac43e8ce30fb21f2405f80fb800621a443f8777110903de1dd848281c70eec08d831b0941037e001886a8023000c00840d9851e21ba068c003019f0a2443840cb881e01f2064c695034d031e1c281be8187000c3af40bd865e057202ac0bd0321011602a804481830e2c0c740b787f6003a05ac485091a118c56a4071800601c40a540b3931e267c05b890a8163000c22f85de8073048c00180090cfe33fc21480390371028634480959d1e003a049c0030211023600180b4810f000c28c408580060742040c003001200ac436407f8006109203ec08300fa008203bcc2d0856146c0ef865319fd019e2d08ca88097048c14583fa807f00fc5d080d88057012c015803480a7013c0e8404b80a6012c00180af0109014e106802b00a6015c28f842f097a0f2c255405780ce01dc1e584ef0851014e106805300560fea025c20d0056012c1fd820d00a7000c046404b8102015c0438053009615041c1809280a7014c2178429081a04a403f86cd0129015e28f842f00ae05f2040c0810142147c2988bb910b10286043821f05f5021e0bc81108103148c05082fa80cf01dc257402b8a9a3a3c015842f041a019416f851500ce10a420784c7041a1d143bd8123010e014436380c301020252043c7a301621b42033c429081a10bc106866f0ef60bac322806680cb14fc214842f081a142c3be402b8056048c10680390256021a015c02b00ca02c60e782aa80cb3a3c29f802b01622afc017840d0e8a01942968423023902c62af85210a3e1b9c21384bd081e08343a280650ef60bac05880c9012902c601080c300d60a8c36881ad0e160582015ce8f041a035406280b10a7e145421384bd1b12133c266850b005e00ac3a280650ef61bfc62e80c307ee1b42058c0cf041a048c02c88a0815700bc28a8bc8814310346c488a90851027624b81d08137093c0e84085841a031a01ac3fd006901ee29f820e80e7141458d406f89f62a62031c1cb0975017e28b808e80b714ec107899100c60ff2009c927113e2264009889c808704d40218020801b05dc316887480030d8411d82630002376c2be83810cba0032028c545059d013633e8cfe808b121c2f081350041009627f84f70c7201746f7400f804a003a01ac035043200d40228c3f060a311a022c035063e0e54698404185320a2444a4007898e33fc2bc8007095500c606c80df013a109a012c03106020092018c0310622099469940319a760c1c6a64025801e0ca41e88d2e803b068c6da401383da225a007c00f1a7234c418b8d42801f003c6a583091ac1003e182837d1aa9000e001800f0d62073c0bb8025002607f40184013804a003c3588177039e00c40128013001e073c001801d008226741dd8be1048e1b0c4d28d610b0a0edc1b28d6b0576267c4d0818508d6050c0ee845f040e1222020c28f004b004c00786b102ee073c0018025077626744e389550302272426e81c7124a03444be80410c91009600786b102ee000c01281fd07a625644a18051001e1ac40bb818113aa073c40c89a3138e004c0878289030e01144b740258026003c3588177039e043c0e38025138e25644d1892b10320604144829513aa25bc4a18187008b01040718302804b00740e38013001e073c0018045122e25544a786c312b635841db8024808b007400481c717c2) (ReplayFast.packedGroup 6 0x157c0348045042e01340158065084e07ec51540458d1207240cf81bd03121294268840d008a16c4075400b8012067c005805b00b2384c206817f048a048a02dc0a1001200ec0e181c90d92016c02fc99f134a2c0c0148977129e08e4300805f0056078c49c405f82ee267c4d2898716062b0c4bb87d90e6a0b5a02dc05b153e00d47028122807706d40ab4025807619dc52d40238d92008c0c680128047004c00d81b502ae004c0e4801b00461b244d240238026072401e801b033e017c08188b50046009411b84dd00521a340cc84df100e253c4cf836308ba051c03787d90fb61f240a786af03521ba43fb826d130e102c2c085eb02d901be0bb86b1068a059407c896280bf00a434e8013039200f400d87110e0a1f543e9826d0bce05dc4a7808b077100ee52d82b71d1a1a0c01d40138036004a02ec0f1095e00f2001c003098900fe001803e80b7000c10940598006179202ac0031b2900c60018030800f044c0034053800605aa025c0030f5501260768006808f000c08e403b800600ea022c117000d010e2588006807b000c20d40378216001a019c50d000d00a621f8006804f09540034025814e001a011c0ad000d00860748006803f000c083401b8532001a00cc453000d004e00981cd0032000c09d81768033004c0e689a28027021400986cf1255004e36789c7001f001c363810b01e900360ce800c800f001c004400d91a2013a003c003017e0364001801b000e0034007817300261b0c05f838f003e1e8c00c878300b2294c5a586bf011204cc28b803d07ea2d540e24019801a001c00781730031007e007800703dd006e007800d000e33cc0b98059003301ec091400f801a05cc0018013000e00343618019001e15b40908149066e0c7416a83d4801f001c0074019800e02dc03f80348027001c0098019048a0f1400f856d003608d401a401b801a001c00c801f0026033431c8b59048a0f140018881017e0e3c28b8191011d00660068173000602fc1c7800d000e004c00c8881003600a43ca80b903e60e1c1c5802680371ee400740198006099c746854f1bf633cc01286390139004e003800d017e0e3c00985db0036008432685150a620a1400c81228043001c009801b18f2003a00fc1730019006e33c82148027001c0068173042a1aec009401980061a040e8401394b607cc05b4007801a02fc1c781730026001c00a80190d76107442f81e10cb6118424240198006004c00680bf071e00643738485091a0e6c2ca846101b618e43d540198006003400c8e25019e02fa00cc0030026001c00d80bf071e003400a888102e6012c08c86ab02f211843a2848707fa02a4024805e802b005400c401b89ee14843374019870e087c35f83a100ba193c20e85150a421b9a00ac003010e05cc3618697002a074405c83fd07f6046446880b503ea2b9a00ac0d70c360e6c027828100e616e2003c0030026003434b80bf071e117c15b801d000e19441a5810500c20742003c0030026296c15b845f017e0e3c00381d10f56015430d842f017612b2003c003017e0e3c00681730026145c52d82b703a61a5c0438e1308be007423686c3048e10540da838d002a006435c80070132153c1cc802102be030c02280430c32008c298827504b60834137801b186200dc615401b803631a4648809101e61c04023401b806e0eb463f8c5b0eae024419280f28033117c31c85371a9214841e4401588be055409a824f04a60bcc05d83c88027003400a80130f46006400640138026003400a821f077e017400cc6c30101004e0018881002a014c00d81a1001a05cc34b80bf071e004c2808469074237a426880b7006a076c0378235021e145c06e8d228027000c05f800d0d86035c00c8881002a087c02981a1071e05cc34b802b00261344203801f056205bc0e8401f8006222445588ad116622c40cc84df02a1004e00180d71102005410f800d02e61b0c05f838f003e13dc02e805b07160e34019801280b7005400686bf10be107200fc515097900560018053003600540d0801f001a05cc3618697017e0e3c35c86bd012e028c06b809b1102207402d80f1015604e409f85d300e20b8407f407180e20d8c12b81b08157000c029801b017e0e3c00686970d72028c06b809b103a1b0c0b986bd012e068468e80b710be0464158829f1c420b54055405b8006006c40e80150342016a04dc003013502ae001800d0d72006c00a81a102e6220440e814b00b704f468e80b70562016a051c00d0d2e1b0c0b980530d721af404b83bf0156217c2a283fa812f096c153829f0b41014e00180bf001a0e3c04b80a3018e10bc1df8e3901b6096c0ba8052818f000c05180bf071e03ba051c00d012e1af40b980a3017200d41fd87bf018e035429440c7885e10a4065877e8147000c0e1819f001a025c35e86b902e61b0c05f838f01320084217842901b6001c12d818902ea145c0e2402181aa031401080790ecd02661df863301aa0314080839c812f003434b8097003a02640888639014614dc1df859501aa010403c84ca81470e340b9841d0172217c01a807d0f7e15a40be83be8133087c00686c301ae0efc04c4097801a131c25e84290b2a035c04b863902210266006805d010302fc00681730006020204bc5370585020643f8885110607b443a40418042141c04c8c2c8067))) (q (q (ReplayFast.packedGroup 5 0xa6028800880430084013c0010061008600980010d621b44277805d00420094000800d00120214120891d01a6035c1df859700ed0096000818900750086006800100161394254845b04ce017434782dd06f218a435a8bf11aa61f6400d8157034a00840de80b3193a135c1fc4021801a000448f401f802602542a0820e802f067c00ac0010026002404680470092006c0e186c3018206341dc824b02c2019a003c001001a006c48f4001801a002c05781cd002a00040e488f70d8e1b341cb892501ea24b400380190a66010c49381a90cda1eca000c00d002a02bc1c786cd0392055c49685330052249c48b8b03123600040494015801a072400a8927014a003400581cd11ee1b34036892c802b00340e688f7015e1b34299892c8023004c1c280c913f2005c04f801e801f004c008400d801e0094006400f801e00ba006c01b006600343638902801b00cc01a80150016018c0e6802f0042139c0da800d032200fc0db871f006e0104374862319d900363618009039a1a5c00d8047001a035c1df8026802b004c005803500c600cc0e6802f00720e1c00480fd002a011a01cc03500c600cc0e6819d036a064401f80390083002c01780190036261c3158cc68073004c0da81910d222a4c01c403f82e200ee00d89868073002c3118697005e008427381b70e3e1aec374803909a20a4c59a845b10be127c1fd8364807300bc01084e7036e1c843758407007600fc1d98038807f00bc01084e70032111a01dc02f0042006403a4039805e00840da8433023600241fe840f00aa31f201ac033006a073400d80470d8600240e6819d01ae0efc29b8027009e05d471240278016004c01b89a50bde00bc00c8021036a024c4b18c9b004e096c30b40378036267a01ac033001206740ee81cd036a103c52d82b7009601840ac842f0176153a019c02f006e03d2008c0110c1e02c40d5402f805e24240e6803180362672017c031139200bc014895480631b34012402f81ce00960d281b50109004e330800b8026072400d800b1345008e1c486950b2e0d7c11d82bd097a02f4243401d82c2064c28982df1b1200ba005c01b002607244ce80130036008c004800b0d9200ec36281c9006a011405b83c30782014400e84fb005600940be8a2b006610ba012c013003a13ec05b83c107861b240e181c901060094019842f0062079c02084fd0a5500ce2be85150066253a012c0130392269200ec0b707821b2401281c3039201a40268083003a085c01c802f081a087c214803f00bd0076252801d00f1013605b83c302fa10a42638d2d03e101162b2855f0446015a01ac6c9039208846ec80350246) (ReplayFast.packedGroup 3 0x52001c017000e009c00c8011002a002c0008019000603d431385a7007a359401480208023000400880190061005e0cf80068023000c6b4400d8026176c30e85210245000e0058003091e12cc008800d00a5004600980010386002400b86d10022023401180468023000401b4003800e067c001801501e9000e00180070016004c000802d003e00841e186b10386002401480110cca009c2d380251aee12b435684bc8023000400986b10da200240cf8d790b4e24244c6815b0022270c0b0897d029a32aa016c00b0026000400f802107821ac416e862900121b440148d790b4e00b44ce81e904b2347c1918197055d)) (q (ReplayFast.packedGroup 2 0x5c00586d10006007c6d9836b000e003c002841c800f004c000800300161b446d98597000e06bc002822a800f004c000800300161b446d985db003e001c32b853d0a920fea003c013000e0004001800b0da236cc2ed802b0b2e070c00f842f018a006c49c801d058a01ac03e800c8017005c00380270032) (ReplayFast.packedGroup 0 0x12000402380010026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24080 : (runProg 6 (evenMask 217) (s24080,get4 s24080 0) p24080).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6621 := (m.poolC false [39, 58] [12] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h56 h64 h76 h80 h83 h88 h98 h103 h112 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u19 := (R u83 Z936 83)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u48 := (R u112 Z2435 112)
  have u111 := (R u128 (R u112 (R u80 Z2471 80) 112) 128)
  have u110 := (R u128 (R u112 (R u80 Z2477 80) 112) 128)
  have u108 := (R u128 (R u112 (R u80 Z2480 80) 112) 128)
  have u104 := (R u128 (R u112 (R u80 Z2481 80) 112) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s24080 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4071 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u83 Z979 83),Z5207,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z6644 u108 108),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,Z2976⟩,⟨⟨Z180,(R (R Z4745 u12 12) u76 76),Z180,Z180⟩,⟨(R u24 Z1203 24),(R Z5753 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2159,(R Z7085 u98 98),Z2159,Z2159⟩,Z3087⟩,⟨⟨Z343,(R (R Z4909 u12 12) u76 76),Z343,Z343⟩,⟨Z1415,Z6108,Z1415,Z1415⟩,⟨(R u113 Z2512 113),Z7553,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3382⟩,⟨⟨Z551,(R (R Z4988 u12 12) u76 76),Z551,Z551⟩,⟨(R u93 Z1581 93),(R Z6494 u98 98),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u56 Z2745 56),Z7833,(R u56 Z2745 56),(R u56 Z2745 56)⟩,Z3729⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z4115 u12 12) u76 76),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1009,Z5353,Z1009,Z1009⟩,⟨Z1945,Z6694,Z1945,Z1945⟩,Z2998⟩,⟨⟨(R u65 Z233 65),Z4784,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1287 93),Z5976,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2215,Z7206,Z2215,Z2215⟩,(R Z3180 u64 64)⟩,⟨⟨(R u24 Z369 24),(R (R Z4927 u12 12) u76 76),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1454,Z6180,Z1454,Z1454⟩,⟨(R u113 Z2550 113),(R Z7712 u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3464⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5006 u12 12) u76 76),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6534 u98 98),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R Z2786 u120 120),Z3794⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4288,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1082 93),Z5389,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1998,(R Z6842 u98 98),Z1998,Z1998⟩,Z3033⟩,⟨⟨Z277,Z4815,Z277,Z277⟩,⟨Z1343,Z6016,Z1343,Z1343⟩,⟨(R u45 Z2303 45),Z7364,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u128 Z3291 128)⟩,⟨⟨Z455,(R (R Z4946 u12 12) u76 76),Z455,Z455⟩,⟨(R u93 Z1494 93),Z6252,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 (R u83 Z2605 83) 113),(R (R Z7746 u98 98) u104 104),(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,Z3585⟩,⟨⟨(R u80 Z805 80),(R (R Z5028 u12 12) u76 76),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1799,(R Z6570 u104 104),Z1799,Z1799⟩,(R u56 Z2841 56),Z3861⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),(R Z4644 u103 103),(R u83 (R u65 Z128 65) 83),(R u83 (R u65 Z128 65) 83)⟩,⟨Z1141,Z5508,Z1141,Z1141⟩,⟨(R u109 Z2115 109),(R Z6951 u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3052⟩,⟨⟨Z298,Z4867,Z298,Z298⟩,⟨Z1367,Z6066,Z1367,Z1367⟩,⟨(R u45 Z2394 45),(R Z7529 u98 98),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3325⟩,⟨⟨(R Z508 u76 76),(R (R Z4967 u12 12) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1528 93),Z6367,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨Z2669,(R (R Z7797 u104 104) u108 108),Z2669,Z2669⟩,Z3641⟩,⟨⟨Z907,Z5079,Z907,Z907⟩,⟨Z1827,(R Z6606 u104 104),Z1827,Z1827⟩,(R u113 Z2934 113),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4079 u12 12) u76 76),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u83 (R Z986 u81 81) 83),(R Z5269 u103 103),(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨(R u45 Z1873 45),Z6658,(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2986⟩,⟨⟨(R Z189 u76 76),Z4752,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R Z5794 u103 103),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R (R Z2185 u108 108) u110 110),Z7089,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,(R u128 Z3096 128)⟩,⟨⟨(R Z350 u103 103),(R (R (R Z4913 u12 12) u76 76) u103 103),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1422,(R Z6130 u98 98),Z1422,Z1422⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z7688 u98 98),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,Z3417⟩,⟨⟨Z557,(R (R Z4992 u12 12) u76 76),Z557,Z557⟩,⟨(R u93 Z1593 93),(R Z6502 u104 104),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2754,Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4128,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u83 Z1019 83),Z5363,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R (R (R Z1972 u98 98) u104 104) u110 110),Z6773,(R (R (R Z1972 u98 98) u104 104) u110 110),(R (R (R Z1972 u98 98) u104 104) u110 110)⟩,Z3006⟩,⟨⟨Z255,Z4790,Z255,Z255⟩,⟨(R Z1304 u81 81),(R Z5992 u98 98),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2236 u108 108) u111 111),(R Z7269 u104 104),(R (R Z2236 u108 108) u111 111),(R (R Z2236 u108 108) u111 111)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u80 Z384 80),(R (R Z4931 u12 12) u76 76),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R Z1465 u76 76),Z6198,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u113 Z2557 113),Z7719,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3489⟩,⟨⟨(R Z694 u16 16),(R (R Z5012 u12 12) u76 76),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1729,(R (R Z6542 u98 98) u108 108),Z1729,Z1729⟩,(R u56 Z2796 56),Z3823⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4359,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u24 Z1098 24),Z5405,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z2002,Z6851,Z2002,Z2002⟩,Z3038⟩,⟨⟨Z286,Z4828,Z286,Z286⟩,⟨Z1349,Z6024,Z1349,Z1349⟩,⟨(R u109 Z2323 109),(R Z7377 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u128 (R u112 Z3302 112) 128)⟩,⟨⟨Z476,(R (R Z4952 u12 12) u76 76),Z476,Z476⟩,⟨(R u93 Z1499 93),(R Z6264 u104 104),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2615 113),(R Z7761 u98 98),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3595⟩,⟨⟨(R u112 (R u80 Z813 80) 112),(R (R (R Z5034 u12 12) u76 76) u103 103),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,⟨(R Z1814 u103 103),Z6578,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u56 (R u24 Z2847 24) 56),Z3874⟩⟩,⟨⟨⟨Z147,(R (R Z4733 u12 12) u76 76),Z147,Z147⟩,⟨(R Z1145 u88 88),(R Z5543 u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6982 u98 98),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3060⟩,⟨⟨Z309,(R Z4877 u103 103),Z309,Z309⟩,⟨(R u83 Z1391 83),Z6078,(R u83 Z1391 83),(R u83 Z1391 83)⟩,⟨(R u45 Z2398 45),Z7534,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3333⟩,⟨⟨Z512,(R (R (R Z4971 u12 12) u76 76) u103 103),Z512,Z512⟩,⟨(R u93 Z1534 93),(R Z6371 u104 104),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R Z2676 u120 120),(R (R Z7801 u104 104) u108 108),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3647⟩,⟨⟨Z926,Z5089,Z926,Z926⟩,⟨Z1831,(R Z6614 u104 104),Z1831,Z1831⟩,Z2947,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4092 u12 12) u76 76) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1001 24),Z5318,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u109 Z1917 109),Z6668,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2990⟩,⟨⟨(R u1 Z195 1),(R Z4760 u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u56 (R u24 Z1217 24) 56),Z5899,(R u56 (R u24 Z1217 24) 56),(R u56 (R u24 Z1217 24) 56)⟩,⟨Z2197,(R Z7118 u98 98),Z2197,Z2197⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨Z354,(R (R Z4919 u12 12) u76 76),Z354,Z354⟩,⟨(R Z1437 u12 12),Z6146,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u49 Z2525 49),Z7699,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3451⟩,⟨⟨(R Z561 u76 76),(R (R Z4996 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u24 Z1617 24),Z6510,(R u24 Z1617 24),(R u24 Z1617 24)⟩,Z2777,Z3741⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4216,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,Z5375,Z1029,Z1029⟩,⟨Z1981,(R Z6829 u98 98),Z1981,Z1981⟩,Z3021⟩,⟨⟨Z262,Z4796,Z262,Z262⟩,⟨Z1322,(R Z6000 u104 104),Z1322,Z1322⟩,⟨(R Z2241 u111 111),Z7311,(R Z2241 u111 111),(R Z2241 u111 111)⟩,Z3211⟩,⟨⟨(R u1 Z408 1),(R (R Z4937 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1486 93),Z6210,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2577 49),(R (R Z7734 u98 98) u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3512⟩,⟨⟨Z714,(R (R Z5018 u12 12) u76 76),Z714,Z714⟩,⟨Z1736,(R Z6550 u98 98),Z1736,Z1736⟩,Z2828,Z3843⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4553,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1109 24),(R Z5423 u103 103),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u56 Z2036 56),Z6876,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3044⟩,⟨⟨Z290,Z4836,Z290,Z290⟩,⟨Z1354,Z6036,Z1354,Z1354⟩,⟨(R (R (R u109 Z2328 109) u110 110) u111 111),Z7390,(R (R (R u109 Z2328 109) u110 110) u111 111),(R (R (R u109 Z2328 109) u110 110) u111 111)⟩,(R u128 (R Z3312 u120 120) 128)⟩,⟨⟨(R Z483 u12 12),(R (R Z4956 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u29 Z1503 29),Z6278,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u56 Z2633 56),(R Z7773 u104 104),(R u56 Z2633 56),(R u56 Z2633 56)⟩,Z3617⟩,⟨⟨(R u80 (R Z824 u76 76) 80),(R (R Z5045 u12 12) u76 76),(R u80 (R Z824 u76 76) 80),(R u80 (R Z824 u76 76) 80)⟩,⟨Z1819,Z6586,Z1819,Z1819⟩,(R u56 (R u24 Z2856 24) 56),Z3878⟩⟩,⟨⟨⟨Z164,(R (R Z4737 u12 12) u76 76),Z164,Z164⟩,⟨(R u24 Z1158 24),Z5605,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2144,(R Z7010 u104 104),Z2144,Z2144⟩,Z3067⟩,⟨⟨Z320,Z4887,Z320,Z320⟩,⟨(R u83 Z1400 83),Z6086,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨(R u49 Z2496 49),(R (R Z7539 u104 104) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3351⟩,⟨⟨Z531,(R (R Z4977 u12 12) u76 76),Z531,Z531⟩,⟨(R u29 Z1555 29),Z6378,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2682 49),(R Z7806 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3675⟩,⟨⟨(R Z932 u81 81),(R Z5140 u103 103),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1835,(R Z6621 u104 104),Z1835,Z1835⟩,Z2959,(R (R Z4051 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4109 u12 12) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,Z5330,Z1005,Z1005⟩,⟨Z1936,Z6680,Z1936,Z1936⟩,Z2994⟩,⟨⟨(R u65 Z221 65),Z4773,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z5958,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2209,(R Z7148 u104 104),Z2209,Z2209⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z360,(R (R Z4923 u12 12) u76 76),Z360,Z360⟩,⟨Z1443,Z6156,Z1443,Z1443⟩,⟨(R u49 Z2530 49),(R Z7707 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3458⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z5002 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6518,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2781 u120 120),Z3769⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4265,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1065,Z5381,Z1065,Z1065⟩,⟨Z1987,Z6833,Z1987,Z1987⟩,Z3026⟩,⟨⟨Z268,Z4804,Z268,Z268⟩,⟨Z1335,Z6008,Z1335,Z1335⟩,⟨(R Z2266 u12 12),(R Z7346 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u128 Z3242 128)⟩,⟨⟨(R u65 Z441 65),(R (R Z4941 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1490 93),Z6218,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2589 49),(R (R (R Z7741 u98 98) u104 104) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3547⟩,⟨⟨(R Z747 u16 16),(R (R Z5022 u12 12) u76 76),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1783,(R Z6558 u98 98),Z1783,Z1783⟩,(R (R Z2836 u103 103) u120 120),Z3854⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4592 u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1128,Z5464,Z1128,Z1128⟩,⟨(R u56 Z2049 56),Z6918,(R u56 Z2049 56),(R u56 Z2049 56)⟩,Z3048⟩,⟨⟨Z294,Z4856,Z294,Z294⟩,⟨Z1358,Z6058,Z1358,Z1358⟩,⟨(R u45 Z2337 45),(R Z7522 u98 98),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3320⟩,⟨⟨Z504,(R (R Z4963 u12 12) u76 76),Z504,Z504⟩,⟨(R u29 Z1508 29),(R Z6362 u98 98),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2662,Z7783,Z2662,Z2662⟩,Z3633⟩,⟨⟨Z883,(R (R Z5056 u12 12) u76 76),Z883,Z883⟩,⟨Z1823,Z6594,Z1823,Z1823⟩,(R u49 Z2895 49),Z3882⟩⟩,⟨⟨⟨Z173,(R (R Z4741 u12 12) u76 76),Z173,Z173⟩,⟨(R u83 Z1191 83),(R Z5717 u103 103),(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2151,Z7039,Z2151,Z2151⟩,Z3080⟩,⟨⟨Z325,(R (R Z4905 u12 12) u76 76),Z325,Z325⟩,⟨(R u83 Z1406 83),Z6094,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u113 Z2507 113),(R Z7543 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3359⟩,⟨⟨(R Z535 u12 12),(R (R Z4981 u12 12) u76 76),(R Z535 u12 12),(R Z535 u12 12)⟩,⟨(R u29 Z1566 29),Z6386,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2719 113),(R Z7813 u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3718⟩,⟨⟨(R u83 Z969 83),Z5193,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1854,(R Z6632 u108 108),Z1854,Z1854⟩,Z2968,(R (R Z4061 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4073 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u83 Z980 83),Z5220,(R u83 Z980 83),(R u83 Z980 83)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z6648 u108 108),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z2978⟩,⟨⟨Z183,(R (R Z4748 u12 12) u76 76),Z183,Z183⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z5762 u103 103),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2172,Z7086,Z2172,Z2172⟩,(R u128 Z3089 128)⟩,⟨⟨Z347,(R (R Z4910 u12 12) u76 76),Z347,Z347⟩,⟨Z1417,Z6114,Z1417,Z1417⟩,⟨(R u113 Z2513 113),Z7555,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3384⟩,⟨⟨Z554,(R (R Z4989 u12 12) u76 76),Z554,Z554⟩,⟨(R u93 Z1590 93),(R Z6496 u98 98),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u56 Z2748 56),Z7835,(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3730⟩⟩,⟨⟨⟨Z35,(R (R Z4117 u12 12) u76 76),Z35,Z35⟩,⟨(R Z1013 u19 19),(R Z5355 u103 103),(R Z1013 u19 19),(R Z1013 u19 19)⟩,⟨Z1948,Z6696,Z1948,Z1948⟩,Z2999⟩,⟨⟨Z244,Z4787,Z244,Z244⟩,⟨(R u93 Z1292 93),Z5986,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2229,(R Z7207 u104 104),Z2229,Z2229⟩,(R Z3181 u64 64)⟩,⟨⟨(R u24 Z372 24),(R (R Z4928 u12 12) u76 76),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1462 u76 76),Z6192,(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2552 113),(R Z7713 u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3465⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5009 u12 12) u76 76),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6536 u98 98),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2787,Z3797⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4292,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1083 93),(R Z5391 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1999,(R Z6843 u98 98),Z1999,Z1999⟩,Z3034⟩,⟨⟨Z281,(R Z4818 u103 103),Z281,Z281⟩,⟨Z1345,Z6018,Z1345,Z1345⟩,⟨(R u45 Z2306 45),Z7367,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 (R u112 Z3293 112) 128)⟩,⟨⟨Z459,(R (R Z4949 u12 12) u76 76),Z459,Z459⟩,⟨(R u93 Z1495 93),(R Z6256 u98 98),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2612 113),(R (R Z7748 u98 98) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3586⟩,⟨⟨(R u112 (R u80 Z807 80) 112),(R (R (R Z5029 u12 12) u76 76) u103 103),(R u112 (R u80 Z807 80) 112),(R u112 (R u80 Z807 80) 112)⟩,⟨Z1800,(R Z6572 u104 104),Z1800,Z1800⟩,(R u56 Z2843 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4664,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1142 u88 88),Z5511,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z2116 109),(R Z6952 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3054⟩,⟨⟨Z299,(R Z4868 u103 103),Z299,Z299⟩,⟨Z1370,Z6068,Z1370,Z1370⟩,⟨(R u45 Z2395 45),(R Z7531 u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3326⟩,⟨⟨(R Z509 u76 76),(R (R Z4968 u12 12) u76 76),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1531 93),Z6368,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2670,(R (R Z7798 u104 104) u108 108),Z2670,Z2670⟩,Z3642⟩,⟨⟨Z920,Z5082,Z920,Z920⟩,⟨Z1828,(R Z6608 u104 104),Z1828,Z1828⟩,(R u113 Z2939 113),Z3946⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4084 u12 12) u76 76),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u83 (R Z988 u81 81) 83),Z5314,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R u45 Z1885 45),Z6660,(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2987⟩,⟨⟨(R Z191 u76 76),Z4753,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z5840,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨(R (R Z2187 u98 98) u110 110),Z7091,(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,(R Z3102 u108 108)⟩,⟨⟨(R Z351 u103 103),(R (R Z4914 u12 12) u76 76),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1424,(R Z6132 u98 98),Z1424,Z1424⟩,⟨Z2522,(R (R Z7689 u98 98) u104 104),Z2522,Z2522⟩,Z3422⟩,⟨⟨Z558,(R (R Z4993 u12 12) u76 76),Z558,Z558⟩,⟨(R u93 Z1594 93),(R Z6504 u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2768,Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4148,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u83 Z1023 83),Z5371,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6795,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,Z3009⟩,⟨⟨Z256,(R Z4791 u103 103),Z256,Z256⟩,⟨Z1307,Z5994,Z1307,Z1307⟩,⟨(R (R Z2237 u108 108) u111 111),(R Z7270 u104 104),(R (R Z2237 u108 108) u111 111),(R (R Z2237 u108 108) u111 111)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u80 Z390 80),(R (R Z4934 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u29 Z1483 29),(R Z6202 u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R Z2574 u98 98),Z7723,(R Z2574 u98 98),(R Z2574 u98 98)⟩,Z3491⟩,⟨⟨(R Z695 u16 16),(R (R (R Z5013 u12 12) u76 76) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1730,(R (R Z6544 u98 98) u108 108),Z1730,Z1730⟩,(R u56 Z2797 56),Z3827⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4364,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1099 24),Z5407,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z2003,(R (R Z6856 u104 104) u108 108),Z2003,Z2003⟩,Z3041⟩,⟨⟨Z287,(R Z4830 u103 103),Z287,Z287⟩,⟨Z1350,Z6030,Z1350,Z1350⟩,⟨(R u109 Z2324 109),(R Z7380 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 Z3303 128)⟩,⟨⟨Z477,(R (R Z4953 u12 12) u76 76),Z477,Z477⟩,⟨Z1500,Z6270,Z1500,Z1500⟩,⟨(R u113 (R u83 Z2616 83) 113),(R (R Z7769 u104 104) u108 108),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,Z3613⟩,⟨⟨(R u112 (R u80 Z818 80) 112),(R (R (R Z5035 u12 12) u76 76) u103 103),(R u112 (R u80 Z818 80) 112),(R u112 (R u80 Z818 80) 112)⟩,⟨Z1815,Z6580,Z1815,Z1815⟩,(R u56 (R u24 Z2850 24) 56),Z3875⟩⟩,⟨⟨⟨Z160,(R (R Z4734 u12 12) u76 76),Z160,Z160⟩,⟨Z1146,Z5549,Z1146,Z1146⟩,⟨Z2133,(R Z6984 u104 104),Z2133,Z2133⟩,Z3061⟩,⟨⟨Z310,(R Z4880 u103 103),Z310,Z310⟩,⟨(R u83 Z1394 83),Z6080,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u49 Z2490 49),Z7535,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3335⟩,⟨⟨Z524,(R (R Z4972 u12 12) u76 76),Z524,Z524⟩,⟨(R u93 Z1535 93),(R Z6372 u104 104),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2677 u120 120),(R Z7803 u104 104),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3649⟩,⟨⟨Z927,Z5093,Z927,Z927⟩,⟨Z1832,(R Z6616 u104 104),Z1832,Z1832⟩,Z2952,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4095 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1002 24),(R Z5319 u103 103),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R Z1920 u103 103),Z6674,(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2991⟩,⟨⟨(R u1 Z200 1),Z4766,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1218 24),Z5939,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2198,(R Z7120 u104 104),Z2198,Z2198⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u24 Z356 24),(R (R Z4920 u12 12) u76 76),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1438 u12 12),Z6148,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u49 Z2526 49),Z7703,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3452⟩,⟨⟨(R Z562 u76 76),(R (R Z4999 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6512,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2778,Z3756⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4256,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,Z5376,Z1030,Z1030⟩,⟨Z1983,Z6830,Z1983,Z1983⟩,Z3022⟩,⟨⟨Z263,Z4797,Z263,Z263⟩,⟨Z1323,(R Z6002 u108 108),Z1323,Z1323⟩,⟨Z2245,(R Z7312 u104 104),Z2245,Z2245⟩,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z420 1),(R (R Z4938 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1487 93),Z6212,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2578 49),(R Z7735 u98 98),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3517⟩,⟨⟨(R Z722 u110 110),(R (R Z5019 u12 12) u76 76),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1765,(R Z6552 u98 98),Z1765,Z1765⟩,Z2831,Z3848⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4556,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1111 24),Z5432,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u56 Z2040 56),Z6887,(R u56 Z2040 56),(R u56 Z2040 56)⟩,Z3045⟩,⟨⟨Z291,Z4846,Z291,Z291⟩,⟨Z1355,Z6040,Z1355,Z1355⟩,⟨(R u45 Z2334 45),Z7395,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3317⟩,⟨⟨Z492,(R (R Z4957 u12 12) u76 76),Z492,Z492⟩,⟨(R u29 Z1504 29),Z6286,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u56 Z2645 56),(R Z7774 u104 104),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5046 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1820,Z6588,Z1820,Z1820⟩,(R u56 (R u24 Z2859 24) 56),Z3879⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4738 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1164,Z5606,Z1164,Z1164⟩,⟨Z2145,(R Z7011 u104 104),Z2145,Z2145⟩,Z3068⟩,⟨⟨Z321,Z4901,Z321,Z321⟩,⟨(R u83 Z1401 83),Z6088,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨(R u49 Z2498 49),(R Z7540 u104 104),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3352⟩,⟨⟨Z532,(R (R Z4978 u12 12) u76 76),Z532,Z532⟩,⟨(R u29 Z1556 29),Z6380,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2708 113),(R Z7808 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3680⟩,⟨⟨(R Z933 u81 81),Z5146,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1836,(R Z6622 u104 104),Z1836,Z1836⟩,Z2962,(R (R Z4055 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4111 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 Z1006 24),Z5342,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1937,Z6682,Z1937,Z1937⟩,Z2995⟩,⟨⟨(R u65 Z226 65),Z4774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1222 24),Z5962,(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2210,(R Z7149 u104 104),Z2210,Z2210⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u24 Z363 24),(R (R Z4924 u12 12) u76 76),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1444,Z6162,Z1444,Z1444⟩,⟨(R u49 Z2531 49),(R Z7708 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3460⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5003 u12 12) u76 76),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6524,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R Z2782 u120 120),Z3773⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4277,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z5383,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1990,(R Z6839 u98 98),Z1990,Z1990⟩,Z3028⟩,⟨⟨Z269,(R Z4805 u103 103),Z269,Z269⟩,⟨Z1336,Z6010,Z1336,Z1336⟩,⟨(R (R Z2267 u12 12) u48 48),Z7351,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u65 Z446 65),(R (R Z4942 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1491 93),Z6224,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2602 113),(R (R Z7742 u98 98) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3550⟩,⟨⟨(R Z748 u16 16),(R (R Z5023 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1787,(R Z6560 u98 98),Z1787,Z1787⟩,(R (R Z2837 u103 103) u120 120),Z3855⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4611,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1131,(R Z5473 u103 103),Z1131,Z1131⟩,⟨Z2083,Z6948,Z2083,Z2083⟩,Z3049⟩,⟨⟨Z295,Z4859,Z295,Z295⟩,⟨Z1359,Z6060,Z1359,Z1359⟩,⟨(R u45 Z2338 45),(R (R Z7523 u98 98) u104 104),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3321⟩,⟨⟨Z505,(R (R Z4964 u12 12) u76 76),Z505,Z505⟩,⟨(R u29 Z1509 29),(R Z6364 u98 98),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2663,Z7785,Z2663,Z2663⟩,Z3635⟩,⟨⟨Z904,Z5057,Z904,Z904⟩,⟨Z1824,Z6596,Z1824,Z1824⟩,(R u113 Z2921 113),Z3883⟩⟩,⟨⟨⟨Z174,(R (R Z4742 u12 12) u76 76),Z174,Z174⟩,⟨(R u83 Z1192 83),Z5735,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2152,Z7054,Z2152,Z2152⟩,Z3082⟩,⟨⟨Z329,(R (R Z4906 u12 12) u76 76),Z329,Z329⟩,⟨Z1409,Z6102,Z1409,Z1409⟩,⟨(R u113 Z2508 113),(R Z7544 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3372⟩,⟨⟨(R Z536 u12 12),(R (R Z4982 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1567 29),Z6390,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2731,(R Z7821 u108 108),Z2731,Z2731⟩,Z3719⟩,⟨⟨(R u83 Z970 83),Z5196,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z6634 u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,Z2970,(R (R Z4063 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4075 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u83 (R Z984 u81 81) 83),Z5225,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),Z6654,(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,Z2979⟩,⟨⟨Z186,(R (R Z4749 u12 12) u76 76),Z186,Z186⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z5767 u103 103),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R (R (R Z2183 u98 98) u108 108) u110 110),(R Z7087 u104 104),(R (R (R Z2183 u98 98) u108 108) u110 110),(R (R (R Z2183 u98 98) u108 108) u110 110)⟩,(R u128 Z3091 128)⟩,⟨⟨(R Z348 u103 103),(R (R Z4911 u12 12) u76 76),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1418,Z6116,Z1418,Z1418⟩,⟨(R u113 Z2515 113),Z7559,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3385⟩,⟨⟨Z555,(R (R Z4990 u12 12) u76 76),Z555,Z555⟩,⟨(R u93 Z1591 93),Z6498,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u56 Z2749 56),Z7844,(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4119 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u83 Z1017 83),Z5357,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1960,Z6702,Z1960,Z1960⟩,Z3000⟩,⟨⟨Z247,Z4788,Z247,Z247⟩,⟨(R u93 Z1293 93),Z5988,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2230,Z7213,Z2230,Z2230⟩,(R Z3182 u64 64)⟩,⟨⟨Z380,(R (R (R Z4929 u12 12) u76 76) u103 103),Z380,Z380⟩,⟨(R Z1463 u76 76),(R Z6194 u98 98),(R Z1463 u76 76),(R Z1463 u76 76)⟩,⟨(R u113 Z2553 113),(R Z7716 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3467⟩,⟨⟨Z671,(R (R Z5010 u12 12) u76 76),Z671,Z671⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6538 u98 98) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u56 Z2790 56),Z3799⟩⟩,⟨⟨⟨Z88,Z4332,Z88,Z88⟩,⟨(R u93 Z1088 93),(R Z5394 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z2000,(R Z6848 u104 104),Z2000,Z2000⟩,Z3035⟩,⟨⟨Z283,Z4823,Z283,Z283⟩,⟨Z1347,Z6020,Z1347,Z1347⟩,⟨(R u45 Z2312 45),(R (R Z7370 u104 104) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u128 (R u112 Z3296 112) 128)⟩,⟨⟨Z465,(R (R Z4950 u12 12) u76 76),Z465,Z465⟩,⟨(R u93 Z1496 93),Z6258,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2613 113),(R (R Z7749 u98 98) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3589⟩,⟨⟨(R u80 Z811 80),(R (R (R Z5030 u12 12) u76 76) u103 103),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R Z1812 u103 103),(R Z6574 u108 108),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u56 (R u24 Z2844 24) 56),Z3868⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z4668,(R u83 (R u65 Z130 65) 83),(R u83 (R u65 Z130 65) 83)⟩,⟨(R Z1143 u88 88),(R Z5534 u103 103),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z2121 109),Z6953,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3055⟩,⟨⟨Z300,Z4874,Z300,Z300⟩,⟨Z1376,(R Z6070 u104 104),Z1376,Z1376⟩,⟨(R u45 Z2396 45),(R Z7532 u108 108),(R u45 Z2396 45),(R u45 Z2396 45)⟩,Z3327⟩,⟨⟨Z510,(R (R Z4969 u12 12) u76 76),Z510,Z510⟩,⟨(R u93 Z1532 93),(R Z6369 u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2674,(R (R Z7799 u104 104) u108 108),Z2674,Z2674⟩,Z3644⟩,⟨⟨Z921,Z5085,Z921,Z921⟩,⟨Z1829,(R Z6610 u104 104),Z1829,Z1829⟩,Z2942,(R (R Z3975 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4088 u12 12) u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z989,Z5316,Z989,Z989⟩,⟨(R u109 Z1905 109),Z6664,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2988⟩,⟨⟨(R Z192 u76 76),Z4754,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u56 (R u24 Z1214 24) 56),Z5860,(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R (R (R Z2188 u98 98) u108 108) u110 110),Z7092,(R (R (R Z2188 u98 98) u108 108) u110 110),(R (R (R Z2188 u98 98) u108 108) u110 110)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z352 u103 103),(R (R Z4915 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1426,Z6134,Z1426,Z1426⟩,⟨(R u49 Z2523 49),(R Z7691 u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3427⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4994 u12 12) u76 76) u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1595 93),(R Z6506 u108 108),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2769,Z3738⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4160 u103 103),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u83 Z1024 83),Z5373,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R (R Z1975 u98 98) u110 110),(R Z6798 u104 104),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,Z3018⟩,⟨⟨Z258,Z4792,Z258,Z258⟩,⟨Z1317,Z5996,Z1317,Z1317⟩,⟨(R (R Z2238 u108 108) u111 111),Z7285,(R (R Z2238 u108 108) u111 111),(R (R Z2238 u108 108) u111 111)⟩,Z3202⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4935 u12 12) u76 76),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u93 Z1484 93),(R Z6204 u104 104),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2575,Z7725,Z2575,Z2575⟩,Z3495⟩,⟨⟨(R u80 Z708 80),(R (R Z5014 u12 12) u76 76),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1734,(R Z6546 u98 98),Z1734,Z1734⟩,Z2801,Z3829⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4381,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1107 24),Z5416,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u56 Z2033 56),(R Z6857 u104 104),(R u56 Z2033 56),(R u56 Z2033 56)⟩,Z3042⟩,⟨⟨Z288,Z4831,Z288,Z288⟩,⟨Z1352,Z6032,Z1352,Z1352⟩,⟨(R u109 Z2325 109),(R Z7381 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 (R u112 Z3306 112) 128)⟩,⟨⟨Z478,(R (R Z4954 u12 12) u76 76),Z478,Z478⟩,⟨(R u29 Z1501 29),Z6272,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z7770 u104 104),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,Z3614⟩,⟨⟨(R u112 (R u80 Z819 80) 112),(R (R Z5040 u12 12) u76 76),(R u112 (R u80 Z819 80) 112),(R u112 (R u80 Z819 80) 112)⟩,⟨(R Z1817 u103 103),Z6582,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u56 Z2852 56),Z3876⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4735 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1147 u88 88),(R Z5560 u103 103),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2136,(R (R Z6994 u98 98) u108 108),Z2136,Z2136⟩,Z3062⟩,⟨⟨Z315,(R Z4881 u103 103),Z315,Z315⟩,⟨(R u83 Z1395 83),Z6082,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u49 Z2492 49),Z7536,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3337⟩,⟨⟨Z525,(R (R Z4973 u12 12) u76 76),Z525,Z525⟩,⟨(R u93 Z1536 93),(R Z6374 u108 108),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2679 u120 120),(R Z7804 u104 104),(R Z2679 u120 120),(R Z2679 u120 120)⟩,Z3651⟩,⟨⟨(R Z930 u81 81),Z5099,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1833,(R Z6618 u104 104),Z1833,Z1833⟩,Z2953,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4096 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1003,Z5320,Z1003,Z1003⟩,⟨Z1924,Z6676,Z1924,Z1924⟩,Z2992⟩,⟨⟨(R u1 Z206 1),Z4770,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u56 (R u24 Z1219 24) 56),Z5954,(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2199,(R Z7135 u98 98),Z2199,Z2199⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z357,(R (R Z4921 u12 12) u76 76),Z357,Z357⟩,⟨Z1440,Z6150,Z1440,Z1440⟩,⟨(R u49 Z2528 49),(R (R Z7705 u104 104) u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3455⟩,⟨⟨(R Z563 u76 76),(R (R Z5000 u12 12) u76 76),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u80 Z1644 80),Z6514,(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2779,Z3763⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4261,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1035,Z5379,Z1035,Z1035⟩,⟨Z1984,(R Z6831 u104 104),Z1984,Z1984⟩,Z3023⟩,⟨⟨Z265,Z4800,Z265,Z265⟩,⟨Z1327,(R Z6004 u108 108),Z1327,Z1327⟩,⟨Z2250,Z7314,Z2250,Z2250⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z4939 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1488 93),Z6214,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2586 49),(R Z7736 u98 98),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3519⟩,⟨⟨Z724,(R (R Z5020 u12 12) u76 76),Z724,Z724⟩,⟨Z1770,(R Z6554 u98 98),Z1770,Z1770⟩,(R (R Z2834 u103 103) u120 120),Z3850⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4560 u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5441,Z1114,Z1114⟩,⟨(R u56 Z2042 56),Z6890,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3046⟩,⟨⟨Z292,Z4848,Z292,Z292⟩,⟨Z1356,Z6046,Z1356,Z1356⟩,⟨(R u45 Z2335 45),(R Z7514 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3318⟩,⟨⟨Z495,(R (R (R Z4958 u12 12) u76 76) u103 103),Z495,Z495⟩,⟨(R u29 Z1506 29),Z6358,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u56 Z2647 56),(R Z7776 u108 108),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5054 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1821,Z6590,Z1821,Z1821⟩,(R (R u56 Z2861 56) u64 64),Z3880⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4739 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u83 Z1186 83),Z5608,(R u83 Z1186 83),(R u83 Z1186 83)⟩,⟨Z2147,(R Z7017 u108 108),Z2147,Z2147⟩,Z3072⟩,⟨⟨Z323,Z4902,Z323,Z323⟩,⟨(R u83 Z1403 83),Z6090,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨(R u49 Z2505 49),(R Z7541 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3355⟩,⟨⟨(R Z533 u12 12),(R (R Z4979 u12 12) u76 76),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1557 29),Z6382,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2713 113),(R Z7810 u104 104),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3684⟩,⟨⟨(R u83 Z967 83),Z5148,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1837,(R Z6624 u104 104),Z1837,Z1837⟩,Z2964,(R (R Z4057 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4112 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1007 24),Z5343,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1940,Z6684,Z1940,Z1940⟩,Z2996⟩,⟨⟨(R u65 Z227 65),Z4781,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1281 93),Z5966,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2211,(R Z7150 u104 104),Z2211,Z2211⟩,Z3158⟩,⟨⟨(R u24 Z365 24),(R (R Z4925 u12 12) u76 76),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1446,Z6172,Z1446,Z1446⟩,⟨(R u49 Z2532 49),(R Z7709 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3462⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5004 u12 12) u76 76) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6526,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R Z2783 u120 120),Z3774⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4280,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z5387,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1995,(R (R Z6840 u98 98) u104 104),Z1995,Z1995⟩,Z3029⟩,⟨⟨Z270,Z4811,Z270,Z270⟩,⟨Z1341,Z6012,Z1341,Z1341⟩,⟨(R (R Z2268 u12 12) u48 48),(R Z7356 u98 98),(R (R Z2268 u12 12) u48 48),(R (R Z2268 u12 12) u48 48)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u65 Z447 65),(R (R Z4943 u12 12) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1492 93),Z6228,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2603 113),(R (R Z7744 u98 98) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3568⟩,⟨⟨(R u80 Z755 80),(R (R Z5026 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1788,(R Z6562 u98 98),Z1788,Z1788⟩,(R (R Z2838 u103 103) u120 120),Z3856⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z4616,(R u83 (R u65 Z126 65) 83),(R u83 (R u65 Z126 65) 83)⟩,⟨Z1139,Z5479,Z1139,Z1139⟩,⟨(R u45 Z2084 45),(R Z6949 u98 98),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3050⟩,⟨⟨Z296,(R Z4860 u103 103),Z296,Z296⟩,⟨Z1360,(R Z6062 u98 98),Z1360,Z1360⟩,⟨(R u45 Z2339 45),(R (R Z7524 u98 98) u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3323⟩,⟨⟨(R Z506 u76 76),(R (R Z4965 u12 12) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1510 29),Z6365,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2664,Z7789,Z2664,Z2664⟩,Z3637⟩,⟨⟨Z905,Z5075,Z905,Z905⟩,⟨Z1825,(R (R Z6602 u104 104) u108 108),Z1825,Z1825⟩,(R u113 Z2927 113),Z3884⟩⟩,⟨⟨⟨Z177,(R (R (R Z4743 u12 12) u76 76) u103 103),Z177,Z177⟩,⟨(R u83 Z1193 83),Z5736,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2156,(R Z7060 u104 104),Z2156,Z2156⟩,(R u128 Z3083 128)⟩,⟨⟨Z332,(R (R Z4907 u12 12) u76 76),Z332,Z332⟩,⟨Z1413,Z6104,Z1413,Z1413⟩,⟨(R u113 Z2509 113),(R Z7546 u108 108),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3373⟩,⟨⟨(R Z537 u12 12),(R (R (R Z4983 u12 12) u76 76) u103 103),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1568 29),Z6392,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2734,(R Z7825 u108 108),Z2734,Z2734⟩,Z3725⟩,⟨⟨(R u83 Z971 83),Z5198,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R Z6636 u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,Z2973,(R (R Z4065 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4077 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u83 (R Z985 u81 81) 83),Z5257,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1871,Z6656,Z1871,Z1871⟩,Z2985⟩,⟨⟨(R Z188 u76 76),(R (R Z4750 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u24 Z1209 24),Z5777,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R (R (R Z2184 u98 98) u108 108) u110 110),(R Z7088 u108 108),(R (R (R Z2184 u98 98) u108 108) u110 110),(R (R (R Z2184 u98 98) u108 108) u110 110)⟩,Z3093⟩,⟨⟨(R Z349 u103 103),(R (R Z4912 u12 12) u76 76),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1420,Z6126,Z1420,Z1420⟩,⟨(R u113 Z2516 113),Z7564,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3413⟩,⟨⟨Z556,(R (R Z4991 u12 12) u76 76),Z556,Z556⟩,⟨(R u93 Z1592 93),Z6500,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u56 Z2750 56),Z7846,(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4124,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u83 Z1018 83),Z5362,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u110 110),Z6737,(R (R (R Z1971 u98 98) u104 104) u110 110),(R (R (R Z1971 u98 98) u104 104) u110 110)⟩,Z3005⟩,⟨⟨Z249,Z4789,Z249,Z249⟩,⟨(R u93 Z1299 93),(R Z5990 u98 98),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2235,Z7245,Z2235,Z2235⟩,Z3183⟩,⟨⟨(R u80 Z381 80),(R (R Z4930 u12 12) u76 76),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R Z1464 u76 76),(R Z6196 u98 98),(R Z1464 u76 76),(R Z1464 u76 76)⟩,⟨(R u113 Z2555 113),Z7718,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3488⟩,⟨⟨(R Z693 u16 16),(R (R Z5011 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1723,(R (R Z6540 u98 98) u104 104),Z1723,Z1723⟩,(R u56 Z2795 56),Z3800⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4336,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1095,Z5401,Z1095,Z1095⟩,⟨Z2001,(R Z6849 u108 108),Z2001,Z2001⟩,Z3037⟩,⟨⟨Z285,Z4824,Z285,Z285⟩,⟨Z1348,Z6022,Z1348,Z1348⟩,⟨(R u109 Z2322 109),(R Z7375 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 (R u112 Z3300 112) 128)⟩,⟨⟨Z466,(R (R Z4951 u12 12) u76 76),Z466,Z466⟩,⟨(R u93 Z1497 93),(R Z6262 u104 104),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 (R u83 Z2614 83) 113),(R (R Z7751 u98 98) u108 108),(R u113 (R u83 Z2614 83) 113),(R u113 (R u83 Z2614 83) 113)⟩,Z3591⟩,⟨⟨(R u112 (R u80 Z812 80) 112),(R (R (R Z5033 u12 12) u76 76) u103 103),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,⟨(R Z1813 u103 103),(R Z6576 u108 108),(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u56 Z2846 56),Z3873⟩⟩,⟨⟨⟨Z141,Z4732,Z141,Z141⟩,⟨(R Z1144 u88 88),Z5539,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z2122 109),Z6957,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3056⟩,⟨⟨Z308,(R Z4876 u103 103),Z308,Z308⟩,⟨(R u83 Z1388 83),(R Z6074 u108 108),(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u45 Z2397 45),Z7533,(R u45 Z2397 45),(R u45 Z2397 45)⟩,Z3328⟩,⟨⟨(R Z511 u76 76),(R (R Z4970 u12 12) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1533 93),(R Z6370 u104 104),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R Z2675 u120 120),(R (R Z7800 u104 104) u108 108),(R Z2675 u120 120),(R Z2675 u120 120)⟩,Z3645⟩,⟨⟨Z922,Z5087,Z922,Z922⟩,⟨Z1830,(R Z6612 u104 104),Z1830,Z1830⟩,Z2946,Z3980⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4091 u12 12) u76 76) u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u24 Z1000 24),Z5317,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u109 Z1906 109),Z6666,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2989⟩,⟨⟨(R Z193 u76 76),Z4758,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u56 (R u24 Z1216 24) 56),Z5879,(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2189,Z7093,Z2189,Z2189⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z353,(R (R Z4918 u12 12) u76 76),Z353,Z353⟩,⟨Z1431,(R Z6138 u104 104),Z1431,Z1431⟩,⟨(R u49 Z2524 49),(R Z7698 u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3430⟩,⟨⟨(R Z560 u76 76),(R (R Z4995 u12 12) u76 76),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1606,(R Z6508 u108 108),Z1606,Z1606⟩,Z2770,Z3739⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4188,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u83 Z1025 83),(R Z5374 u103 103),(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u110 110),Z6800,(R (R (R Z1976 u98 98) u104 104) u110 110),(R (R (R Z1976 u98 98) u104 104) u110 110)⟩,Z3019⟩,⟨⟨Z261,Z4793,Z261,Z261⟩,⟨Z1321,(R Z5998 u104 104),Z1321,Z1321⟩,⟨(R (R Z2240 u108 108) u111 111),(R Z7310 u98 98),(R (R Z2240 u108 108) u111 111),(R (R Z2240 u108 108) u111 111)⟩,(R Z3209 u110 110)⟩,⟨⟨Z406,(R (R Z4936 u12 12) u76 76),Z406,Z406⟩,⟨(R u93 Z1485 93),(R Z6208 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2576 49),(R (R Z7733 u98 98) u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3496⟩,⟨⟨(R u80 Z709 80),(R (R Z5015 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1735,(R Z6548 u98 98),Z1735,Z1735⟩,Z2807,Z3830⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4411,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1108 24),Z5417,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2034,(R Z6863 u108 108),Z2034,Z2034⟩,Z3043⟩,⟨⟨Z289,Z4835,Z289,Z289⟩,⟨Z1353,Z6034,Z1353,Z1353⟩,⟨(R u109 Z2326 109),Z7386,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 (R u112 Z3309 112) 128)⟩,⟨⟨(R Z481 u12 12),(R (R Z4955 u12 12) u76 76),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u29 Z1502 29),Z6274,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2628,(R Z7772 u104 104),Z2628,Z2628⟩,Z3615⟩,⟨⟨(R u112 (R u80 Z823 80) 112),(R (R Z5044 u12 12) u76 76),(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,⟨Z1818,Z6584,Z1818,Z1818⟩,(R u56 (R u24 Z2853 24) 56),Z3877⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4736 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1148,Z5601,Z1148,Z1148⟩,⟨Z2138,(R (R Z7009 u104 104) u108 108),Z2138,Z2138⟩,Z3066⟩,⟨⟨Z318,Z4886,Z318,Z318⟩,⟨Z1396,Z6084,Z1396,Z1396⟩,⟨(R u49 Z2493 49),Z7537,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3339⟩,⟨⟨Z529,(R (R Z4976 u12 12) u76 76),Z529,Z529⟩,⟨(R u29 Z1554 29),(R Z6376 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2680 u120 120),(R Z7805 u104 104),(R Z2680 u120 120),(R Z2680 u120 120)⟩,Z3671⟩,⟨⟨(R Z931 u81 81),Z5100,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1834,(R Z6620 u104 104),Z1834,Z1834⟩,Z2958,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4099 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1004,Z5329,Z1004,Z1004⟩,⟨Z1931,Z6678,Z1931,Z1931⟩,Z2993⟩,⟨⟨(R u1 Z207 1),Z4772,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u56 (R u24 Z1220 24) 56),Z5956,(R u56 (R u24 Z1220 24) 56),(R u56 (R u24 Z1220 24) 56)⟩,⟨Z2203,(R (R Z7145 u104 104) u108 108),Z2203,Z2203⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u24 Z359 24),(R (R Z4922 u12 12) u76 76),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1441,Z6154,Z1441,Z1441⟩,⟨(R u49 Z2529 49),(R Z7706 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3456⟩,⟨⟨Z618,(R (R Z5001 u12 12) u76 76),Z618,Z618⟩,⟨(R u128 (R u80 Z1651 80) 128),Z6516,(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,Z2780,Z3765⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4263,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1041 u88 88),Z5380,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1986,(R Z6832 u108 108),Z1986,Z1986⟩,Z3024⟩,⟨⟨Z267,Z4803,Z267,Z267⟩,⟨Z1331,Z6006,Z1331,Z1331⟩,⟨Z2256,Z7344,Z2256,Z2256⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R Z4940 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1489 93),Z6216,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2587 49),(R Z7738 u98 98),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3521⟩,⟨⟨(R Z746 u16 16),(R (R (R Z5021 u12 12) u76 76) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1782,(R Z6556 u98 98),Z1782,Z1782⟩,(R Z2835 u120 120),Z3852⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z4588,(R u83 (R u65 Z117 65) 83),(R u83 (R u65 Z117 65) 83)⟩,⟨Z1127,(R Z5456 u103 103),Z1127,Z1127⟩,⟨(R u56 Z2046 56),Z6903,(R u56 Z2046 56),(R u56 Z2046 56)⟩,Z3047⟩,⟨⟨Z293,(R Z4851 u103 103),Z293,Z293⟩,⟨Z1357,Z6048,Z1357,Z1357⟩,⟨(R u45 Z2336 45),Z7516,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3319⟩,⟨⟨Z503,(R (R Z4960 u12 12) u76 76),Z503,Z503⟩,⟨(R u29 Z1507 29),Z6360,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2652,(R Z7779 u108 108),Z2652,Z2652⟩,Z3632⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5055 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1822,Z6592,Z1822,Z1822⟩,Z2893,Z3881⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4740 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u83 Z1187 83),(R Z5664 u103 103),(R u83 Z1187 83),(R u83 Z1187 83)⟩,⟨Z2150,Z7029,Z2150,Z2150⟩,(R u128 Z3079 128)⟩,⟨⟨Z324,(R (R Z4904 u12 12) u76 76),Z324,Z324⟩,⟨(R u83 Z1404 83),Z6092,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R u113 Z2506 113),(R Z7542 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3357⟩,⟨⟨(R Z534 u12 12),(R (R Z4980 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1565 29),Z6384,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2714 113),(R Z7812 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3710⟩,⟨⟨(R u83 Z968 83),Z5180,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1838,(R Z6630 u108 108),Z1838,Z1838⟩,Z2965,(R (R Z4060 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4113 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1008 24),Z5349,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1943,Z6690,Z1943,Z1943⟩,Z2997⟩,⟨⟨(R u65 Z232 65),Z4782,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1286 93),Z5974,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2212,Z7165,Z2212,Z2212⟩,(R Z3179 u64 64)⟩,⟨⟨Z366,(R (R Z4926 u12 12) u76 76),Z366,Z366⟩,⟨Z1448,Z6178,Z1448,Z1448⟩,⟨(R u113 Z2549 113),(R Z7710 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3463⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5005 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6528,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R Z2784 u120 120),Z3793⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4284 u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1077 93),Z5388,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1996,(R (R Z6841 u98 98) u108 108),Z1996,Z1996⟩,Z3032⟩,⟨⟨Z276,Z4814,Z276,Z276⟩,⟨Z1342,Z6014,Z1342,Z1342⟩,⟨(R u45 Z2297 45),(R Z7362 u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3263 u111 111)⟩,⟨⟨(R u65 Z452 65),(R (R (R Z4944 u12 12) u76 76) u103 103),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u93 Z1493 93),Z6238,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2604 113),(R (R Z7745 u98 98) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3581⟩,⟨⟨(R Z776 u111 111),(R (R Z5027 u12 12) u76 76),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1789,(R Z6564 u98 98),Z1789,Z1789⟩,(R Z2839 u103 103),Z3857⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4628 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,(R Z5486 u103 103),Z1140,Z1140⟩,⟨(R u109 Z2110 109),Z6950,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3051⟩,⟨⟨Z297,Z4865,Z297,Z297⟩,⟨Z1364,(R Z6064 u98 98),Z1364,Z1364⟩,⟨(R u45 Z2393 45),(R Z7525 u98 98),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3324⟩,⟨⟨(R Z507 u76 76),(R (R Z4966 u12 12) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1527 93),Z6366,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2668,Z7794,Z2668,Z2668⟩,Z3639⟩,⟨⟨Z906,Z5076,Z906,Z906⟩,⟨Z1826,(R (R Z6604 u104 104) u108 108),Z1826,Z1826⟩,(R u113 Z2933 113),Z3885⟩⟩,⟨⟨⟨Z179,(R (R Z4744 u12 12) u76 76),Z179,Z179⟩,⟨(R Z1198 u88 88),Z5750,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2157,Z7084,Z2157,Z2157⟩,(R u128 Z3085 128)⟩,⟨⟨Z340,(R (R Z4908 u12 12) u76 76),Z340,Z340⟩,⟨Z1414,Z6106,Z1414,Z1414⟩,⟨(R u113 Z2511 113),(R Z7550 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3375⟩,⟨⟨Z550,(R (R Z4985 u12 12) u76 76),Z550,Z550⟩,⟨(R u29 Z1569 29),Z6394,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u56 Z2736 56),(R Z7830 u108 108),(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3726⟩,⟨⟨(R u83 Z972 83),Z5202,(R u83 Z972 83),(R u83 Z972 83)⟩,⟨(R (R Z1867 u98 98) u104 104),(R Z6638 u108 108),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,Z2975,(R (R Z4067 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24080 ok24080)
