import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s23934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 864770297789153296) (lf 57349) (lf 57349)) (node (lf 7046832165) (lf 8265096208204882935862) (lf 7046832165) (lf 7046832165)) (node (lf 14564335813) (lf 738671711339446292) (lf 14564335813) (lf 14564335813)) (lf 16980484269)) (node (node (lf 9597722763) (lf 1135012667535679552) (lf 9597722763) (lf 9597722763)) (node (lf 4362477615) (lf 137998239137806) (lf 4362477615) (lf 4362477615)) (node (lf 7718232147) (lf 91268055433254) (lf 7718232147) (lf 7718232147)) (lf 16443449529)) (node (node (lf 14161191059) (lf 9298113855443775946768) (lf 14161191059) (lf 14161191059)) (node (lf 101717107859607) (lf 1130512371275055172) (lf 101717107859607) (lf 101717107859607)) (lf 1843417) (lf 3522845)) (node (node (lf 828746454143238280) (lf 9297978762848117375020) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980123837) (lf 1107960283043069960) (lf 16980123837) (lf 16980123837)) (lf 942181) (lf 3359063))) (node (node (node (lf 1597579) (lf 864774695634100248) (lf 1597579) (lf 1597579)) (node (lf 11745452171) (lf 9371909865326282195008) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921869) (lf 9076861016248450646038) (lf 44535388921869) (lf 44535388921869)) (lf 1949932)) (node (node (lf 112709673787531) (lf 1144037459110920259) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 1130522263658627092) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 114356189265968) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 70926889558125)) (node (node (lf 117110136316053) (lf 6715398552731947221016) (lf 117110136316053) (lf 117110136316053)) (node (lf 4362543159) (lf 1130522267685158992) (lf 4362543159) (lf 4362543159)) (lf 1126021967398977738) (lf 3391797)) (node (node (lf 794641) (lf 9372080991117006307372) (lf 794641) (lf 794641)) (node (lf 12819292335) (lf 675616913140924428) (lf 12819292335) (lf 12819292335)) (lf 7852597349) (lf 3318163))) (node (node (node (lf 11074183301) (lf 783720904101576748) (lf 11074183301) (lf 11074183301)) (node (lf 90673421238057828838834188) (lf 9371954912317672259668) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132620) (lf 1062939679261065252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16980549875)) (node (node (lf 96216999387271) (lf 6641602564839673528336) (lf 96216999387271) (lf 96216999387271)) (node (lf 101716973740197) (lf 137999715532836) (lf 101716973740197) (lf 101716973740197)) (node (lf 65426780905495) (lf 1062963869859545168) (lf 65426780905495) (lf 65426780905495)) (lf 115457138711704186097745982)) (node (node (lf 12282175639) (lf 7527091320773662916632) (lf 12282175639) (lf 12282175639)) (node (lf 864792845495992472) (lf 1130534364192292972) (lf 864792845495992472) (lf 864792845495992472)) (lf 16980353237) (lf 3522875)) (node (node (lf 125905692565637) (lf 9371864819434403758126) (lf 125905692565637) (lf 125905692565637)) (node (lf 565315) (lf 1062926485121531916) (lf 565315) (lf 565315)) (lf 7047274535) (lf 3195253))) (node (node (node (lf 13355835527) (lf 1008913530995081268) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122169894) (lf 1130533257969762312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1712209) (lf 8781587017975575740452) (lf 1712209) (lf 1712209)) (lf 13798700558169410289718)) (node (node (lf 44533509398541) (lf 9371756716550672252944) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857885867424645268) (lf 138002668585008) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 53332287332377) (lf 3318163)) (node (node (lf 48932092846103) (lf 7896161310237346398232) (lf 48932092846103) (lf 48932092846103)) (node (lf 2056371) (lf 738665112659066888) (lf 2056371) (lf 2056371)) (lf 1843297) (lf 3391821)) (node (node (lf 1035927981531652258) (lf 9371810779537410097204) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14295801989) (lf 7305649321597894688782) (lf 14295801989) (lf 14295801989)) (lf 16040943787) (lf 3506557)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008885487811190800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897713) (lf 9372080996614564446262) (lf 7046897713) (lf 7046897713)) (node (lf 118761216065732) (lf 7674593213570546450452) (lf 118761216065732) (lf 118761216065732)) (lf 139104127393965)) (node (node (lf 909820592747806859) (lf 1144021520621748288) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 3288702993) (lf 137998239596558) (lf 3288702993) (lf 3288702993)) (node (lf 14295916691) (lf 936839988938145830) (lf 14295916691) (lf 14295916691)) (lf 135256306548920)) (node (node (lf 1220629) (lf 9371954874934276915216) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 1130533261996294212) (lf 135801968418967) (lf 135801968418967)) (lf 680011) (lf 3440941)) (node (node (lf 972878684850651272) (lf 8265006130714777223212) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1135012671898681516) (lf 828737106817253384) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1925349) (lf 3490135))) (node (node (node (lf 1089541) (lf 918841536568459288) (lf 1089541) (lf 1089541)) (node (lf 26941055131661) (lf 7896161338824648720460) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 7674593222366639472676) (lf 59928551661581) (lf 59928551661581)) (lf 1933520)) (node (node (lf 112711552868493) (lf 6346364587667236257808) (lf 112711552868493) (lf 112711552868493)) (node (lf 64325255864371) (lf 81372451397652) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002018649834406036) (lf 135247849914416) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 114852565098911132447113276)) (node (node (lf 954862087250813074) (lf 8264925054926368129048) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543129) (lf 1130537660848177232) (lf 4362543129) (lf 4362543129)) (lf 8389402717) (lf 3359031)) (node (node (lf 6510092305) (lf 8264961095818015064110) (lf 6510092305) (lf 6510092305)) (node (lf 17114325167) (lf 747674507178983436) (lf 17114325167) (lf 17114325167)) (lf 6778560549) (lf 3514795))) (node (node (node (lf 1105927) (lf 1008900880973979692) (lf 1105927) (lf 1105927)) (node (lf 846771849111306380) (lf 9372081014206750490710) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449747531) (lf 90168543805476) (lf 7449747531) (lf 7449747531)) (lf 16980549861)) (node (node (lf 783705509597364358) (lf 9297933711458680799248) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447589) (lf 1130504672680280102) (lf 103916265447589) (lf 103916265447589)) (node (lf 103367511432038389123694614) (lf 9076897092324469669996) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1148555360443547838)) (node (node (lf 118209782161559) (lf 9371765728147973521432) (lf 118209782161559) (lf 118209782161559)) (node (lf 516139) (lf 5460866824533992112136) (lf 516139) (lf 516139)) (lf 6510338135) (lf 3522881)) (node (node (lf 1026915284114751620) (lf 9298122879135705120814) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1614019) (lf 7969822179145682452492) (lf 1614019) (lf 1614019)) (lf 16577847527) (lf 3252619))) (node (node (node (lf 1122313) (lf 1008913531129298998) (lf 1122313) (lf 1122313)) (node (lf 96218744414351) (lf 1130481581190922252) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513262256791060496) (lf 972867686445547556) (lf 1513262256791060496) (lf 1513262256791060496)) (lf 17114783975)) (node (node (lf 79724190736521) (lf 9297978747454954586128) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508519) (lf 138004682096688) (lf 65424767508519) (lf 65424767508519)) (lf 1549291054346960920) (lf 3514795)) (node (node (lf 5972893705) (lf 9371909843336049639448) (lf 5972893705) (lf 5972893705)) (node (lf 4362575925) (lf 6789149491433807593480) (lf 4362575925) (lf 4362575925)) (lf 70925010280529) (lf 3359055)) (node (node (lf 3288653861) (lf 8265105214304626065460) (lf 3288653861) (lf 3288653861)) (node (lf 1630279) (lf 8781388847497343172622) (lf 1630279) (lf 1630279)) (lf 68726792478765) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 1143993478645571600) (lf 1335429) (lf 1335429)) (node (lf 10920940896786848202760) (lf 9298077853035035983936) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 118761216049288) (lf 81372450783252) (lf 118761216049288) (lf 118761216049288)) (lf 17114718443)) (node (node (lf 3020038157) (lf 963886874261880899) (lf 3020038157) (lf 3020038157)) (node (lf 1466419) (lf 738671711003901972) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9076861025044543668262) (lf 1744981) (lf 1744981)) (lf 1040507)) (node (node (lf 46732801155093) (lf 6715389545532692463640) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 1130517868967493702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1810635) (lf 3359023)) (node (node (lf 14899396750) (lf 9298077842039919706156) (lf 14899396750) (lf 14899396750)) (node (lf 8523358271) (lf 74775381475336) (lf 8523358271) (lf 8523358271)) (lf 1990887) (lf 3277145))) (node (node (node (lf 4630814725) (lf 1008895936929988632) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964941) (lf 8265105227498765598796) (lf 59926403964941) (lf 59926403964941)) (node (lf 100344827939107644646129676) (lf 9002758795676143108132) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16443662547)) (node (node (lf 918828891648401546) (lf 7084234350616960499728) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 31339638464533) (lf 1130511268676403222) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 972878681561825336) (lf 1761367) (lf 1761367)) (lf 1139548161054572732)) (node (node (lf 1237015) (lf 7084360455804573614104) (lf 1237015) (lf 1237015)) (node (lf 12416639157) (lf 1130533263338471512) (lf 12416639157) (lf 12416639157)) (lf 761941) (lf 3506487)) (node (node (lf 1400995) (lf 7822284274044454305838) (lf 1400995) (lf 1400995)) (node (lf 8657575993) (lf 9002758782482003574796) (lf 8657575993) (lf 8657575993)) (lf 16443547845) (lf 3342691))) (node (node (node (lf 4764917767) (lf 864786790463569966) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 1130485978969063432) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449747471) (lf 828752499980042276) (lf 7449747471) (lf 7449747471)) (lf 16443547829)) (node (node (lf 1140973577) (lf 7822203192758487072784) (lf 1140973577) (lf 1140973577)) (node (lf 134702591025301) (lf 1130517866820010022) (lf 134702591025301) (lf 134702591025301)) (lf 8191327264458147414166) (lf 70927023841345)) (node (node (lf 14429642887) (lf 8265006119719660945432) (lf 14429642887) (lf 14429642887)) (node (lf 1564861) (lf 8707493781512778776584) (lf 1564861) (lf 1564861)) (lf 8523604055) (lf 3227973)) (node (node (lf 3691372583) (lf 9372080992216517935150) (lf 3691372583) (lf 3691372583)) (node (lf 1613893) (lf 9076861010750892507148) (lf 1613893) (lf 1613893)) (lf 16577781927) (lf 3449251))) (node (node (node (lf 9731907719) (lf 954870336271843392) (lf 9731907719) (lf 9731907719)) (node (lf 131403384938639) (lf 1130517865075179532) (lf 131403384938639) (lf 131403384938639)) (node (lf 15101206733) (lf 828753594659766310) (lf 15101206733) (lf 15101206733)) (lf 16577781943)) (node (node (lf 936828446616682632) (lf 7896071233846752313360) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855654) (lf 1130511270958104632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 119311441764505) (lf 3162391)) (node (node (lf 119307280507029) (lf 7084333445201925619756) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094074925) (lf 9002758780282980319240) (lf 4094074925) (lf 4094074925)) (lf 106390194929471084095537232) (lf 3490127)) (node (node (lf 3825606695) (lf 7527136373262611120182) (lf 3825606695) (lf 3825606695)) (node (lf 15503909063) (lf 78072305287182) (lf 15503909063) (lf 15503909063)) (lf 16980484331) (lf 3539327)))) (node (node (node (node (lf 1335431) (lf 783715955561054232) (lf 1335431) (lf 1335431)) (node (lf 7181033515) (lf 9298113881832055013440) (lf 7181033515) (lf 7181033515)) (node (lf 13758980235) (lf 7674584207470803320854) (lf 13758980235) (lf 13758980235)) (lf 17114718383)) (node (node (lf 5167489029) (lf 1135030262339436640) (lf 5167489029) (lf 5167489029)) (node (lf 12148170899) (lf 891794098334777364) (lf 12148170899) (lf 12148170899)) (node (lf 48933972254741) (lf 101162049536048) (lf 48933972254741) (lf 48933972254741)) (lf 2089211)) (node (node (lf 117108257235091) (lf 8264916047727113371672) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 1130534361642156102) (lf 1515577) (lf 1515577)) (lf 2056415) (lf 3506479)) (node (node (lf 204817) (lf 9298122878036193493036) (lf 204817) (lf 204817)) (node (lf 12953575607) (lf 666609713886167052) (lf 12953575607) (lf 12953575607)) (lf 1990851) (lf 3440987))) (node (node (node (lf 13221568645) (lf 1134990677303123992) (lf 13221568645) (lf 13221568645)) (node (lf 90671650296583557193433100) (lf 8265105231896812109908) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130306960629901) (lf 891802890870849572) (lf 130306960629901) (lf 130306960629901)) (lf 2007157)) (node (node (lf 3154255887) (lf 8264825971336519286800) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337380) (lf 1130537656955863062) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 9076861041537218084932) (lf 48934106488855) (lf 48934106488855)) (lf 70927023792239)) (node (node (lf 10256777044238889312262) (lf 8264952076524132401176) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 106115288703129) (lf 138004682096744) (lf 106115288703129) (lf 106115288703129)) (lf 15101305045) (lf 3391803)) (node (node (lf 6778363941) (lf 9371810776238875213870) (lf 6778363941) (lf 6778363941)) (node (lf 106115624304824) (lf 891789696731316236) (lf 106115624304824) (lf 106115624304824)) (lf 1892455) (lf 3309929))) (node (node (node (lf 11208302727) (lf 1135002774548742190) (lf 11208302727) (lf 11208302727)) (node (lf 61026184060967) (lf 1130511267736879112) (lf 61026184060967) (lf 61026184060967)) (node (lf 12322848423588385046542) (lf 8707755005684329529380) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 9298262528114529304756)) (node (node (lf 1140957193) (lf 7084360451406527102992) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 1130537658029604902) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1777753) (lf 1729453183866994752)) (node (node (lf 31337759301653) (lf 7896125281440327368728) (lf 31337759301653) (lf 31337759301653)) (node (lf 1564851) (lf 6125057697579801018376) (lf 1564851) (lf 1564851)) (lf 1843423) (lf 3211591)) (node (node (lf 56628540203047) (lf 7822284277342989189172) (lf 56628540203047) (lf 56628540203047)) (node (lf 11953940565910645915652) (lf 6125057700878335901710) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 7315742763) (lf 3391869))) (node (node (node (lf 10268778629) (lf 1008911880586788928) (lf 10268778629) (lf 10268778629)) (node (lf 8781505959233624260750) (lf 76974404886540) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1712273) (lf 91266444820518) (lf 1712273) (lf 1712273)) (lf 9372058511608756486326)) (node (node (lf 114358941221000) (lf 7822338300747308433424) (lf 114358941221000) (lf 114358941221000)) (node (lf 93696104730988573316399126) (lf 138001058168888) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 15101272277) (lf 3391773)) (node (node (lf 101715094446217) (lf 7084360466799689891884) (lf 101715094446217) (lf 101715094446217)) (node (lf 8389107757) (lf 972852292208689160) (lf 8389107757) (lf 8389107757)) (lf 123709958095064) (lf 3391829)) (node (node (lf 7046897703) (lf 9298023804341949300790) (lf 7046897703) (lf 7046897703)) (node (lf 13356277897) (lf 6789140490831622602772) (lf 13356277897) (lf 13356277897)) (lf 16980484325) (lf 878285499884830736))))) (node (node (node (node (node (lf 155653) (lf 878307490117713936) (lf 155653) (lf 155653)) (node (lf 7046897701) (lf 8265105215404137693238) (lf 7046897701) (lf 7046897701)) (node (lf 14027366537) (lf 747678905225494548) (lf 14027366537) (lf 14027366537)) (lf 15906480301)) (node (node (lf 11476770955) (lf 1135014321366990912) (lf 11476770955) (lf 11476770955)) (node (lf 3288719377) (lf 1130504671069667342) (lf 3288719377) (lf 3288719377)) (node (lf 5839151123) (lf 7969822193439333613606) (lf 5839151123) (lf 5839151123)) (lf 16510779608)) (node (node (lf 12013723795) (lf 9371900831738748370960) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 1130517868833275972) (lf 135802102669479) (lf 135802102669479)) (lf 15101272217) (lf 3424553)) (node (node (lf 972861642219094152) (lf 7527136367765052981292) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12685058221) (lf 74775381016584) (lf 12685058221) (lf 12685058221)) (lf 942183) (lf 3408215))) (node (node (node (lf 1335443) (lf 864780748853870616) (lf 1335443) (lf 1335443)) (node (lf 15772016811) (lf 9298167925027583557696) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 747687701318516772) (lf 59928820162629) (lf 59928820162629)) (lf 15973843152)) (node (node (lf 112711552835723) (lf 1144037463741677664) (lf 112711552835723) (lf 112711552835723)) (node (lf 1482805) (lf 81372115697684) (lf 1482805) (lf 1482805)) (node (lf 102762974726246480931749908) (lf 114357799878704) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 114852675792889672658419772)) (node (node (lf 117110136283269) (lf 7084333434206809341976) (lf 117110136283269) (lf 117110136283269)) (node (lf 3825655833) (lf 138002668781648) (lf 3825655833) (lf 3825655833)) (lf 1810525) (lf 3424565)) (node (node (lf 794689) (lf 7084360467899201519662) (lf 794689) (lf 794689)) (node (lf 1564855) (lf 738667307924226060) (lf 1564855) (lf 1564855)) (lf 7047258181) (lf 3375457))) (node (node (node (lf 13221666949) (lf 810742501865848876) (lf 13221666949) (lf 13221666949)) (node (lf 90673421238059478307602444) (lf 9372081013107238862932) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707854107422429315212) (lf 1071946878650023972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662549)) (node (node (lf 11745239183) (lf 7084324422609508073488) (lf 11745239183) (lf 11745239183)) (node (lf 101716973740181) (lf 891802894427799588) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 9076861052532334362712) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 115457101795695841518534718)) (node (node (lf 14429659287) (lf 7896026202248525037592) (lf 14429659287) (lf 14429659287)) (node (lf 499763) (lf 1130537662727225452) (lf 499763) (lf 499763)) (lf 16980353229) (lf 3350935)) (node (node (lf 125906229436549) (lf 7896161322331974303790) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 1107962482066325516) (lf 581699) (lf 581699)) (lf 7449927751) (lf 3277173))) (node (node (node (lf 11208417415) (lf 1135006073083625524) (lf 11208417415) (lf 11208417415)) (node (lf 91277957880799342247591950) (lf 1130534357481406472) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 6510223437) (lf 9002947946860493013028) (lf 6510223437) (lf 6510223437)) (lf 17114783987)) (node (node (lf 3288473609) (lf 7084369458605781860368) (lf 3288473609) (lf 3288473609)) (node (lf 1499191) (lf 138003205521456) (lf 1499191) (lf 1499191)) (lf 1549291054346977364) (lf 3326211)) (node (node (lf 1677893641) (lf 8265096191712208519192) (lf 1677893641) (lf 1677893641)) (node (lf 2056363) (lf 9002749773083725561864) (lf 2056363) (lf 2056363)) (lf 6510338129) (lf 3457357)) (node (node (lf 1035923583015338118) (lf 8265060178308352278580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125908377247941) (lf 7674584203072756809742) (lf 125908377247941) (lf 125908377247941)) (lf 9224444023324234301610) (lf 3539325)))) (node (node (node (node (lf 1106053) (lf 1008913528579162128) (lf 1106053) (lf 1106053)) (node (lf 7046832137) (lf 7822338327135587500096) (lf 7046832137) (lf 7046832137)) (node (lf 114362498449544) (lf 7969741118750436147220) (lf 114362498449544) (lf 114362498449544)) (lf 9298226494919463764140)) (node (node (lf 1155085) (lf 1008918473160097859) (lf 1155085) (lf 1155085)) (node (lf 35737416605713) (lf 1130533258372415502) (lf 35737416605713) (lf 35737416605713)) (node (lf 16309215443) (lf 936839990548758566) (lf 16309215443) (lf 16309215443)) (lf 16510550200)) (node (node (lf 3556941843) (lf 9372080975723843518480) (lf 3556941843) (lf 3556941843)) (node (lf 105015642742935) (lf 1130534361507938372) (lf 105015642742935) (lf 105015642742935)) (lf 12765696389844770111562) (lf 3457325)) (node (node (lf 172045) (lf 9298023798844391161900) (lf 172045) (lf 172045)) (node (lf 1564735) (lf 936823496263729160) (lf 1564735) (lf 1564735)) (lf 1990885) (lf 3178841))) (node (node (node (lf 4630585349) (lf 954846689523949592) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416811) (lf 8265096220299510841420) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947140) (lf 7969741127546529169444) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7986913395)) (node (node (lf 112711552835717) (lf 6420151563962208682000) (lf 112711552835717) (lf 112711552835717)) (node (lf 29140480991253) (lf 1130494776001740822) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 8590786608) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 139104664395965)) (node (node (lf 7822230218758660702340) (lf 9297942723055982067736) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11511056563710617616408) (lf 1130538760359821392) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 794717) (lf 3408183)) (node (node (lf 319523) (lf 9297978763947629002798) (lf 319523) (lf 319523)) (node (lf 2089151) (lf 7231871351402665394188) (lf 2089151) (lf 2089151)) (lf 16443613413) (lf 3162467))) (node (node (node (lf 1543577607) (lf 1008913530458210348) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877763674276) (lf 9372081019704308629600) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5436432399) (lf 7305739405685070168100) (lf 5436432399) (lf 5436432399)) (lf 16980549845)) (node (node (lf 1187857) (lf 9371720687753653223440) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 1130511269750145062) (lf 103916265447573) (lf 103916265447573)) (lf 135804250415255) (lf 1148555359906676926)) (node (node (lf 12282159251) (lf 7527136356769936703512) (lf 12282159251) (lf 12282159251)) (node (lf 417835) (lf 6124949611188743929864) (lf 417835) (lf 417835)) (lf 794719) (lf 3547567)) (node (node (lf 1026919682161262724) (lf 9371909855430677545006) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1630403) (lf 7969930265536739541004) (lf 1630403) (lf 1630403)) (lf 16040911047) (lf 3277175))) (node (node (node (lf 1677860873) (lf 918839882200670272) (lf 1677860873) (lf 1677860873)) (node (lf 131403384971431) (lf 1130494775330652172) (lf 131403384971431) (lf 131403384971431)) (node (lf 15101206733) (lf 1071946878650482724) (lf 15101206733) (lf 15101206733)) (lf 17114783959)) (node (node (lf 114908697059465) (lf 9371765723749927010320) (lf 114908697059465) (lf 114908697059465)) (node (lf 65424767508503) (lf 138005084799024) (lf 65424767508503) (lf 65424767508503)) (lf 123709622509781) (lf 3547567)) (node (node (lf 5973155865) (lf 9298167903037351002136) (lf 5973155865) (lf 5973155865)) (node (lf 4362575917) (lf 7674593206973476683784) (lf 4362575917) (lf 4362575917)) (lf 6510288977) (lf 3408207)) (node (node (lf 3825524773) (lf 9298122882434240004148) (lf 3825524773) (lf 3825524773)) (node (lf 6912925767) (lf 9076536752677232869390) (lf 6912925767) (lf 6912925767)) (lf 68726792429645) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 1144021517400522768) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 9371864829330008408128) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 882786899415564308) (lf 1663051) (lf 1663051)) (lf 16040943791)) (node (node (lf 5167521805) (lf 1008922871206674499) (lf 5167521805) (lf 5167521805)) (node (lf 3691421747) (lf 137998641790996) (lf 3691421747) (lf 3691421747)) (node (lf 48933972369477) (lf 882806686598234160) (lf 48933972369477) (lf 48933972369477)) (lf 1007731)) (node (node (lf 3556941829) (lf 7084324427007554584600) (lf 3556941829) (lf 3556941829)) (node (lf 9076653869361651925142) (lf 108859906392134) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 2056413) (lf 3408175)) (node (node (lf 14899724438) (lf 7896161321232462676012) (lf 14899724438) (lf 14899724438)) (node (lf 4228309039) (lf 9076861008551869251592) (lf 4228309039) (lf 4228309039)) (lf 1892547) (lf 3342681))) (node (node (node (lf 9463472261) (lf 1008889885857701912) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 9371909871923351961676) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 747687706687225892) (lf 114912724033677) (lf 114912724033677)) (lf 16577880275)) (node (node (lf 918828891447050372) (lf 7526956208386795044880) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864341) (lf 1130517865746268182) (lf 64325255864341) (lf 64325255864341)) (node (lf 48934106587207) (lf 101163660542008) (lf 48934106587207) (lf 48934106587207)) (lf 1139548160517701820)) (node (node (lf 47832447000599) (lf 7527082313574408159256) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115288719513) (lf 1130537661385048152) (lf 106115288719513) (lf 106115288719513)) (lf 8389369933) (lf 3178809)) (node (node (lf 1466531) (lf 7896071250339426730030) (lf 1466531) (lf 1466531)) (node (lf 8657575985) (lf 747674512547692556) (lf 8657575985) (lf 8657575985)) (lf 16443547813) (lf 3178857))) (node (node (node (lf 4765048839) (lf 1008901984982138926) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763625100) (lf 1130494775062216712) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7449698375) (lf 7674728330355460833316) (lf 7449698375) (lf 7449698375)) (lf 16443416757)) (node (node (lf 44531361898505) (lf 8264925050528321617936) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996881045) (lf 137999850209318) (lf 103915996881045) (lf 103915996881045)) (lf 9076798002144061571222) (lf 70927023611969)) (node (node (lf 14429905047) (lf 9298023787849274884120) (lf 14429905047) (lf 14429905047)) (node (lf 1548467) (lf 6124958618387998687240) (lf 1548467) (lf 1548467)) (lf 1040479) (lf 3260741)) (node (node (lf 3154436103) (lf 7084369478396991160372) (lf 3154436103) (lf 3154436103)) (node (lf 11953940565911115702338) (lf 1062926486464200716) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 15503777959) (lf 3187075))) (node (node (node (lf 10268778631) (lf 963875879145463872) (lf 10268778631) (lf 10268778631)) (node (lf 855780147877691534) (lf 137998105378828) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 123709085556881) (lf 882796790993518630) (lf 123709085556881) (lf 123709085556881)) (lf 16577650871)) (node (node (lf 936828446616682632) (lf 8265006115321614434320) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 93696104730989123407855638) (lf 1130512370469748792) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101272279) (lf 3277079)) (node (node (lf 101715094462601) (lf 7822203208151649861676) (lf 101715094462601) (lf 101715094462601)) (node (lf 499765) (lf 747672313524437000) (lf 499765) (lf 499765)) (lf 123710025179345) (lf 3539279)) (node (node (lf 3288653833) (lf 7822284278442500816950) (lf 3288653833) (lf 3288653833)) (node (lf 1035945575395639430) (lf 9076861011850404134926) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15906726093) (lf 3211649)))) (node (node (node (node (lf 1597575) (lf 783709902542848024) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 9371900858127027437632) (lf 11745468587) (lf 11745468587)) (node (lf 1053954476615417994) (lf 6789149499130388987926) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 1144045712696983726)) (node (node (lf 5167751181) (lf 1135030259721961539) (lf 5167751181) (lf 5167751181)) (node (lf 16308936883) (lf 1130512368053829652) (lf 16308936883) (lf 16308936883)) (node (lf 64327403610133) (lf 1062950674377408560) (lf 64327403610133) (lf 64327403610133)) (lf 2056435)) (node (node (lf 117110136283283) (lf 9297933715856727310360) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737953558581) (lf 1130537660177088582) (lf 35737953558581) (lf 35737953558581)) (lf 1728715) (lf 3522863)) (node (node (lf 532505) (lf 9371909854331165917228) (lf 532505) (lf 532505)) (node (lf 12953575599) (lf 6789068428839538032652) (lf 12953575599) (lf 12953575599)) (lf 8929278100447367282850) (lf 3473755))) (node (node (node (lf 10000375941) (lf 1135014318682636312) (lf 10000375941) (lf 10000375941)) (node (lf 90673421238059478307651620) (lf 9298122900026426048596) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 936838887815643172) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329169461)) (node (node (lf 9731956875) (lf 9297843639466133225488) (lf 9731956875) (lf 9731956875)) (node (lf 93091568025198314593337364) (lf 1130538756467507222) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426915254295) (lf 9076861042636729712710) (lf 65426915254295) (lf 65426915254295)) (lf 115457138711704186634747998)) (node (node (lf 10268893331) (lf 9297969744653746339864) (lf 10268893331) (lf 10268893331)) (node (lf 12953526453) (lf 138005084799080) (lf 12953526453) (lf 12953526453)) (lf 15101305037) (lf 3440955)) (node (node (lf 6778429477) (lf 7822338317239982850094) (lf 6778429477) (lf 6778429477)) (node (lf 12953567420) (lf 936825693676109836) (lf 12953567420) (lf 12953567420)) (lf 7449944167) (lf 3195245))) (node (node (node (lf 13355786375) (lf 864790095440904244) (lf 13355786375) (lf 13355786375)) (node (lf 25841409253391) (lf 1130512367248523272) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920488879407054862) (lf 8781541981979301953572) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 2023543)) (node (node (lf 44531361882121) (lf 7822230214356251344912) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857885867424759956) (lf 138001057775664) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 53332287348821) (lf 3187075)) (node (node (lf 48929945346069) (lf 8265060162915189489688) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564843) (lf 738665108900970504) (lf 1564843) (lf 1564843)) (lf 17114587351) (lf 3260743)) (node (node (lf 100617059360903) (lf 7896071253637961613364) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295867589) (lf 738668407435853838) (lf 14295867589) (lf 14295867589)) (lf 16040960235) (lf 3416479))) (node (node (node (lf 10268844169) (lf 1008911876090257472) (lf 10268844169) (lf 10268844169)) (node (lf 3288719405) (lf 1130485979371716622) (lf 3288719405) (lf 3288719405)) (node (lf 15101206673) (lf 1062940778772693030) (lf 15101206673) (lf 15101206673)) (lf 16577896665)) (node (node (lf 1204243) (lf 8265060158517142978576) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1130533261190987832) (lf 101717107957927) (lf 101717107957927)) (lf 1777877) (lf 3440925)) (node (node (lf 119307280490633) (lf 8264952087519248678956) (lf 119307280490633) (lf 119307280490633)) (node (lf 1024061) (lf 74773770403848) (lf 1024061) (lf 1024061)) (lf 123709958095056) (lf 3424597)) (node (node (lf 7046750217) (lf 9371810780636921724982) (lf 7046750217) (lf 7046750217)) (node (lf 14564335815) (lf 7674584206371291693076) (lf 14564335815) (lf 14564335815)) (lf 15906676941) (lf 819734301515366416))))) (node (node (node (node (node (lf 286725) (lf 963849490866397200) (lf 286725) (lf 286725)) (node (lf 7046733833) (lf 9298167919530025418806) (lf 7046733833) (lf 7046733833)) (node (lf 14564237449) (lf 6789149498030877360148) (lf 14564237449) (lf 14564237449)) (lf 139104127590605)) (node (node (lf 11476787339) (lf 1144019869408149568) (lf 11476787339) (lf 11476787339)) (node (lf 35737416622097) (lf 1130511268139532302) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430150867) (lf 828753597881057318) (lf 14430150867) (lf 14430150867)) (lf 16510779576)) (node (node (lf 14161207443) (lf 8265105194513416765456) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 1130522266879852612) (lf 135802102669463) (lf 135802102669463)) (lf 1777817) (lf 3375405)) (node (node (lf 972878684850667668) (lf 7822284272944942678060) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 16980091061) (lf 7969822176946659196936) (lf 16980091061) (lf 16980091061)) (lf 106994141370981130044981282) (lf 3424599))) (node (node (node (lf 1597587) (lf 864774695835664408) (lf 1597587) (lf 1597587)) (node (lf 8633859947400709554314) (lf 9371954901322555981888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 6789149506826970382372) (lf 44535388872717) (lf 44535388872717)) (lf 15973843152)) (node (node (lf 95117487743109) (lf 1144052854756982908) (lf 95117487743109) (lf 95117487743109)) (node (lf 31339638579237) (lf 137998642249748) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406084) (lf 118754235842608) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 114852675792889672658288700)) (node (node (lf 810731505810817156) (lf 7527055291976643887128) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543157) (lf 1130533262801600592) (lf 4362543157) (lf 4362543157)) (lf 6510321749) (lf 3506485)) (node (node (lf 6509764625) (lf 8264952088618760306734) (lf 6509764625) (lf 6509764625)) (node (lf 17114325175) (lf 6789140486433576091660) (lf 17114325175) (lf 17114325175)) (lf 7852630117) (lf 3408225))) (node (node (node (lf 13221798021) (lf 864785697394393132) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 9298167937122211463254) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854109071898083468) (lf 1098968476816900132) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443662517)) (node (node (lf 11745222795) (lf 7822194185559232315408) (lf 11745222795) (lf 11745222795)) (node (lf 99517816152213) (lf 90168544419876) (lf 99517816152213) (lf 99517816152213)) (node (lf 103366625961301253300994070) (lf 1108015258624950376) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 1148555360443678942)) (node (node (lf 100615582834823) (lf 8264961083723387158552) (lf 100615582834823) (lf 100615582834823)) (node (lf 499755) (lf 1130538762238869612) (lf 499755) (lf 499755)) (lf 1135030266232471756) (lf 3375425)) (node (node (lf 810742502000967812) (lf 8265096203806836424750) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 614467) (lf 76974404272140) (lf 614467) (lf 614467)) (lf 7449927719) (lf 3309941))) (node (node (node (lf 13355901063) (lf 864791188510081078) (lf 13355901063) (lf 13355901063)) (node (lf 91277957943850287122169870) (lf 1130537656016338952) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448785) (lf 9076734923155465437220) (lf 5436448785) (lf 5436448785)) (lf 16577880279)) (node (node (lf 5435957257) (lf 7822239221555506102288) (lf 5435957257) (lf 5435957257)) (node (lf 31339772796967) (lf 16845176880) (lf 31339772796967) (lf 31339772796967)) (lf 1549287205854937112) (lf 3449251)) (node (node (lf 5972893717) (lf 8265105198911463276568) (lf 5972893717) (lf 5972893717)) (node (lf 1126004373065187498) (lf 738665114269679624) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 8657838175) (lf 3490125)) (node (node (lf 1035927981061849222) (lf 7896161325630509187124) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 117111747289221) (lf 7969732108252646506510) (lf 117111747289221) (lf 117111747289221)) (lf 1941613) (lf 3359103)))) (node (node (node (node (lf 1138821) (lf 1134986279256612880) (lf 1138821) (lf 1138821)) (node (lf 7046897673) (lf 7896125303430559924288) (lf 7046897673) (lf 7046897673)) (node (lf 118760544960648) (lf 747678908983590932) (lf 118760544960648) (lf 118760544960648)) (lf 1957999)) (node (node (lf 3020005387) (lf 1008918479804039244) (lf 3020005387) (lf 3020005387)) (node (lf 4362477585) (lf 1130534357884059662) (lf 4362477585) (lf 4362477585)) (node (lf 14430134419) (lf 972868785957175334) (lf 14430134419) (lf 14430134419)) (lf 16376332472)) (node (node (lf 3556974613) (lf 6420241640352802766872) (lf 3556974613) (lf 3556974613)) (node (lf 135801968320663) (lf 1130537660042870852) (lf 135801968320663) (lf 135801968320663)) (lf 1827037) (lf 3506477)) (node (node (lf 1279072875734794252) (lf 9371810775139363586092) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 4362592311) (lf 936823497874341896) (lf 4362592311) (lf 4362592311)) (lf 1876163) (lf 3211609))) (node (node (node (lf 4630618117) (lf 963853888912908312) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 9298113888429124780108) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344237589254090412032012) (lf 747687705076613156) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7852679219)) (node (node (lf 774698310208405636) (lf 6641512492847125954576) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 64324987412517) (lf 137998776008726) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 1108015258624950320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1139548161054703836)) (node (node (lf 954862087049461892) (lf 9371729699350954491928) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115288719541) (lf 138002668978256) (lf 106115288719541) (lf 106115288719541)) (lf 6241820749) (lf 3424567)) (node (node (lf 1351843) (lf 9371765740242601426990) (lf 1351843) (lf 1351843)) (node (lf 8657575999) (lf 7674593209172499939340) (lf 8657575999) (lf 8657575999)) (lf 15906676933) (lf 3195235))) (node (node (node (lf 4764803079) (lf 1144008874291871788) (lf 4764803079) (lf 4764803079)) (node (lf 1062944631225090188) (lf 1130481580922486792) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747527) (lf 7674674287159932289060) (lf 7449747527) (lf 7449747527)) (lf 16980549813)) (node (node (lf 1140973581) (lf 7084333429808762830864) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 891803993939427366) (lf 101716973625493) (lf 101716973625493)) (lf 135804116164759) (lf 9408965512754617893054)) (node (node (lf 14429642899) (lf 7822284261949826400280) (lf 14429642899) (lf 14429642899)) (node (lf 1007659) (lf 630578717843881992) (lf 1007659) (lf 1007659)) (lf 8523620447) (lf 3178821)) (node (node (lf 8412526040113556504708) (lf 9298167915131978907694) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1663171) (lf 936825695286984716) (lf 1663171) (lf 1663171)) (lf 16040911015) (lf 3309943))) (node (node (node (lf 9739988966106397196292) (lf 918841539252813888) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 131403384971407) (lf 137998104920076) (lf 131403384971407) (lf 131403384971407)) (node (lf 1712333) (lf 90168544264228) (lf 1712333) (lf 1712333)) (lf 17114783927)) (node (node (lf 114908697043081) (lf 7527136352371890192400) (lf 114908697043081) (lf 114908697043081)) (node (lf 65424633159703) (lf 138005219033136) (lf 65424633159703) (lf 65424633159703)) (lf 14564384981) (lf 3326217)) (node (node (lf 84122774184073) (lf 9371954879332323426328) (lf 84122774184073) (lf 84122774184073)) (node (lf 532541) (lf 7969741112153366380552) (lf 532541) (lf 532541)) (lf 8657838169) (lf 3440975)) (node (node (lf 2617548809) (lf 9298167918430513791028) (lf 2617548809) (lf 2617548809)) (node (lf 5839052807) (lf 747675606690611214) (lf 5839052807) (lf 5839052807)) (lf 68726792233005) (lf 3473791)))) (node (node (node (node (lf 1138823) (lf 774708756306296856) (lf 1138823) (lf 1138823)) (node (lf 3154485291) (lf 7896161332227578953792) (lf 3154485291) (lf 3154485291)) (node (lf 630859) (lf 9076861015148939018260) (lf 630859) (lf 630859)) (lf 17114718439)) (node (node (lf 42334217707533) (lf 1008922877850550356) (lf 42334217707533) (lf 42334217707533)) (node (lf 3691405331) (lf 1130504671472320532) (lf 3691405331) (lf 3691405331)) (node (lf 48933972369429) (lf 936849882931986480) (lf 48933972369429) (lf 48933972369429)) (lf 1007723)) (node (node (lf 5704687637) (lf 7527046284777389129752) (lf 5704687637) (lf 5704687637)) (node (lf 9076626847213796245654) (lf 138001997692998) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827027) (lf 3440943)) (node (node (lf 14899724430) (lf 8265096202707324796972) (lf 14899724430) (lf 14899724430)) (node (lf 8523341879) (lf 6124958620587021942796) (lf 8523341879) (lf 8523341879)) (lf 1990891) (lf 3359067))) (node (node (node (lf 10000343173) (lf 1008913529116033048) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 9298167931624653324364) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306960662733) (lf 828752495148138532) (lf 130306960662733) (lf 130306960662733)) (lf 16577880243)) (node (node (lf 918828891648401540) (lf 7822104113566684741648) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 64324987297813) (lf 1130522263792844822) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426915254355) (lf 9076861034940148318264) (lf 65426915254355) (lf 65426915254355)) (lf 9335178535360133824700)) (node (node (lf 10256632912558071889926) (lf 7822230218754297856024) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12953526455) (lf 118755846742104) (lf 12953526455) (lf 12953526455)) (lf 761933) (lf 3277113)) (node (node (lf 1351717) (lf 8265006131814288850990) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241712) (lf 828739301008605196) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15369543845) (lf 3211625))) (node (node (node (lf 9597689991) (lf 1008901980485607470) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 137997836484616) (lf 1433647) (lf 1433647)) (node (lf 7449665551) (lf 7674737337554715590692) (lf 7449665551) (lf 7449665551)) (lf 139104664461525)) (node (node (lf 3288473615) (lf 9297942718657935556624) (lf 3288473615) (lf 3288473615)) (node (lf 134702322458773) (lf 1130533259983028262) (lf 134702322458773) (lf 134702322458773)) (lf 9076770979996205891734) (lf 70926889394241)) (node (node (lf 7896026202252887867526) (lf 9371810764144247308312) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548459) (lf 6051198663690790535176) (lf 1548459) (lf 1548459)) (lf 15101321431) (lf 3293509)) (node (node (lf 6912598055) (lf 8264961099116549947444) (lf 6912598055) (lf 6912598055)) (node (lf 11953868503918561476612) (lf 6051198666989325418510) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 197919140266084) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 963877535526600768) (lf 84122371432581) (lf 84122371432581)) (node (lf 1071961176664260774) (lf 1130533258238197772) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14027432081) (lf 936839987327270950) (lf 14027432081) (lf 14027432081)) (lf 140204310421687)) (node (node (lf 114358941237388) (lf 9298023783451228373008) (lf 114358941237388) (lf 114358941237388)) (node (lf 93696104703966975552176150) (lf 1130517868027969592) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 1777879) (lf 3326231)) (node (node (lf 119307280507017) (lf 8264925065921484406828) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107765) (lf 828737101985349640) (lf 8389107765) (lf 8389107765)) (lf 123709890961617) (lf 3244369)) (node (node (lf 7046832167) (lf 7896071254737473241142) (lf 7046832167) (lf 7046832167)) (node (lf 14027382981) (lf 6125057704176870785044) (lf 14027382981) (lf 14027382981)) (lf 15906726061) (lf 734170311808974864)))) (node (node (node (node (lf 1204363) (lf 810737553325326360) (lf 1204363) (lf 1204363)) (node (lf 11611234443) (lf 8265105220901695832128) (lf 11611234443) (lf 11611234443)) (node (lf 1679437) (lf 828744798566744086) (lf 1679437) (lf 1679437)) (lf 16040960209)) (node (node (lf 81000834017446539126980612) (lf 1135030264486920288) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 936830094608564244) (lf 12282388627) (lf 12282388627)) (node (lf 64327135043605) (lf 1098979471933243440) (lf 64327135043605) (lf 64327135043605)) (lf 2056427)) (node (node (lf 99516071190661) (lf 9371720692151699734552) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825655861) (lf 1130538759688732742) (lf 3825655861) (lf 3825655861)) (lf 2056403) (lf 3244337)) (node (node (lf 794649) (lf 9298167914032467279916) (lf 794649) (lf 794649)) (node (lf 1581247) (lf 666609717644263436) (lf 1581247) (lf 1581247)) (lf 1876069) (lf 3490139))) (node (node (node (lf 11074117765) (lf 1143997876692082712) (lf 11074117765) (lf 11074117765)) (node (lf 90673421184014633310388236) (lf 9371909876321398472788) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8117504253868195217548) (lf 972867685371478052) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13724936101522781798484)) (node (node (lf 96216999387275) (lf 9371630615761105649680) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025196665124454420) (lf 747687706351681572) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 65426781003847) (lf 114357800075344) (lf 65426781003847) (lf 65426781003847)) (lf 115457138711704186634747966)) (node (node (lf 118207768879251) (lf 9371756720948718764056) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622745) (lf 138005219033192) (lf 12416622745) (lf 12416622745)) (lf 16980386013) (lf 3473723)) (node (node (lf 99517413499013) (lf 7896125293534955274286) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953567416) (lf 972854491231944716) (lf 12953567416) (lf 12953567416)) (lf 7986815079) (lf 3285391))) (node (node (node (lf 10134610055) (lf 1008905283517022260) (lf 10134610055) (lf 10134610055)) (node (lf 61026049777679) (lf 1130517864806744072) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407022094) (lf 7969930278730879074340) (lf 12322920488879407022094) (lf 12322920488879407022094)) (lf 69826975031351)) (node (node (lf 3288473613) (lf 8264952072126085890064) (lf 3288473613) (lf 3288473613)) (node (lf 9002839869819446395028) (lf 138001863180336) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 48934106603545) (lf 3285391)) (node (node (lf 5972893719) (lf 9298077831044803428376) (lf 5972893719) (lf 5972893719)) (node (lf 2056383) (lf 7674584199774221926408) (lf 2056383) (lf 2056383)) (lf 1827031) (lf 3293511)) (node (node (lf 127005875364007) (lf 8265006135112823734324) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369609413) (lf 6789140487533087719438) (lf 15369609413) (lf 15369609413)) (lf 15906726091) (lf 3441021))) (node (node (node (lf 684626317392527492) (lf 1008913531800387648) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 35737416622125) (lf 1130493675953225742) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728595) (lf 1071947978161651750) (lf 1728595) (lf 1728595)) (lf 16577896633)) (node (node (lf 1543675923) (lf 9298077826646756917264) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 1130537659237564472) (lf 101717107957911) (lf 101717107957911)) (lf 14564368537) (lf 3473693)) (node (node (lf 119309428007061) (lf 7084369473998944649260) (lf 119309428007061) (lf 119309428007061)) (node (lf 12953559221) (lf 1062924286098276360) (lf 12953559221) (lf 12953559221)) (lf 123709958062288) (lf 3490133)) (node (node (lf 3825606693) (lf 8265060179407863906358) (lf 3825606693) (lf 3825606693)) (node (lf 14027382921) (lf 7969732111551181389844) (lf 14027382921) (lf 14027382921)) (lf 15906676909) (lf 878301992559493136))))) (node (node (node (node (node (lf 548871) (lf 1008895936393117712) (lf 548871) (lf 548871)) (node (lf 3825606665) (lf 9371954895824997842998) (lf 3825606665) (lf 3825606665)) (node (lf 14564335753) (lf 7305658332095684329492) (lf 14564335753) (lf 14564335753)) (lf 139104127590573)) (node (node (lf 13624270987) (lf 1144019866924638272) (lf 13624270987) (lf 13624270987)) (node (lf 4362477613) (lf 1130512367651176462) (lf 4362477613) (lf 4362477613)) (node (lf 16309199059) (lf 828753599491670054) (lf 16309199059) (lf 16309199059)) (lf 135256306548920)) (node (node (lf 945853788350218387) (lf 9298167898639304491024) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 100617327796375) (lf 138001863475268) (lf 100617327796375) (lf 100617327796375)) (lf 1007709) (lf 3391789)) (node (node (lf 972878684850667656) (lf 7896071249239915102252) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 16980091053) (lf 828737105206640648) (lf 16980091053) (lf 16980091053)) (lf 1892581) (lf 3473751))) (node (node (node (lf 7158066364012550996100) (lf 878307490654584856) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 9372081002112122585152) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 7305658340891777351716) (lf 59928820162573) (lf 59928820162573)) (lf 1949904)) (node (node (lf 112709673787525) (lf 1144052856904466556) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339638579221) (lf 1130537656821645332) (lf 31339638579221) (lf 31339638579221)) (node (lf 8117540287063797563540) (lf 129749620686896) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 114852675792889672121417788)) (node (node (lf 954846693886673028) (lf 7895990173451506008088) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825639449) (lf 1130534362313244752) (lf 3825639449) (lf 3825639449)) (lf 6510321741) (lf 3522869)) (node (node (lf 6510092313) (lf 7084369475098456277038) (lf 6510092313) (lf 6510092313)) (node (lf 1564847) (lf 9002749775282748817420) (lf 1564847) (lf 1564847)) (lf 7852564549) (lf 3490145))) (node (node (node (lf 7231862348606289805445) (lf 1008900885470511148) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 9371954913417183887446) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436432455) (lf 1107975676205858852) (lf 5436432455) (lf 5436432455)) (lf 139104664576213)) (node (node (lf 11745222791) (lf 8264916043329066860560) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573477) (lf 137999849750566) (lf 134702322573477) (lf 134702322573477)) (node (lf 103367511432038939215151126) (lf 9076870070726705397868) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1148555360443678910)) (node (node (lf 118207768879239) (lf 9297978751853001097240) (lf 118207768879239) (lf 118207768879239)) (node (lf 516147) (lf 134149009530996) (lf 516147) (lf 516147)) (lf 1826911) (lf 3408193)) (node (node (lf 1026919682631049378) (lf 8265105211006091182126) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 680003) (lf 7231952416195958210572) (lf 680003) (lf 680003)) (lf 7986798663) (lf 3162487))) (node (node (node (lf 13356032135) (lf 1008906378532118582) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 1130538755527983112) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 6510223377) (lf 936838891037130788) (lf 6510223377) (lf 6510223377)) (lf 16577880247)) (node (node (lf 5436219409) (lf 8264961079325340647440) (lf 5436219409) (lf 5436219409)) (node (lf 65424767508531) (lf 138004547862576) (lf 65424767508531) (lf 65424767508531)) (lf 1549291054346977304) (lf 3482023)) (node (node (lf 48932092846101) (lf 9298122867041077215256) (lf 48932092846101) (lf 48932092846101)) (node (lf 1548349) (lf 747672308155727880) (lf 1548349) (lf 1548349)) (lf 8657838173) (lf 3539277)) (node (node (lf 8486322024707295297670) (lf 8265096207105371308084) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412670172895966150788) (lf 738668411193950222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68726792478797) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 1135014318145765392) (lf 1204357) (lf 1204357)) (node (lf 10920940896786848202788) (lf 8265060184905422045248) (lf 10920940896786848202788) (lf 10920940896786848202788)) (node (lf 118761216065672) (lf 747678910594203668) (lf 118761216065672) (lf 118761216065672)) (lf 8523735087)) (node (node (lf 5167489035) (lf 1135019269370642508) (lf 5167489035) (lf 5167489035)) (node (lf 11215908654132681342992) (lf 1130538755930636302) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8929188018558074372242) (lf 91268055892006) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1024123)) (node (node (lf 5704458261) (lf 6641602569237720039448) (lf 5704458261) (lf 5704458261)) (node (lf 7010591510958326464662) (lf 1130538759554515012) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1810643) (lf 3522861)) (node (node (lf 12751913102) (lf 8265060173910305767468) (lf 12751913102) (lf 12751913102)) (node (lf 4362592303) (lf 972852293282758664) (lf 4362592303) (lf 4362592303)) (lf 1925351) (lf 3227993))) (node (node (node (lf 4630683653) (lf 1008889885857439768) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 9371900864724097204300) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 8781397866791225835556) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577896691)) (node (node (lf 918813498284261508) (lf 6715299469142098378768) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 64324987412501) (lf 1130504671606538262) (lf 64324987412501) (lf 64324987412501)) (node (lf 9003002018649834291348) (lf 936849884542795832) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1139548161054703804)) (node (node (lf 954862087250813060) (lf 6715425574329711493144) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 101717107974297) (lf 138003205652568) (lf 101717107974297) (lf 101717107974297)) (lf 8389369941) (lf 3473719)) (node (node (lf 1368227) (lf 7527136368864564609070) (lf 1368227) (lf 1368227)) (node (lf 4362543153) (lf 7969741114352389636108) (lf 4362543153) (lf 4362543153)) (lf 15906676901) (lf 3309923))) (node (node (node (lf 4764852231) (lf 864786796906020910) (lf 4764852231) (lf 4764852231)) (node (lf 1062952877763674252) (lf 1130484879457419272) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5436399631) (lf 828752498369429540) (lf 5436399631) (lf 5436399631)) (lf 16443547861)) (node (node (lf 26939175854093) (lf 7527055287578597376016) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025317) (lf 1130512369261789222) (lf 134702591025317) (lf 134702591025317)) (lf 135804116066455) (lf 70927023841377)) (node (node (lf 12282159239) (lf 7896071238244798824472) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751533025017898) (lf 7674476113383164837896) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 778327) (lf 3195205)) (node (node (lf 1368103) (lf 9371954891426951331886) (lf 1368103) (lf 1368103)) (node (lf 1728707) (lf 9076734909961325903884) (lf 1728707) (lf 1728707)) (lf 16577781959) (lf 3342711))) (node (node (node (lf 84122371432583) (lf 954868679756505152) (lf 84122371432583) (lf 84122371432583)) (node (lf 131404458746023) (lf 1130512367516958732) (lf 131404458746023) (lf 131404458746023)) (node (lf 14027432081) (lf 9076861023945032040484) (lf 14027432081) (lf 14027432081)) (lf 16577781975)) (node (node (lf 79724123619464) (lf 7822284257551779889168) (lf 79724123619464) (lf 79724123619464)) (node (lf 93694038668630720082395158) (lf 8590942256) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 14564384981) (lf 3244301)) (node (node (lf 101715094462613) (lf 9372080980121890029592) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389140541) (lf 747672311913824264) (lf 8389140541) (lf 8389140541)) (lf 8657838161) (lf 3457359)) (node (node (lf 7046750245) (lf 9371954894725486215220) (lf 7046750245) (lf 7046750245)) (node (lf 12027736550504384708614) (lf 6789149494732342476814) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 13429788191944845590572) (lf 3506559)))) (node (node (node (node (lf 1204359) (lf 878296495538143256) (lf 1204359) (lf 1204359)) (node (lf 3154468875) (lf 8265096213702441074752) (lf 3154468875) (lf 3154468875)) (node (lf 15772262603) (lf 738672805482364950) (lf 15772262603) (lf 15772262603)) (lf 16040911023)) (node (node (lf 3020005381) (lf 1008923970718318659) (lf 3020005381) (lf 3020005381)) (node (lf 12282405043) (lf 1130511268542185492) (lf 12282405043) (lf 12282405043)) (node (lf 64327403610181) (lf 972878680487821360) (lf 64327403610181) (lf 64327403610181)) (lf 2072827)) (node (node (lf 99516071190675) (lf 7895981166252251250712) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653869361651826838) (lf 1130533262130511942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1827019) (lf 3457327)) (node (node (lf 122058542596238) (lf 8265105209906579554348) (lf 122058542596238) (lf 122058542596238)) (node (lf 8523341871) (lf 639588119879991308) (lf 8523341871) (lf 8523341871)) (lf 1925315) (lf 3391835))) (node (node (node (lf 11074084997) (lf 1134996726496591896) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416781) (lf 9371954907919625748556) (lf 59926672416781) (lf 59926672416781)) (node (lf 130305886822541) (lf 882795691481890852) (lf 130305886822541) (lf 130305886822541)) (lf 9224480056519836713138)) (node (node (lf 1171471) (lf 7895891089861657165840) (lf 1171471) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 137998776467478) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 65426915254343) (lf 936856483223175236) (lf 65426915254343) (lf 65426915254343)) (lf 2089087)) (node (node (lf 84023517546404981246148614) (lf 7896017195049270280216) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 138004547862632) (lf 12416639129) (lf 12416639129)) (lf 1024093) (lf 3359035)) (node (node (lf 3557138469) (lf 9298023799943902789678) (lf 3557138469) (lf 3557138469)) (node (lf 106115624304824) (lf 882782497342357516) (lf 106115624304824) (lf 106115624304824)) (lf 1099008066820014244) (lf 3260777))) (node (node (node (lf 10134560903) (lf 1008913530592428078) (lf 10134560903) (lf 10134560903)) (node (lf 34637904994343) (lf 1130504670667014152) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920488879407054918) (lf 891802893152731172) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 139104664330421)) (node (node (lf 5435957263) (lf 9371729694952907980816) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 1130534359494672422) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 9076798002144061472918) (lf 1729453183866994784)) (node (node (lf 1253401) (lf 7822338305145354944536) (lf 1253401) (lf 1253401)) (node (lf 2056381) (lf 6124985639985762959368) (lf 2056381) (lf 2056381)) (lf 17114603743) (lf 3162439)) (node (node (lf 30239724199943) (lf 7527136372163099492404) (lf 30239724199943) (lf 30239724199943)) (node (lf 11953940561512599404548) (lf 6051207674188580175886) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 7449976939) (lf 3375485))) (node (node (node (lf 9731907717) (lf 1008911876090232867) (lf 9731907717) (lf 9731907717)) (node (lf 1071961176664260750) (lf 1130534357749841932) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843409) (lf 972868784883105830) (lf 1843409) (lf 1843409)) (lf 140204310323383)) (node (node (lf 114358941237384) (lf 9371810759746200797200) (lf 114358941237384) (lf 114358941237384)) (node (lf 93696104730989123407757334) (lf 1130522266074546232) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14564384921) (lf 3375389)) (node (node (lf 119309428007063) (lf 9297942734051098345516) (lf 119309428007063) (lf 119309428007063)) (node (lf 499757) (lf 936823494652854280) (lf 499757) (lf 499757)) (lf 1013431976714764496) (lf 3375445)) (node (node (lf 3825524745) (lf 8265006136212335362102) (lf 3825524745) (lf 3825524745)) (node (lf 14564253893) (lf 738671705970737172) (lf 14564253893) (lf 14564253893)) (lf 139104127639757) (lf 684626312694005776)))) (node (node (node (node (lf 1335435) (lf 819738699561877528) (lf 1335435) (lf 1335435)) (node (lf 15772000427) (lf 9298122889031309770816) (lf 15772000427) (lf 15772000427)) (node (lf 44535388921925) (lf 7305739397988488773654) (lf 44535388921925) (lf 44535388921925)) (lf 15973843152)) (node (node (lf 95117487743115) (lf 1144037461594194016) (lf 95117487743115) (lf 95117487743115)) (node (lf 16308953267) (lf 1130517865612050452) (lf 16308953267) (lf 16308953267)) (node (lf 102762089264516544363790356) (lf 101163660148784) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2072701)) (node (node (lf 117108257235077) (lf 6641611576436974796824) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772813337) (lf 108860242092102) (lf 31339772813337) (lf 31339772813337)) (lf 2056395) (lf 3375413)) (node (node (lf 532497) (lf 9371954890327439704108) (lf 532497) (lf 532497)) (node (lf 17114341567) (lf 666609719254876172) (lf 17114341567) (lf 17114341567)) (lf 7315726437) (lf 3539291))) (node (node (node (lf 13221601413) (lf 1144021517937393688) (lf 13221601413) (lf 13221601413)) (node (lf 90673421238059478307651596) (lf 9298167936022699835476) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707800064226900869260) (lf 90166933192740) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13724904574675183108148)) (node (node (lf 9731956871) (lf 6420241635954756255760) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593222676) (lf 90168208261156) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003799) (lf 9076861048134287851600) (lf 65426781003799) (lf 65426781003799)) (lf 115457138711704186634616894)) (node (node (lf 10268893319) (lf 7084369463003828371480) (lf 10268893319) (lf 10268893319)) (node (lf 12953526425) (lf 16845373544) (lf 12953526425) (lf 12953526425)) (lf 14832804045) (lf 3506491)) (node (node (lf 125906229502117) (lf 8265060175009817395246) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953551032) (lf 76972793659404) (lf 12953551032) (lf 12953551032)) (lf 7047274567) (lf 3482023))) (node (node (node (lf 11208351879) (lf 1008905279020490804) (lf 11208351879) (lf 11208351879)) (node (lf 91276186993368266130636814) (lf 137997836943368) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 12322920488879004368910) (lf 936838889426518052) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 13798732086116386390102)) (node (node (lf 5435957261) (lf 9297969740255699828752) (lf 5435957261) (lf 5435957261)) (node (lf 9002857884217955877012) (lf 138001997414448) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 53332287348761) (lf 3293443)) (node (node (lf 48929945346057) (lf 9371864807339775852568) (lf 48929945346057) (lf 48929945346057)) (node (lf 1466539) (lf 7969732104954111623176) (lf 1466539) (lf 1466539)) (lf 2089183) (lf 3375437)) (node (node (lf 819750800901554310) (lf 9298023803242437673012) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15369674949) (lf 7231862345302922264590) (lf 15369674949) (lf 15369674949)) (lf 16040943819) (lf 3473789))) (node (node (node (lf 1006739467) (lf 1135012670153392192) (lf 1006739467) (lf 1006739467)) (node (lf 26941189365777) (lf 1130494775464869902) (lf 26941189365777) (lf 26941189365777)) (node (lf 5839167571) (lf 1098969576328527910) (lf 5839167571) (lf 5839167571)) (lf 16577667257)) (node (node (lf 10134659219) (lf 8265096187314162008080) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091735) (lf 891820486613844036) (lf 105015777091735) (lf 105015777091735)) (lf 14564368537) (lf 3490077)) (node (node (lf 119309428007049) (lf 8264961094718503436332) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953559213) (lf 1098953083654111240) (lf 12953559213) (lf 12953559213)) (lf 123709823844560) (lf 3539285)) (node (node (lf 3288637449) (lf 9298077847537477845046) (lf 3288637449) (lf 3288637449)) (node (lf 14564253833) (lf 738671709728833556) (lf 14564253833) (lf 14564253833)) (lf 16980484301) (lf 864780748316999696))))))
set_option maxRecDepth 524288 in
private def p23934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30a402c8c5f18aa05ec62e85bf1b9a36a463284b71b461d743d087b90f9a17545ae80591b5231942c0866105c63752176c3a7032905ee5fd817b18a907960f282fb06c905ee5ae817b006a115461487d3189a0bb460c805701fe13d427d8d2d066204aa22acdb916ba317c2df83c300b237346d4845518ca367460c4db996ba317c2d18db897f72fec6cacc2918c730ec0fa8c5e85db317c2df83c30cfe1a046328c630c56130417683168eab36543aa4dd382aa00740644bfb9b9a2fec62f8c550b7e2d7402c8da918ca374c62e84b71b461d743ad87a10f7a1ee43e686f31baa0b8c18087d5183137565ae80591b5231940d78c5f03ca17346308c670cbf1ae42ea85810cbd374e6e68c5516ba01646d48c6518be16fc1e184551832374c18b445596ba05fc02c81af18be16fc1e1830103be07942e68c6108aa12c41f78dd38eba1e843dc868118c637462d085d488ab2d740aa800f00fa030c22a4dcf80fa00340644d23835e0c346914dcd989a317c6e5c2091875079e0d781e7031d36a60d78da88ef31f6c3bc4d8d8782168c6c64dbf878636fa318c6310a4204142474dc980ce345a080c1010a410f661e083d896bb2d7461d4dc5835e37126dfc4b907dd2d766df8b5c9b8f06bc1818d0c8f0b142c3c287d10f3137161808d0c9b87018468c4da98ba236a26e0c2e303c936fe1058c5e8fab03f40ad81368f771f543dd4dbd8b4e127431f4dad8aae15ea39bc7e70e6e0d3a176c2ed1b5936ee1cf83ba9b7310146294db7873a063a6dac1af1a1936ce3398314895f00d403e44ab8956143c2574db19b62319a3e9c1f1187502f611080a1017a3482378c7d30de136b63ae8dad0cc10b0e16582c306c91d3e3a784990faa1e342744ccb8bae332a17ec2fd06c936c62b684e69b5f198c2cd47ad8faa1eb42c24dad8f421f326d5c1af03c91b8637087548f8f1f4c3e34da9860607926d3c3c100560f62696c16f1a59369601584d688ab11545f14da38786171c25b83ee9b430eac6cfc55f0325367618b8d9b8eba36566ca85d49b33145c21d4d978b2a186a6cac7a10f71364e3ab87b289af0f042d3849707b1135626a851509ad36462788d8f890a134a6c6c49907b10c5e2e384c107dd0c5618a8359062d0b863de86f285bb0b841a982dc8aef14e42aa85769a1b019c6864d8b828615742694d898a2614341d286c89b0f19b469b4d85835a00f40e24d8381fe04926c0c4771aff14042be4d7d8fbe1c2e3df870a8e1f1d2c3874d7b842a09926bcc5b5039935de04080ac9aeb15640ca41e787460e9c0f34d7387420c3a6b8c7610fb61daa66cc2650d2233626b7c0ff025535b62c385890c36188a6b5ccf506ca18d41504d4d869e35343eb4cef99de14826b4c0c9043a0204128457f873a0eda2bec57f0a1a15f26b3c7f10e830d3c3a587409acb0bcc6b1c7eb0e5b1f443964d618496094c10e80ae8d6706843594d5f810202ba243c4870c6d35763ac87c18faa1f026adc1b1043a009a6acc39b076d1f0e3de87c29aaf010c0934d55835e17342cd4d538b9a01640f1471d8f921c726a8c21b04e51dee3e8877a9a9f166c34d86330a4135363f387369a970e3c1da43d787820f5a3abc7d30ead1a8e34786a29a93036407280e3177518c634d86309a8f0f042d183d68c6318c429046578cae1ac26a2c0ff024d350e20a8527085902d62af83ab0d9502c6058800d016933761d18cdc9a8314fc1ed843c9a7f11b43144655873e1a6433186c88c8f1954323859a9a7b0de42f686a69a771a5c2a0864b0d6934ae34c839f0d951ace0cc819f12a116ae2a186b2825f1a5c35886b30c5e16ac2cd41298252003c09743bf835a00dc2d982cf03950ef61df835107790fce03283f2899f1a6433186c90a2a18da003c7e50f45000600380011a550fce1e584cf0b9e0fca69cc1af0602079269bc3a50d8d34d614f83649a6714fc2204d318ca61a22697c29706211b7636e879109c934b607f81548e6b1ef439a47c5879206b402280268dc31b843e24d2b89ca340c1ec4d298f7a1e42693c5cb0ba609d266bc5370a5626723b7ccd70edd349639387d68d9b1a640f385cd0ba21b32691c5d103c911ae23585769a4310640444d1f8232047c0134d1d843609da68dc53f094d34661e583f29a2f0f2c2e983f29a2b06bc2e981e69a271d44377c7c90ddd1da61c083ba8e4f1f9c3b446eb8dd61c9a688c6970d65343e3ea874e9a1b174c0f247818fce1e02373c6e70edd1c1e3ed87068f131ea43c446e58dca1e12685c7890f521cc2684c72d0fa21db2683c37f19e534162728d038e9e1f543c64d018e461f4437d4ccb8b0a332c3a646c78d321b1a67fc7230fa21f7267ec21b04e933ee1bf83b699f30ce46664cf7818a03fc063802699eb06c40d9836499e7086c1274cdf8d1e337a670c38d19c11be63ed86f899cb33941da4cf1818e0652677c10503251c863ed872099db0f341e7852099d711fc2634ce9852e339e10d838306c933963ec874699c709941a582f299c30a4c1794cdf8a6e1a9266ec1410325336e3f883b50e931bac3a447ab84ca1c6e375871a8db71b6c3d5858499b3334c3604cd78f7e1fb266ac26519a71fb438bc7bf0e2d1c463f3871099a303fc01347d98fb61f623f2c7e70fc9333e045824e999b0df41db4ccb8fa61eaa374c6e90dfd) (q (ReplayFast.packedGroup 6 0x2d140e282270c4605645f98209196a079412287bf17a12f7628684d28f970e0c679413d827a041a26bccbb17c201ec3e58bdf197e03b466285bf19722f440168c1918de00dc6618bdd039616cc66484d70e9a1d5c0f38c210316360c60a4bdd97a230646378beb059a2f725f5cbeb19592f7e65d87cb08c210223e5c403197e2f7c3e58bf297bf33142df8c1918de00dc5f085b50392072c1c183c900e2330c0748bd1049e356c5ef87b30eae079c61080ff17b91f2e1fc87ca9833309c6564be198322f82625c49907b130666568c2718de00dc3ea8c191969309e1008cc4983308246624beb841232d25f4c24503892f865f08cad198a2fa40fa8c9097d301645f44be7995a07d46624be5806e09325f0c055195a2f8465d83fd198a188c0fa815919212f866618c2100a212e466285bf17be364c1f74bdf995a08241008cb518de0efc6e88cc897bb062c60a4bd78b6a072a35ecd670d792f562da81c894fb079c25c86dd8dba1d6a3eac05702e601f23e7c03703891f2e2278cba8f7f00b403f84250f9a344c04e44458e560bca21fc43f0a221112379c6030c450b8607f86f282b309c43d8413587460c4a07ec0fd02b204d207dc0fb0f5e013a165c5a318ad079e0288dbe81f7079c3e7804f184e2f846258c6517ae01445ef8be509721f2c17d8beb062e1d6c17087bf14fa01642e681e51b560b8c3ea8bd5006a0b2c0ae813701f604923e5c1e70f962f725efc7cf03ce309c5f08c6517ae01442028be717be16fc2d18c6717ba0bec60c4c6783ce1f2a632c1e70f9e01645f38c6503ce013c61387bf17c131962e68dab17b60c041048bdc9897079c625850517c9312e0f38c6517ae01ec6138be1009e13642b584b9189531960f3807b184e2f843e7804f02ea05ec5f28beb0ad612dc625c57d120930be1208c298e161b8a3e9c29f090d079e61481e68f93141403e41e78f9e013c61380590f921f4c2e68dab0602079a613c7cf00b2345a5ecc39d07751f3e3e78bd917b607d45f347cf9852013c3e78c2700b630ba3e7c04f0f9e016c2288c4b1a3207d42e58c4298c707d4634415b8932056c2724c619a521d6a5f1cda3096e2f8a62fc53d0d5931762cf8d9a98b7167c2ea4c578eaa1f3262ac7b50ba91d3e3a7865e98a7172c68c4c4f875631362af8194985f114468c85cb185d312e2288d190b9631aa61dc11b020d1f3601687cc9853113c0274c258b4e0f6260cc5d517d61ecc3ab831697f730f425d8c4697d3063c1d183a703bd2f8e3ad8d2909cd2d7614e81068f7b1ef46278c2503ea30d23f3c7750ea11f6e19b83148fa711442278c5a8fa3157c0cb47c98f92312a3e7cc57184e07d461c47cd884a351a317c68d0c5e1a2a3e5cbdb04122f9a3e4cc390412315a3dfc44f089a2fa23dec7b9187e07c461647b983f2082461147b18b9a078a3d7c0d701ce2f6a318cced0c611ea603187cc8d9b06bc36647a78d3a148218bc3c3062d1e863478d3c8caf1a5c32b479f88c6350a354c68f0d510f4e1e083d287ab0f041ea479d863633821f7c3c307dd1d2e1d38cf08d7b1a4435e46c38d221b0a35fc6910d7d1aee34886ba8d4b1a3c35246a78d1e1a9a360c6910d811c063a587008e7b1ea439e477d8f521e9a3b8c7a90ef91d963d487708e871ea43b245778e8615da376c7430dd900263d080088ec71efc3b147238fa21c8a381c7d10e051cee3ed873a8dbf1f6c36f47618fb61d8239fc7e70e7d1ca63f387288f371ef43e547758f921dd22c2c7b10b091e663d785848a171e7c28547978f32142a3cac79b0a151cfe3ca850a8e7b1e74285473b8f2e142a1a7c73f069d1ce639d834e8dc71cf41a746df8e720d3a004c6df001115de371800889d713ac2bb47b7835a35e23c8c1af1aa5121e34d84868b571a5c2d546ff873633ea31bc69b0c6d08960d882248d8b1a6436246c98d321b22365c6990d95078e0d781e283c306bc0f0441b879a106a0e6c1ad0399072e0d681ca838f06b40e341c9835a07220efc1af03bd0f9e1e483e68bc71a742f146b18d2e1ac2357c6970d5d1ab634b86ac854306cc150448f879e123a0e2c1ad03891ad634b86b484d70dec66f417b80c6348a05ac699016904e60338d14809f317c5ae813900ae09ac62a817b009e014c5f18c29035e1bfc61d82090f711bfe37f826b16ba04e402b879100fa00e43db46ff84d631540bd80531852013c5f18b5d0272015c62f87cf0dfe1f323e7c26b18aa05ec0298c2916ba04e402b879118be01f400781550dff0c0437f47b9989a0c043dc47cd835e1ee606181de8f6f13d4204479196ba04e462f81730dfd1bd609d80268de702ec013426b98c630a409c8dc51b99094e2d187550cbd04e609c8dcc849b09341aa8252827309ac5ae813918ba306402883ff18a909ae5ae813918ba0ffc0bd41399832057462f8c19027236545ae805118aa0bec63284bb0b7a0fe462985a30baa1edc3de87911b6104e660c815d18322d746ca82fb18ca12ec0d7817b1a1a0b8c62f85bd02721bcc37a87bd0e861edc3e7826a8ebb016c68c426f8a160d3c137879c8dff372c626465f805e36322c0c3a119d1115637f834f04df1ea439f426b96ba0bec6328c6716ba01640d78c5f0cbe175463085810b9a370433041e580b206bc6a985cd04d609bc0f242fb80b236a20bdcc6316ba) (ReplayFast.packedGroup 6 0x129270cce190ded3a7e13f821506f214cc2f680951d3e1c343a1842e8cef048475b46758cee19d2767c2751d9609da145c285051625d2764c38f1d913b3602f8da89d97017c6d54ec9871a26a2763c29b06c93b161e483cb08113a8e75182de9d87064c0ca805d01913b0601f83e69ba7157c1d58e9103260654335805d1ba53afe00e81548ebb10443ae84089d7b01640ef4ebb8696098275cc3db08753ade1ed8eb589fa12aa160c2c106c93ace2af86c48ceb19d42cd4eb1812a10be232842e9d3f17b474f4ea589f63a92757c60d01693ab61d183649d571c2c7224ea98a3610ea753c12109553a961ed84aa8623166c75081dd06213a8e1af82509d43199c338859a9d3f025411f4135852e04d274ec383037e3a4e10d824a9d17184c30b859a9cb715247494c5b8b76316a6f2c3811bc9312e2318e5a805f00bc62547b984061ee268ac3951a2937c627f8df08b530e147454031806216a2732c5b31cc937f62978dfc984b00bc6124e1186f238425a2c03d16890c5e028831697ab01145ea47b7808a1eda74dc39d1c9d34562a88d149d33199c33885f288d714ec2354e9787460a5c0a0832f0cda0c4a74ac61901693a4e26d8cea9d23157c1d586c89d1f1054296850a9be3143428a86531be13a360a083a3061d3a2e32686ae9d130e04743c39d1bc93a161ad83510c06093a741c6090b553a061d486190d8d39fe25e873a9b5f19a46d747d18756157c05a86c90c2a36ba17bc3ab0fa10bd617b834705e939f602b80ff02da055273dc603015d39de08a810f115936f601e8e7681e300ec07846e18dc236f273cc16d00f939de2d78247039139d619b8daa9ce7193416f4e7189f6103a737c53706f61a9a5c9c067172539b66d484d29cd7190431b45958b2a182a734c0431b05399e02683ee819f176c6aa409d8b1e182a03fc07f019e027232bc541070a195a36ec4b70dba368a732c2cf038d17ce2f985fb0b35398e2ae867302a6134a730c14d02a2009a72fc54d0d2214ac39d4e5d87920f3421d4e5b8a4e10ba72cc5f90be2166a72bc3a30aba054c0c94e558a9215345104e53874605040c74e518aba050c0c847878dce1e1a727c55d0286064a1a2c3970c1e3362121c3a3029e063a11ec243068a08f2726c1a10ffd392e23f84dd094139161b5827d1c8933fe67f82be9c930ea46e5c66b0ab61b223d0c5271b961e82723c27b1c8b085411f4e438bfe10ea720c47f0e7d38fe30c83a90d9538f629e8dac9c77183c1324e39873e33e266ac60f19aa1b0a71bc5d103c138d631d82ba9c67143c2694e3180be077a704ce090fb938be39182b89c5b099438d845a8fc70ddc67d863b0e021f8c7084e2b842a319a714c633091d389e6b186c29c4b1cdc382823a9c470cec1dc4e0d86e20a4c18e81b7056e38341214e218b5e071a70fc66d0d9138760e8825e9c370aac0c64e198e22099270bc5ff0b5538561c08dba9c2715041c08d2c9c2317b429986a89c1f14cc3d04e0d8e461c226f6c63b1bd910be20a842e9c1711ec2bd4e098ef61282703c1db1ae5381600487988beb17f42fa859a9c0701d407c4e0187221afa6ffc3251a9537f61ba863b0d4937ee0528dfa9bb7140c6ed4dfb813e009a6fcc29705b537de28b84409beb1cf43f04df39a160bca215c415085537c609084a89bdf073c1784ded86ea364c3524deb8b9a07826f4c72708b5379e0f68c788dd71dfc37582be9bcb0cfc1dc4de38bca1a9a6f0c37f1a2d377e35f8d6305e137760e882f09bb711ec2be4db18a6e36c26ecc41508b5375e09082da9bab0cfc1de4dd18e2e1cba6e6c6011a21372e3f0877d0ae13706054824e8dc70a4c0e886e31b7f1c5c1304d238d2219741498d2287330e6419a83b89b730e0468b4cf1874e33c23b7c553082a1dba6d8c2931b3b0dd431d811505761c9439186e90fba0634354808b0bca093a6cac60f0d81364e67f82ba8edf1b043b7845a9b1b0b7c1af824a9af3022c0c64d7587a204242534d5386760ef26a3c7430fdd350e32686b09a7b11f439d4d398e7a1fba696c64b0d61348e6b386c29a2f0e6c1dd4d158cba1afa689c18d056a0902686c2af03193416149873699f70dc4296809b19d304540c644f989f233a2678c0c31ae933a629c857899c3030c13b4773839e09d238dc71b0ee5337e3c487ee99a31d0c3f04ccd8b66071a664c7df0ec610ba663c399065a3332662c0410389330e19a83bc997f196c1894cbb838e07142c3800b03c532e624c84e91a5200bc3a98c4a996b059c24c802f1a0a0f62656c0370391324602e8cd098df15740c94c6b84ca1c5c3714c25893a30920acc05f02b1319e39b8705047d319601e81c898af15740ca4c278016072a610c03b025930660318d3885ab01042d982d5039530563c184c297e716d402283e6844b17841124beb81fe0b340954be988fe2f9e21787630f292f8616681ca8b5316a41eb4bdf882e178a5e8c29706252e4e2e981e289af135c5c98cad041633125a2c2c917d1135e5a28cbf080e135a5a2c4d7195a0ffc65d8cc503ea3244226844f00b2331c0ac8bf28f2f1dec3cb47bf8b66072a26bcb45183231bc01b84d700b62f9c6488db50f7e174c0f18581039216cc34484d70f7e2f9c64883311b691efe5f38c91195a331426b83fd197e0fe465c805b183231bc01b8be10196))) (q (ReplayFast.packedGroup 6 0x18d27e0c19f144518d631a82a085630a4c1b982150726099463587130e2a141c37c87070e5a063411c82b105e53dd62a980b91f81358e1ca865d1eea358c6ee4ce986e614c46744fdf83be3af403181809dc715042524cdb99b634526ebc6531bad051e0a38055030d15de2ae8ee2854f15dc153818c9fbb18e43564fdb83f632025c5c1ef17153f661ca8f749e5f0e5c7974fd78aba363a7c2cccd1c4236143db8cc51f09099e0db82669fab333471086ae9fa70e041cc42bb86d20aea7e8c22d056d3f3e1b4836b12f53f361b786a69b27364c7df4fcb8cb61a0a7e4c6650cde17d26a7c5cf1a9d3f1e1488c6a9dc3145c7704fc58222392a2c4c5870b113f0e10a83710dbd3f063078fae9f7f0dd43544d978b22365a7dec31f05750ab638386df055a08ea7ddc29318cd3a0e1c38e829e5b0e1c1b2425f86960a44796825e9f73007400b80c89f6f0c7c1794fb587263412713c6011f1e1aba15cc293057135961ca8f750cba04cc6b242f9872a389c17c4fb3863e0ada7bac5511ee93ec618d8a04913f002c1f345898b12186a339c4f70ce61a2a44cc89f113134b62a08d2c9f5f1054232845a9f5b00cc0574fab873a3ea61bf83ba9f4f17fc3564fa58cba1e727d1c38d0722281a717ce2f0e7118162a186049f33192c7cc46058c0a3e8632486ac9f3f196c1a983129e9b11fc24f4f3d8c961ab20a9c3a302a50a9e15882a7185330a411c457786e215da155c7230e7109b61558238844b09b411247738c1a1dca2bbc6f70dfa1cdc38582a586960a9411c4113872a19746b28d148217042c08985769b67394c0a08f3d1d192e4e14e8364890f0a7c1a4c643090d099e5e28d851891098e133834904c5052633981491b662e4c7a64ee588da3b9271ac1151c69193e327868c9f3b14dc08a8dec9f3712146c54f9989fe1a1a5ebc04517ad3e5e37d8723056d3e567ca89d5064a27da7cac31d0642277264fc325193d3e4e007801700f93e46327859a9f1f093c125803d0f7d3e3601e803b05ad388e1c28e229f170dac11f4f8985b6010416c4f878042004c0564f858a7e110c28d84ac9f0700e421f4f818a0a10427b3cf67006e0b5a78fcf1f13ee0c8c4a84b7383f22dca7bfc65b1da53df61e884309ef71b444cf4f7987b6346a451c87d0da2228a44fc8790da2227a6bec1b1035e09d2351cd7d0d453d9e16b8f67039109066be82409eef14142074f758cba1b0a6b9c2970ca21914188426984d235ca276c48509da14fc1ed84a49ee7053c0a580269ee33db403182729d8f1a6c7634f6f807600f416e4f6d84ee09cc7b5c5cd1b55350e1c28d429ed3002c0644225810a0892796c1cf061d387e1d18f2c98cb3d9c63282d6874b0e9470f4f6785ae16cc16d4f65872e02e4307855308ca10547164ead86f208fc6be86a885170a5c75641d9851607644da4ed585b216bc76a4cd58aa63352702c0950bda08f2142c035024d0766142827f1311075e0ec81d71c09142622d8509098d3d8e282868c82a715740a981969ec30e4c1cb8a069ebf0e7467c4f5d840631e279ecf3d06253d6e30a86c69eb3147428984a68d6b180435a4f538ba21a126f3cf53187e379c5bd4f539ea607ec1028c22828b051470342c786be0b1c1254f57851a0a0c4da4f55970632040f68c489ea72d6c0f78b669e670e0c0de8f329ea300540ef4f4f840e082c0f98c849daf122c33286451dad3d3627b84d49e972dcc5c181f517213d2614b830e9cf739ec1244f47832601740ca4f458fae3d0e3f28d149e8300cc03e4a579e7e295c1048a5e9e7f295456d820d15c9096e172825a9e4b3c945b94f3d8ba2017c0f147c9891e148235ec18500aa1f22162c2c506c90ba639486f684b70e4c174825b0d79373e02a8dce9e7713dc7934f39872e183c2a98f1719a61b0a79bc05702a93cd639682f49e6700cc1244e379bd638dc3634f3180b236aa673c3a719cd3a762fe8e9c99d713746754f2f8e223c5e3078f169e5b19cc0a983129e5704c40c944278a66109c3534f298016077a793ce370272077c03184d49e4b2d940f78b909e2f02e41334581852e3bfc2c0869b1e2d3c8e099865d05e93c860a881909e3f0ca419089448d9b157c1d586cc9e173c2c5024ce38abe02d47488193032a183432d8131016e338a78ec36f0d493c6e1c2864d0b5217e476a4f19870a385a78bc2970b020e8434e83109e2b194c09082dc9e2718042d44f118c0609323e8c0b50c221f42097cced025d3c3e30286b49e1b17447594f0b83a22732784c60d0cb63aca6cac5531b293c1e01f84a69e0b1f7c7084ed183663b42781c21b075218647408ecf0ba233f26f1c7d91bc537de2868df69e031a7410f83649dff0e0c0df865105b11bd609f86f49c33085470c4c4d875602dc6264efd8ca20b72699c08b1a653bee14c8ce69df319443444edd818e3b7277bce0f19a23ac277ac70b0df93bce23686f29de306f46af4eef8c561b82776c19501023b0a775c55f19b93ba62a285209dcf19b47484ee587b610fa758c5330bda3ac2771ce6103253b8620c8ec28d9b1b3402f8c4c9dbf07441908c709ba73a443368dd287bb0f743ae4edd818a009a76dc117004d3b660c98cef02a93b5e14d86368dc31b846124ed585b20b6c02081c89da714143444ed18532009a75bc32110d13aa629f83db1d52) (q (ReplayFast.packedGroup 6 0x19e4076873505c6236c0d4832a82c300dc0b68d4482b72be424b85a709b20fa41ab851906ba147409884b902c213442728325076e2852075c5a702562a9401787531a52171c55b84b902b5000600284d90a3a144c252803706c60d742df902d00022c3434481e7157205f40758ad903ea2baa0bec00102f91a263ac8d0f005e2a9c0be812b97c20b3409585af01da3312000d02d0b7e001481580010d121d563aa8ac904122b1a3aac1f903ea2b6a344c5c7155607d455645c7806e11e43ea42eb959607d456e4001800a40b42df80590b8e00040f3875b0f361a2424b849b161e2a5c315902705c60bac7988af10b0e2f82344c0370eaa29f2000c005205a171c02c803706c60d7434480eb15762ac424b80010eab055c36ec47900f9000625b80010db903ae02c87d5060203ac7b68ebc8d13001426c902d0d12171e2df800505f605ec2e381e7155e082455645c78b7e366a002c00515c505f657e820915d500160be80050b8e2cf42038a6704162bb22e3c67f02fb0fa459785bf160a2cbc2d185130a3a11e420683bf094a2ccc09583d3154104ae01b82cd02f23e4c095400587d22b8c0028b2f156a1032002cae30b8e0f0c340840714b21d5452f8a650b4617543da87b31a1e1d5c6128317149e29445f0817d17d61244002475595c61f0c28c835d0eaa064a3e1cae314b21a042e38af716762a942d3862b184a12743a687530eae1f0c18b8e67156e12c40bb86e10c7a2cfc15186a1166e16bc82881cb15a6003c005830102a92bde34085c70b4617543da8d0f04162bdc6128aea95ef082c5494a59960e101c52c820b15b91d560bb84fb17d50f4e3aa8c24800b161c2d78c19000a29940fd8ad8800b168c31585d50f6a343c3e08da707b20f4c31e800514c12b8e8298b2f15ee0824571505588a61cfa829c407040d35be578820915b92ad601b8b050b46171c289851d077e129459985d50f6a1ecc6878757184a0c5c5508ab5059a35ba828cae503e6101c52f4be180822f82076c36306ae03b2827c1a111ed413628f8513087a36f421d504b86ae0d741dd50498d662dec45c819b11e503b6076824e951b1134546504786c60d5c0e281cb0b5e093a822c1ad0b6a16b481e50418b5a294c8208a5ea087294c820c1f514a940fe57081f515a140f656981f315c940ee23c8802a04b2cec5838b3d154a18ac81245ad8d3a1a6c1e585aca073288430789b2800b179c00287ac97d701045f54da78b46369a819c69d0d3240ca81bc42907ad40d65688053162140ce2e5861a9adf05b46b750318d3a1a6c0d683c90b6a166a817c5bf0b822b3a816c5a30b422c32815cd9b03cd40a619d8d58a04f12dc2e38660a04b0acc37040f1806a03c267bc3a7032633dc0ca44e594fa12e42c184e50c7e1f043c646db8f0a13222e1c5c30db5327664e84971925408e1d58192a0431be40c6501f8a361444252501d8ad2013a80dc53f094940661c086ae8aef0e742bb5017867e3d8a80ac00d001601e47fd50138bfe3cf2808c3811c2d403e18d83b49c1306dc0274bdf89f610222fbc5f717bd309e6fe863b1c1107860f081df0b0e309a6cec1c5038e002c2c38daa970f0db45c34607870e181a6cac3971b29348e2978d9c8dc70e4c37142e1872a348a02ec05d05c140361ca89a6991308040f48c88a00b0de43524b8786ee2e1a164c1bd05913c5619e8f149f1b005400580b2827b045c09e4edb9c1e230a5c7c015001602b22d6c5d30b3510de21b85ac970b08140f68c8896f32e146528b79041a325a2dbc651037e16da5b6cedb171e07d45b64cb1835a32c27b7c1a920093bc61c1824b1de2093a160cde705822b9452a8f3f83f62b1a103c2071e7d3d3e7b78d5e970f0dec4c5429989120a6252bc03f0955081e52b820704162be25bacb8716e932c60d8824a891b16bc305413d891a04f25c2cb85040e08245c74b85970a082c6584edb83e6082c6464d499a92253426f8a149a93138426d894e969f34544f94043808a010a163c383058d2d365a78d4901be039c5a64b879e9e2e1c0fa820916d12e1e7a78b6f03e22e1a2cac58b0b292d7e76d8b6d03d22d7a76dc1ff03e630aa61dcf8d0165029e053802685330a6461d413d853204f204ec58701393b0601d8eda9d470a046f34d8d870636322d6c5ad1d810b2608e804685830b241604c798342238a634cc6918f207bc1028b6c98f32d7c0fd8c2a98d331a45c781ed19192dee2b081a30d6606744584043870600fc0218ea296eb2dd46388c79041a2d9a5bad00d16f607e45ba500d83f607dc64c50078532045c083405f80ba017c7a448bf917e401c4b88289119922fe14688bea0170e341784ddd8726377245fc281050e22fa804c54909853afe00a8ebea00f0a0c13d88c2a00b06944134017802e002c0964f918c863e4279ec5411e79400613d9000a0071c1c11d5001842a09827ffcbd51c423ff66c2843e9ff713fc68f81889ff30ccc1de4ff785263f0a7d8cbfb182d0c2618483649ad708946b54b779f6227b231ac3ab1dce372c0aa4309861218d25a7cd49169e03745bb4ff5833e21e27f9c19f10f93fc60e882631ba20bd27f7c7bf039616bc3574f69801a3da27f6c17303253fae1cf8fa89fd33e4c79b4fe7806e01f2303c6071fcb19243574fe3833e27727f0cba9169a07ec5df46358206) (ReplayFast.packedGroup 6 0x6b48208a5a80d3118434e800107921a6c2da80691aaa189a034c00100d20fa4017846117aa2cdc301807e81c304ac5eb406980022f5c0959042805f118400090310bca01a4070802f14b601a40708a5f14aa03ac03480e1000216d41e4869d0d3635540be40e1800240c416081e70b9a082458a80e115bd08260f3800117aa17941b18357049e082481885cd089e1a220f3c00117aa17941b18357049e09640f3820980022f5c02283c906c214740d6820884b30b0412c8b1885830fe400042598bca00045ea836306ae093c00083f917ae01141e483610a3a06b42288a8704130154074808100fa1f1437a8ec1020d079e2278a8c82fb113453140ed9a622f5a034c5e501da11840009031005e01a4230840e82b72f84254412b80d20d8c1ae820704160b02076c0010bca13ec69f8bf280ff39c45f9405b889a2ce2017c5cb0c450006017846100b601a4000807f0ba6019c68c84f5082101fe02d83d32079016e02d8001800200bc58a80ed00022c042d1802f08c241346de81e714de2b7c113802d084a1f343a88d0f0dde1ed403f8a8701c2056458c85bb0ba903860fa8ace80b706b409580e100b629842d785ad208503ae0fa8a5280b700bc230805b01d60ffc0be8b410b962b9c0fa8ad504122bec0ad875c82fb0f2c34e869b035a16bc2d6859b0b962ba40fa8ad681d706b40758b090b5e16b417540eb8b7600bc2d185d50f6a343c3e6803708c241340d680eb1b7a16bc2d6875281d729d427284511515038609583cb005e1184826869d06c61a6c1ae85130a3a06b459b8b0714be36f42d78a730b5a166c572842515a6172c0708b3904ea096446783ff07e201ec0f88b2f137a249457c84dd01d612944dd415b8a3214746e28e6c825700bc2f280ed88c218a2017c00102b600bc0768317162903b60178001162a056c0178ae500d2081c0f9812b15a500be0ad8303005d015e02b8e78805f000401780ed15e6082456f40ed87fa081a017c02f07fa2954095817c805f00bc2cf800114b603b468787b50baa16f481782fb16390c0e00083b702b60c0c09583d384163cfa181c069040d03ae34d86970b660b54075412b8a3214742e98db500ce37141818d1907f6134a076c0011602144c28e83bf1636309454d812b080e1292017c001005e2c0458b85af15be2c541e98a5b006e072c151820915e60efc1668b1b01da2a6a1e9cb15076f082c56f402f835a00bc59b85af0b5a2b9456981f3062f0ff452f402f835a0c5c2d685af07fa00ba18bc17d158e07ec1fe8a5482fb07d410583fd14a5056e00081ad16222c8c0ad8b250b5e16b481f415b96460c5c0008b11164605f45948b030b46056c5688db51b8a0b8c1818ab3165618ac2de8ae10baa1ecc3e3866109762c841ff820b14b9056e0008b11164605f4594815b044e2c0c2d1842303820f4c2468b270bae316c3da87bb076e17ba246c3cb0a3206b467b903287a72c8c2e085a307a62a7a211cb230b8206ac2d183c107961a7428f869b0a32144c0d68d4f17c2166c5958a9f0b9618ac6128ccb164d05f60008b1116461a6c34b81ad0b660b542d6817d01d71a04075417d95a207e457a415b80022c44591904d06ae0d840d6817d14e2079c592815b165216cc16a8e65199a16b47b38ad103f629720adc15b062d079e34e86970919056e58185a30852056c68787b5076e108c33f81e6884718e458185130d2e147459084a5092e28b21dbc6a11659079e59585bd0ba905f65918b03007a36140e482a30b662ca40b082cd01da2a7a0b0c317164503b62d18c250dc2343c2c18c54800300040be80ed1646058459481e70e690c5e57a820915c1079e6de85af15c2082c10481f514ba2bd4568803705f62f848238b2b076e2a7a0b0cae10416082452e83bf15e903b60be8161084610940768b371b7a29ca076c5a702fa0584212875903ce36f407641e78b4e05f40b08425062d05862d3816103ce36f4539844f0eb229a20f3c1610b4e00041f4879715ca29cc2278a8902b22b4c0f981f114be079c57c47978b4e058418bc759089e16fc5458689150217341058209149a2a0c17d8c19151e29ec62e83168eb300041f481590ea61d64563820b0412294c0f38ac88eb300041f481fb03ea07e452a8adb03cf015407481e71fcd1d4e53681f514d505860b08735800218a20b0c17d089e00b42d385af0b8e2b9459f80e102c22a240ac8ad282c305f4000904d0a261a5c34c851d03e607c452f8af9077e2f840b08b3b095a2a941eb849d0ea228bc51687750d9e11a2344ca89150207d453f45a782fa11342d38b411b7a29dc59c85c78b7e0b2a2d3c5e50002188a272c0e91abd0ede1518eee82fb05f458343b186021ea20f3c17f081105f60008b03089a113c5858a8502b20baa0b0c5a30b4e2cea0adc02d206d03b62278a68800b11fc3cb8e4a8003001426c83e900021032075c2cf1eb21962017ca6104162b9a000c00500020b541df802f01da03ac54a8209152503b6002800105aa0efc6b7802e81d7001400082d5077e00bc2df8252805f13647ac8b07154a126457c84d906ae14641ae8513167e0ee42bc856d0762285a000c037000a136434d83570a261a641b0851d094a00045838b3b0b4e125c0758af902b62adc0b082db154a40940e581c5005e059c65a82b30b0e16bc3a98cb90962)))) (q (q (ReplayFast.packedGroup 6 0x165c2c980130042068c122839d0c361a24061851901ea03dc059837f03c90bee1ce8768848b016c1e585970b26186c06185930b2e0f2c30d81f1006203d400d801300420e9c7298f6d043602ca0f8c3cb03e209140d1888883e309140f882fb1ede40ec0d384790ff107c62a68245006214ac0f88461066615c40d184d907e10cce348860d0f461e943f287270d821aec1c8886d10ea105473f8456848b09141be83cb0b2e164c68b861a851f3124129cc6d03ea30ca122c245034637540d0903a848b068c018824503e2009400981250ac21392122c3cb0b2e164c30d819d1b72209a0f8c1f108f218d20f8c3cb0b2e164c30d8db903e1082614481b7174507c61e581f0806311b41e5820900620ccc0f8cdd50397067441d86cf107d00c60d0819d006211d41298634806307c465181a10346158c66083c9196e10fc20e85610b1a004c018804f0392072c054851d048a18d419c857e806308d40ff803103d22e343a88c8b0e3a1e4412a828e8ac7163400986030c3a328c65e82010392013a0f8c3cb0b2e164c1e683c908c207c421d843f0a1a158c30d82ed81860bb2344c0c30329158e0098021015a06840ce86350ff20dfc74343338666229c36a888886671b4c367888283e317942308209079618342b786891cde158c0d0819d0fae1f940f888130c6a1fe436083bd072a0ccc3fe41f188c206740d183cb0b2e164c012861b01860e9c0ca818f01ee15740f883bd1a2e01fc1aa830104e51a261e585970b26006c0d181a1033a220c407883b073a0ef419983bb0c360d540618f6c8cc3022c07a463f9006066441346358342068c401462b8a061fe20f2c2eb03ca1bfa1b1c00106c60d5c12546238186313a2f7c7f9107620a477b88168baf18d481145c988f201ec07b405b833a209a017c05b005d16b6305862887970eac2af81930796009400d85ac879700841e540b981723eba103c67f1d2107c64138467040e200a0ddc1f1037621f22dec3a302822f422dcc65309fe3a9a2d6c2070c690f3e23c86288797157c2d641f1833620d428281f085f70f2c1e784f70aba0bea2d9c3870c021aba2d3c3871b9916660db8287186908262a1820883c70eac6e541bb877a0cfc28e83bd0b32354c0dd41cd85560ada0ddc58d00260734425885710c206ec2c980250036078c0db827b18462fdc0e88125066621a22ccc39b1aa621840dd858d004a006c0098de1077a0eec42581cd067e0cd41aa81251eda06dc5fb80c30512202a269c6011d2506ee0dd84d309f606ec41a81090792134c08684ab0ca621822c1c3ab1c9d06ee28281ba85b719341c282da8847311461881f316c5096619f8188837704240dd82591d12225408a8861067a160a0ddc1570212163400983c9079e008421184a70956346c286865319ba21840e5818b10d20c740f8887d067e15e40578bc9178e2e940dd8cb883e30f2c1e4819f03e2202a211c89d021216342cc88950846169c32c8f5f0b0516b674a83ab1d85169e08485a7202e21f22d3c423030a05042bc880b07923adc1468c9d192d108e2d384231015169e19f887d066e21a41c6833d10c20c641e583c9051a10340b9859f1b42228a2cfc37519ca37f22c1cff3031201ec405457980f6062228fc50d19b913962cb858d0026008428f84e503161474059860b17a615e40ce88170bda20ea2bcc89d0bda212a289c54b08c61e82272c51f0026008428e8513016606742728b9e8a3f22340ce88288a3b147441a819b1f5621f228ec1a3033a3eac41345139096004c010888d0166026c5cf44e58136205a269c895021e20d2246c7270ded11463ec8dfc800f001c2b8442387960f240f843f187a621f41e583c90342067440181f1104d08261e683c91c85038e29e8697041103661f880d901c62f021f8cb7d01ba2d421e9c4770af90ede32c868c86c30cfc03e4317840207a46464303873a315a17dc14309a10bae1cd8d5085830e9c72742598c960f241e78ee284a737543fc4209879a0f3c2ac8520840f0f2c1e4850503e301ec20641e789ee362a0bec53b1cb905861be902882b70eac095c37d077503b63808e8e81d71a642ab8cec81c316f4129407f82e63cda034c5590af1016e100802f04063252017ccaf03fa3282000c02f00d2058402d802f00d22c840008bd7054640c42da8bd50a2614741678be1165212a454f8bf309362c8c2d086f30b9617342e48b11206a01fc595406980022f5c034865301c101a6000805b00d216d45f085130a3a12a4070c46d17e501a60008403040d016e034802f0002016c2028a5d04162b82034c4010001016e000802f08022c8a017c00100d2101402d80012062038401785d10ea900be070802f01da0002070c02f00d200042da85130a3a0efc0ad402f80022f542da83c90d3a1a6c5f9802f1aaa3bca017c00117e62f54779800117e601a4202802f17aa03843018b3081c3000403483f9206217245f9805b005e16e45ea80e1077e1d52070c0e10c062d0a070c5a10baa180c3d98b1715aa135c3ab80531b4501fe3158da31aba18fa02dc069005e00042da8bd50a2614742028b3700b60efc5f084a90c062fca02dc06900022b941608b150b6a0f2434e869b15f207c45698d5500b501a6000806900fe03848228b1481c301fc03483b7035a00042da85ad01c201fe00080690b6a) (q (ReplayFast.packedGroup 6 0x160619885808fab0e5c66a47d1867a375a339c3370ce51f1e1cf8dca8f8b367c02e8c4e8b733c545ea85b88c130e1c3048dc08f87360442943a9870e0ea23ddc0a91e211d666c081a3100d1d4e0e88c0e8dbb1a5c79640d5835e03540f48c8103de32aa0f4c1e90402323a281c6dd0f52208a15dc31b05260aea1d4c601196106a62818d811fea032c0d48e4c836306bc0d883a889a70e1c26945038196140c00f4149866e05221d4c3a90ea51d563678d148cf719fc33d82dc8dbb1ea43ac44558a863e9a211c54d0d810d8636a86d311490ad634c83ab19e908d629486cf200907fe13d86e283db06dc13d8c48803f0e7400f41cb842a3532071c7e91b29037622a8cfa819b11b475c401f839606c40d9801f07020d9200fc01f019a37542f286290022006436e40cd803e0eec1de837d0022008c0668dd5024a36040d781ad03da1a046f380e316da03740b288310ada0352066c1ff1baa1d5406686a110c6043441b40cd835e06b4066881d1eaa0ad411a41ff8022008c6ea8d81024a07fc3dd423596ca07cc61941ff835e06b40ff86a110c606dc5fb8bf503e62d520ffcc01046a3042066c0cd046a058c5b240cd82c62e0a00fccf5003e03346ea836083db108c0ff8c7f03da2dfa1b0cd81004600441be81250f760d8442e88310f7b06dc08680dc86c306bc0d681b11bce09ec0ce87f5103203660618272819b33d41be8361019a03646c08dd50f77211c0ce8814851f318c61540dd835e06b406e40d9835e004401181ad1b02375409280d9106206dc08680dd97ee2fd40fa8bfe81b306b40db80d50ade11e402740d5835e06b414740cd86fa36046ea87bb10b902b623a80f8803f06bc0d680d5003e310463d81ef194d007e008801f019602b406c80df019a03743de40e781ce31d23dec1af18ea06b402780e783de328206ec1af036200640d6801f0c3a09d40648bdb17da07bc5f840d9835e2ea40d68ba303de2efa06ac011003e032c05680dd01ce035406c87bd179a06bc0fa8bac8f7b06bc0d88019003e187413a80c9172a07d45cb40d981b2032c1b0c01100320d841de47bb833a20720ffc1ff03d22dc23d4c19d033621e23d0c55909f1140e1bf8011036206b400f8e7b196101a628180688f3704c4089407980f2352a3cbc65d0cc51e1628087848f2310545f347858a7a01a23acc1a310611d56421810d10291d4e30c82748cc70a4c7db45e38cd2198c2c98f3c8a2317c428886cb0a1a145c68883550bc514461a8835b1a2214442f147518be634da13bc277019e09ca39ac6c708111c7613b8d7d0c5502be00a800b015d1bd6347852f0e7511ce2ac84728447088c2fb46f3874e030c0c746ef84fa352a35dc4cb1bf912963488447089a1cec3f486ba855b0ab47df43cd843634741398cf3079a09221abc4a91cd2129203cc3570e8901ce03c8073004d163e358850d0d9233d42f74013810200ec00943118b1e0cc414b85910b0e0c42363c5db0b96158a267cd2d1e7a0d4c1a884cf0d8e18542c946e18d320eac67744738a7611cc2bd4013802632422bbc0130aed1a7600990148d37004c768468980263fea33ac0131f2119ae0098f728c8f004c37a463f80263f2231ac0131ae518ae0098edc8beb004c3e84581802616022f9c0130ce917be0098dae8baf004c74c40cf8026033a2e1c0130be90c4600983108b5f004c74545ad80263a822cdc0131cc1165e0098d1e8b27004c72c458d802617ca2bfc0131bf50176009805c8aeb004c6ad45738026191a2b1c0130b35009e00980268ab70f0c2e145578ab619ac3624539866234ba28ec47f09cb14bc61344cb86ae1f5a23dc04d17c50fc60008ac087a70d7c1aa82d6814f06dc11e40a18026028405340f181e204921e5cd4907950f3600985af019d0f2e50b8a1d09ba254200dc3a302820cbc5e840138026006a0f2c0c31ca5016e2a8869108fe14942b887a30fca1e0435d90550985006e00d805b0c6a07921e4c3870c0234ea1abc7e51b290ce606183a71a390cce1d38ce083771574176405b9b0206ec00d81a300b5091604581fd86f606320f8c5e51895008623c86268037004c6ea801b03760674010417d8d9e383a009c479002503ae79281ed040a323a018c7bd006207f410081e9190900c60f881eb1eb9006e00d83d30aea004a00dc3d30666004e313801b002606ec238817d0c060f241e6853b087a3e1c07582448037006c018801303760f4c2ba83338ae6412c67641cb86ae0eea018c01b0b2e164c0188de11fd6186a071c1ff03d208045b740318062165c2c685ac8063006c2cb85930702345c6dd861a8037004c0dd801b006214dc071888e806314d400dc0130376006c01881cb0c7d00c600d886d002606ec23d8245082a004c0dd855707a638f46d688830a721a3c43883ab1d22140c0c9865b104e04c426588750a9e11fc3c28cea803700c400d8245802606ec2cb859319e2186a012c0010491006e00981bb07a6140c00981bb0aae009400d85d683e331c40f78c9883cb06ec0e5c50307a500c600981bb033e0f4c0cd862a802707c40f2801316f6141476240139baa0f2c2cb85930026186a010c1a10ff1004e1ce81cb03ca00c42cb858d1b72004c7d4860a8027008400980af1a0e06742f741cb8796165c2c982450796072a122cdb90c35079601881f10796) (ReplayFast.packedGroup 6 0x66c41944319b0210c444585550a6214dc4499013113515566c08555109609bc43d873511420e4434883c7078a1cf43f786c11012183c42a48099b021554137887b0e6a22841d3819f1c9e202444b81e5109910c66c0826f10f6212c1e283c70e6a228434885350e7e1bdc0cf88090fae15543af87770862226c707884907221cf43f786c10c1a18fc19c8854886314d46c083c1078a10c22aac84b1b0209bc43d873511421a441e083c7078a1b4444d8555111614d439f86f70ebe1ddc218c82b10be16a478985e51092026c218482b8a6a360441a88490b4e16cc2a086391056224a41ac5351b020f041e2809b19f610c444987598bca3cf22aacd810e6a2284137887b0da2226c4258691078e0f1480985430bfe224c6a186ad0a62217c31c873f108909be6c0883f04de36042aa888b0a6a1d6442345559b02155444b8759873a360439a88a10256217c3ac8cc310cd15566c0826f106a14dc808889a84df36042aa8893101209bc29b8e13113509be6c0873511421a441e383c510961cfc39e85ef0dee1fbc3988783033220cc41b8897073a3eac4248377012206340848cf910be3fe443383950cba3f6414986350d121834307826f0262136442a8213030a09d418c8dee909b19ac43348379b02066441b484b9b021cd42a988a08aab36046ea88330aaa066440445559b023754419810f0a620f041e385550eee127c26e8847912e20d66c0873511421a441e183c5060606ec05b88550aa6183c41a45559b021cd44508691078e0f142aa48458eee20aa39acd8103c6225c6d081310abe0eac0ca80b70a9e0f1c1e183c51d2202d432d860d0e6a13222eec5dd1a2114463088510907f375441946db8a6e1a3c1e383c3078a1b6a415c3c1078e045425141978aba06b40cb44e187b6178a26fc4df09c220fa26fc82b09be2242421c3db08de210680f843c907f136c41645ad875616b2079c47501e520ee1e083c70a4a127a41bce9b106520d62f7876b08bd208e1e183c50a96115a2abc6150aad1ffe1e183c50a9611623e2c46508591efe05f87be8f87394c12187bf8176008a3dec3a706c2063a121c0bf04851ea62a486888f0f204468a83990ff51d662a883950cba04cc31a831f052637ca3a8cc4d08bd0bd60e882f48d130f1c1e18688898b1a442a884c48aab154c39f446b8aaa11aa262c3c70786131239ac78708bd1b1e0d4802307ca129a312c6250d3b19040d8463f8d220f1c1e2863e8d1317bc60a46758da23652335c691078e0f142a88d391a29191e14b8e1e8c7f36542a98d38898b17bc3c184c48a7718e435385e51d5111c629d84708c6b0f1c1e1865d099118ae03d81828beb04240c44317883206a2147c317051d07de6598b9103ee323a2f9c21b1f1d17be1e283c70e75178e23684108baf15cc0c944bb897612dc60f45c3852637b2267c0e91e81004600884ce83b700440ed45af8022178a2d6c0110f89004e00880128b3700443a84073802201ca2cbc0110d8d164e00887348623004418840a1802202822bbc0110aed1636008869c8b030044344457f802219d22b9c0110cd5158e00886468a07004431f43a9802218d21b0c0110c550ad600885f4841700442c04201802217ca097c011025d07d600885ee83e700442eb41b38022170a0d8c0110b5d06be00885ac835b00442cd41a98022165a093c0110b250496008858c81ab00442bf405d80220172022c0110ae5009e008856280470044013401f808a1efa00cc0cd0a363de2008c011003206a41d4801f035a1ffc42280d500f6049c41187bd10b5004600c81a90752007c0d687ff01aa0044011807b024e04920d6c0d5035a01ec3ac41ad803236041d481ae824f00640088023036606b409340d580320ea406a8d81035f007c28140d5835a06bc6f380190752360406a828700320ea400f81b3035a209c42d81b7036207cc0fa8b60836306bc0d68b59041630b206ac01f108a035442382810da621040d8884c80632fd41008c0c803300647d5801e803306bc0d680310032360406a81b106c1006600c82b50502035442c86d50f850ad600c81af035a213c14187ff01aa0ad46ed836110f2157c74883ab1fda19fc2b68b5e856b208c6c087a8803306bc00c8023035a035441a8d8106c23b9c15a83511b96055441b81731bcd20de0d781ad006120d66c080d51b420d82418c39719b1049e1c28657024e39ca414c5590a7a382a413c33d1e3507ae0f58c8e8af732cc64381ef18a103ae0758f25186607ec636436186c22262238c55908e215ea3acc1a90eb120761d386dc86c30d8444286cf10fd20665ea80410955205e369890a8d37189c2ed8628861706f434d430786160c1c1b248158b7e1752409c667053e0c4a407c64b0d05142e29984150a151efe16787be9017003c0058154900f1b4c3678952900709343fecbd7087d0f36084818c805f00bc02741db8742086c13981db0d2e0e1c1e68b930afd0f361c386970742086c69a83cc8ff3194c7b145e389fe361c19b866d0c22185433a8686899f178c32584ce8dc30e841af829f04ed18d61988634819b14fc06642a78abe1b8202bc03500ad09761c98ce284b70ddc15341d784ba096a0d5c1ab03ad0d1e7a38ed8825f1a5c097425f868e097a31ac3a10c690b862a882e086870dec71a42a586860a923fac3971e2d))) (q (q (ReplayFast.packedGroup 6 0xdac377425181aa03d20dac03501dd05460f18b7b036a067472b855d1296248c49f895312aa0e4c3678d95098a1fa405b87d9032a06447078e6f06a20d6c0a681511226179406a824e836b067472b855d03c6252c491893f12aa149c1c984150a9606d46ca84c50fd21fbc05b87611cbe1df40ca857106a20d6c4a585271a5a253424984950f3e10ac045809b0bca244c2d4825102522fcc60941b58c1e1a445bd855d0ada06d469684850a82195c32584ef06a20d5c0c941b58a96252c20a8e57127e15744a681b5011620d44898f13014a027c49881ad19d2064437b80b71bd120d61c9821506ee037449885a90bca312c3b3870f1c8d03761bb829301b906d64a68393106a244c30083871e2616cc12789310c720934109829306e604540da87370e3e0af241ac94b013611e427a8bca9067001c6ca482d88c623b20a9ce3102a5209601b803507a63cca411c1491e75065e073804e82a7054c7a881968af737ac31045758a963762073cc8901cd0b5e2868d98851f0d7c0838574832f054c794819683df0a3c61e8c7703de3292101cc81195607bc62441eb8af607ac0fc8203186507de0fb82d7171207ec64341eb83d631b240fc6270d36186a317c43708210ede31783b6903b24b4367892a90370a4c0868fbc903328443678a12902f278436789de9023155c28880268d1b194434645dd8a9610542318458825f1774097480d890a13bc73147f789de3f5c277866f0fed200e10d881c815702ac4014805835212a22efce77116a043446d45918bbe021c20d42a1854216446d546478662191a400c46311f11ffe47788f51bfa236236dc50f17b90b5e36d81f685a30b7c33e82d6858b1a0c168868a8003000416247fb87220e5c80641c1838209323fbc4850afe15541f1901a8f97122c31b47ad8c0233ca3d4c55d074e06540c9814d06c11bfe0e882ee8a070e5c26242d585aa1b5440b42d591ee1b3c47a41478ac2051c1d38e4f1bc241220a3c1a11f562dec27b8e511c9e0e2c1a881430b06395c2ae81a311c6233447b81d10a9a051c18c833d11b20a4c16a88f50d9e3e744778d8f0cb6377a16ac5b30b4e19f4719414789ee06140a38f630d160b542818d688ab3080474040698dfe09bc2198069033e06644a7410b821615623ccc47d17cd040e08182728be70e1c30085f30b6518ce1098f8a862f181c0fa40199dca033400c8b8f062d09b63838369071e08541368fc2891f18cc082848e8f2b174433c478785263e723b7c1d11e7109be6c0826f0dfd1d7608f81848ea30c942cf46ff8dfe067c219473d8cb60ac237fc433034228722f7c37f067e3562004c0090bdd09be6ea826e8db708345b946359ae210ba137c26f0c6a259a137c433033e0e6a085c26f021506ae13781aa8bdf09bc3cc458584de1eb22acc26f0b090026137800889f308742b9439b8bde11c437f8635129e17bc4ac839b02c224dc2ac84f91f521b6a37fc635129e17bc2388433124e25641ce8fa91d3e245a36dc9170fc6258217ec39b06fe086c17e86fe87330dfc1cc46898a5e18ec7df466d882611021b1c3a70c060e0c10d8e9d0f963b1c1b180ab03623bec38e4409881219ae2e7875c8bc70f6c27d85e28c7f0a4c6ee45ef8bde259431ac199086517be0d084328a7714ec352456b8d9e1b5451042358c7208d229ece3103be018c6db40698a7a01a2219cd810865137e6688c4a8867241421981a311e1131630784630edd10ce482819d1baa22da1e3c3830ca206fc2fe824d1b1a16dc314803b086635821e2c1250c51040e081806302a90f0e0e28ccd10310bde2e782f6878302dc72841c383863bf2137c26f034206740d183c310021fdc7448e9b101a20142a483c11b423a4409885ee87830f141e3826f0a5606841e181a3100206743fb8e89101a1a3c74d88050a921cf43f787950dce0cfc1ce83c1102219ac3fd81411ca602dc3ff856b0f0e3e7c3d443c384de068c1e0852b0786131444384df0c7e214226fc3c7078a09bc72f87830a9a06740d188250de606ec0f2813110e618d443244c5878609bc0ce83c10a56131426f8e891b7220f431f881a89bf375441c44c5878609bc0ce83c10a560f1c1e2868f1baa20f42a68e5f0c7e1cf43c1881b0fc20bb437981bb04d614542868131105a18e4262863509b2137c40f8cc706ad17be32d86da878709bc2a583c10a560f1c1e183c5189e02dc05a8e910c1a19a422f86e70f2a078c17b8b1e8b6b150402286ac878309bc29583c1078e0f142b6856f034615942da85ef0d221b3c39f875f0eee19b4440868906a234b470b886f10d620ec0c5842c8d1309bc0d1866d033a20942da85ef078e0f1472f876b0d2215942b7856d0a56393c43986890d72208a336c26f033a16d42f786cf073a37543b488388b6b3b9c13785650b6917be137819d0346221c6ea883c8b6b09bc29583c3078a078c74880b51d2a0ad4334860d0d9a0bdc2da85ef0ed61d422dac3c107862bfc58985b5159a07bc56142f79a320fcc03082f6874b19b41d28515053e36246c386150c22049c7d08026853f0a7c735468789ee3b5c2d4864d067a049c33786868b1f1a5c6a185a9070a1934287850d0bf217c42c781f506b218dc3628615024d20ae19e87f89013203c39ac5f90be215563378665004d10c6110857284df3604137887b0862) (ReplayFast.packedGroup 6 0x82e74a820a875b0b644b5891906f2256c2f6868f01120e746a98cc3077624e44a28355036e0a4c04d886b125208541c98c2e85b30bec044429f9eea1c6c3fa420b9d3e24a20e4c6170c1a3f644b284ef10d90266767809d0c41023e30c8e810cd23b3a044d04912a20a7c04783b3075e02244a2809912da0a04494821b074e1bcc0dd80c3026225942cd82730cba1fac0e78f34813302644a8408984860a04494821b0de60bb406183390296145c06a8251011203bc30e8be50ae5026631182811251023e14f81c912d625440478945071a221c4b686d101320dbc3f887491e3e0ed204ccd1512ca06ec6ca8928811f07244b5895b053e25441d18e5712ca3b9c4b686d1011e24a410d86f30186082c13989390602327a047c6d10722153c20a836f0a661a3c417860f1b2a1fa43f687f10df21f6439d86e70e923f3478e848309020ed42f585e70c72000449c82b30013063404c808f084e002422b429f92a207244b5895b12320a1c2f6895106de14cc14f892905da188c2a3896d07221b4435387d70fbe1f9438586c10c1a0ccc04d8632853f17b44a8836f0a660b644b686d1053d0b6610a8951071e17b462780b7016a183413287130e0e026c722429f89961a9a0e4c1c92092099e30083ce835b15740d641d7829a09420e4d04912a2075c1d983ad1232256c0e483a71d2a1bcc0dd82ed018625b44b285530a2a14343488d43127203b44b18d2d1e7a0d542fc833304ee187414f8ebf03fd03b667d847f01d9072648c836b1252085429a809b04ce251439e896d0d220b6449c83850cae19342d489630bca17e47228c670e1a0a44374818d02120b7c0e48bd51b7a002c0e881df175612745d842d981360a4c06e82d918cd1cf62c78c4f1b4202d47488939016e04c4306873c84cf246404d83a5078e395c4b6893912ca154c13386f70e0a33ec72282d98eb2258a133c415074a25b434885350e7e11fc16c896283af41244a8895b03ae095474a896d04ce251437981bb05da04c44b2859b0a1a19743f58d430e5a1e7449c4267923225441e3893901360a1c13341d792a224641b5895b12520e3c10a827d111e2514448896d0aa6365430787ed0fe220c438b874904c2075c6a5489192a209f42c7893906360d5c12ec7450e221ca412e488f923209f410a838f06d60e941e3896d12721a446ca87f10e92352c29a809b04b5223630782931ac5222e2fe8628911311fc6bd84c70f121c62443c2b50bfa0f3a36ec1030db90b1e1638f8e910b253408a89308b37221468a859b128922164b28cf1124d166e678892085eb0bd438a43ed9ba221521f5c5870c2a166a004c3eb07da0022441c221004520e62d4864d070a3c4c19d88391c450bd639682f4910315fc43fc4fb0d05156628886190ab217e431048678266197467544f9842a0a4c1b881b709f209ec801872a8d8b342c67545b7836e0c9c5fc43c7870a19342d48331052e3b5216ccf3d09f6219a09ac63b1f8900061c183a306620a5c6fc8f8905b23c0477f8001035e04d218bc56b143d06fe28885a70b66143430383170c821b1430a802680870ad432885fd0b6e010c0df83c70b5a363243ec6191b0e3c0a43dce951ba521e62b887a30dff1c9c757857489f30e4c37f40258706086c0128ce6886310c4145413589f204d21a5c34b056d1bfe19186fe90eb272470989c28cc311e4330487388c620ca438cd1706aa21ae0618f710de50bf676381b085d71bcc176851901860e9c1758d1d05fa018c30b8daa90cf203c42cc5f90be206ba0a8c15110ce06ec42c486790d6219c5bd486b833a219c43581511b723924424486d8c1a184c436486f90de263436a89a090df1b4c367898a90db1b0c2bf8fca90d705444338147033a21342b090491b72211c42548698e4606dc15b48678aba0bb40a84865900e2552431c2131851122e2458e6a90c3230c36988ca90bf238436788de90bb3b6c47a485b88f2215e30b862683ff03d407b8033016505460a887c703fd137e2f684de90ab0e4c42a41ff83fe216c42b819d1249216e0ff819d12bd21660ce81a11165215e0a882fb02a207fc0ce895d0d9e36543f48e571282354c7d58933107e245242ac1d12001214e6a38c4a903b02dc28141ff82a20bec0ff8151033a24ac40e8fab108e2432428c1a1115907fe0a882fb03fd212642586cf109d07fe0a883bd1aa60cd41ce8fab06060eec05b8367033a21240ff891d12de252449e821504f61a3c2f6809b07263eea0ffc6910d9e183c48d894703fe24ea427c1a1117921360d088a89097068445d48498a0624744b788479c1e17b404d84de908b0744605483b907618a2421c2151a0907fe10a81fe85eb0c8c17a483f872e1a447fb448d891a116a41ec1b7047106ae0d582609077027440f483986b23b52416c4671059206e29f88428a171a3c285457588c615d2169c3731035000616980008f2f0e543cb47ad870e1eb22f9cf130be50a7e333829e899f0154267431187420c4212ec3ab04b912962a984a483af1a440eb405b89b6016a3cbc1330f2d1c761d3871c906f02dc41846b5870e1ad20a8c1a302a120d61c7839113812026707891282a305440ce894a82a3118c0a846ef88c6252a292ca1b0d9e2862262c9fb0d9e27e224ac5270a4a255a215c4ef10123cf20d6c1ad032505460d1815086af)) (q (ReplayFast.packedGroup 6 0xdc404485430bfe181480984430d5a0ad44b189290c7225b408a821505761a4415543eb83362512093c5f10bf2049c2aa848a87433f4c1f58559074226244ee8a250d22030c72b82ed069228742a38a0f01da09dc50b44438a8617fc23a86050c4a1ab21d0c3eb01860d240cd8088869311d4221427787423cf469685f10bf21b841aa81af069209da371c5430bfe3f721f5c6e3131227744a889b506e2085413d81b7021a395c1d28a250d220fac79e90130bca283c11d8ef50dad0fae50e854f12a227740868989036e0c9c0948a17079603b450785430bfe181435681c70e0d011628883eb00891b8e371870983362462371ce57074a066c371470797f21a045fe46e3850e0db40448939125225b44b285430c0a17fc23a9013072e1a4419281b70c1e1ab40e3804f12c618e429881150db70afc38f87110132112c6bd42db81420b6a221c3a30486063c22180f48daf0eb429a818c8d7336143e780ee8beb17d40c646b1907e1fa2357c9cf03a2281a2dac4fb1035110e0a580a0883336fc3f6436b852232fa1a6c7b71c42110a16dc43f08820f9420c80228537099c0e4423f8e3e1c9439b86e90426333c674420f802e077a0e4c0890392083c11f82db01360d3429a836b067a19342d488270bf20d641af829b024e06c47a9827486d71a441d380c3058221ac176855313d20d54110850d082a34b468881ff13ce17942308be8869b0d34157cd430a1a0bb211fc20f03923a547d1808906d20abc4bf899f05261a4437982c10262265c32e879d0e561cb436f87eb042608fc7ec42af8392083c74a8fa3055e0a4c04d836b0d220da414381b7074e218c43543cd99f604547cb42af9d2a026c1b5869106d23e8c1d3886b050e084c157436b86d20a8c7d1836b05260e9c4358287036e084c1aa82391faa1c1455f87368783311c6d48de686d73a54503434d9d2a27ba11fc60d0665083e0e481e50111072604481c9041e273c11f823d06ae269211ec9a912ea0dac149831b047a10ac4e28cfb022a21a437d423d92ea273c34889c70aa203b44e28f3d0c96179420a828709fe25d404d8535135206dc706823d02121c3425587431ef908fe044823f078e269211fc69112ea09944e28cdd1cae151c07689c6841f0224107823f05b70d5c4bd423f81120d34107836d0a6a07241e08691071e09f410a809b0b6a0cf42d485e5047e319c38682910dd20f3416d45b583920f042da827d0a6a0e3c35886af13d11ac610a86911ca202dc20a85530c1e1f546bd865b0e351abe307863d90aa334c7ec45b586ae27521e0c9ef06af0cf4131c64d1ec5083e1a680890392083c140825b933e25fc18d829304b6098c4ca842b04da265a131c97f06360a4c08a82630e3e0aec31c826d132e13dc727814306a21ac435787350db509b63078d6284c7074438887291bba1ae432e82630782265a130c2930d221b8c39c86b90e5a377212dc31b06d201e2107c369069a0e3c04481c904fa085429a809b041e1a44136825b0e8e0d5c157829303a20982157c09b0a6a0a8c0db82390e0a1c3439b86e919f6063450082af1e7a192c7108c448573183c170420f8136085413e8369071e1a7c5038293063616d436b87f30f82083c06e8c670eb22902107c09b042a1a4c0e881b704721c2438687030e461ba410782b919f6168431e45b5842a09f41b483570e8e1c1c41e445f8352060a130c21504fa0e3c389872b04c21ae4805434d811207241a6845f078e25ea22fc38f04fa085422f8691078e09944f38cdd1cae394c2a389e9016e11fc30787ab1d1d117e4f783b3852e0cbc1d9434d871e0d344cf8cdd1cae394c2a38997016e183c1d7826513290ebe20a86910a6a045423f80990e761bdc3bb87e90ed633a4361845b08be109425b849e869b14d41c7827d042a026c1a6869104da1c4c1d743b3874636ca1d7ce53016e38ea136c27d06da1be4136818c869b09f410a809b06da09945208cfb0dfa1c2c41e4265866e3cf442c8f9883930e943e981c9074a3b241d7897f0b06313c6d08e91016a265c05b81310cb6183420a854f0022265423f85b50a6a1e74395872f0e761c5c1a683b304c916d62c7897a875f0e94764827d042a0ebc2c7855f0b06313c6d083ab1d2202d47a3841513d202dc05d813b07e61834011854f00ea38b42308f76875f09f404d8011075e280462780b519f602dc3068e18875f157c6278da107563a4405b81310cb60eba100c79d1ba235ea022c5110b6a01142fc8201024d07261d281c90fa726a44ba8da11d2204c432d8011138a1f4c2c789a48fa71e741748cfa8393163c1d2836d0fa625ec4ea827d1f2a07223e9c3a506da3b243e9897f06360a040e447d384fa085429a809b0fa61d1c1ab8aef04b51f4e13e86f9031a2bbc136473d99ba394c2a388368ae7086c2b9471b8e2634f40f346cb8d2211fc69c8fd88cd30e4466d46338e0233a22cdcd0905e515ce0f2849d874e21aa213c3211fe10ebe13e82b10c1a1b2a08bc117023a008a1d6c09b1311080610087d2868b04246bc42d9842a09f41a240899b020222105c5ed0416383a12ecf451c1d082e75587de839309746a540998a9e3902044c0891f560b644b58089073a256c48c83ad1172082c4b68d5312723a7c4948d17077a0d5419a8eb10aa61f8c04c89450ebe258c1ca87e50391) (ReplayFast.packedGroup 6 0x694498408d85ee314c7594043811a010c19e8e97056a1b343468da102ea2dd2021c08d034608d4021815b1b4204c462780b70756157c7a3819d1226078c15a8ee7016a253c328893f101605543068e910b5a041432d88550e2a1c6437287651cb615d44a6894b0a7e0f8c256423590f602360468235067a11e403d85051eee061c1f9868a85ab14ac23f84db00b6129426142359aa6068c827808d034608d419e81a104c60b5214ac1a105a908d62a6833d052a01a411a83830b7a3c4c0d088e311ea183c6ca865d0fd21fac3f787d90dca1df41358639088e23bc0e88df10fa20a441ac8f2b05f108d60d088c31b2a1fa43f787d90efa08d2223c54d0a56136c23f85711cbe111c7bf9008846b0cf411a87f911dd08d62a6833d0a56136c2b8882d1e3223d411a8f62852b051c32381a11186238c307829b1b2902360d1852b011a0a5432b8d531a8616a42a185e502a206744a58e55129e25544a68f1308fe1a44489844b8136118c3c842959aa60674432408d8a56068c2b0854b011a06746a989551b2a1fbc3be8f1902a2252c32b8463079615c20d5c415035502362a5852b034606746a989550c1e36543f487ed0fde1b9c3be808d02a2252c4a78463082a15c40d5ce5f012f12cc22b408d83461c240ce8d5312a6255404686c51225023623a837b0a5636543f487d90d4a1a9c3f7877d0fda1c5c37c87f10c1e0e5c347854b042a1d04046853b129a183c1cb827b10aa35ec49f844b0c8e397c23f894e811b18b42f482150b4a17941bd852b0ac215c438d894d0796126c323818d127e025c0468237052a06aa38dc4750e350d1629f80cd07b63b9428d834509591c6e29f8855127e0a6412182da8e1b345449f4709834606840ce8d5311611c1e32980008dc706d42aa86e18712089236dcda1189e02ec2b1807502760eac2af8f470daf028405646c7833a24ea0e1c3ab0abe313c6d08f470176045c2b182b5067a070a14cc14b053117ee23a82b50bf618a2362c60308ea18a20dec0a90706180c0de46a3843a348229dc4fb0a7504f627b813d023a04f40a18075030512d625a873e8ccf00cc6bb463d8cba345466f8e5a8c4b0a0419086688b7b0e0c19e83a3052e16f477f8f01035d121e3338486836b11d405486030ffa1eea01dcd83007606d2112c699075602d47488c4f044a36822ebc0f701de11d405945998a6e1a3c1b8809b0482383c3eb87e10e6e1ba470d444585260e4c7e184448b1311e47c0449d88f23dda0e6c29307260732224c53f0d8d0fae1ce8cc310e109062f6809b0482383a1d6c4751ffd0e860e385891c4218821b5c7cf197632ac7ed8f4a861336141a642b99bfa18ec08a8cfe855b0dd434787d905590ade2f28d3284bf02dc12f42a98746175a11dc68f1c4a0aa4351823a85571c2c782428f9ef62672112c225061101c603b80710045099e09185ac847b202c6c141bd849a093c0de835b043a158c0c9818f0a2a02fc08b828e8393099c0e4413d9ca204f43df41c983923c640e48d53047a0aac0cd89888557072441c823d0556066c50742ab847a07241c28d2d0556066c50b42ab81360ddc0e48d430a4614342d485e5021e063437e870b03360bb472389b484b71544433423d839219340448201867a3d8a0e4c2ab1baa08044bd89890392110c70b855512ea0d4c1a882810562096a0e4c2ab1baa08044c481570392263a100c2ab040208f42218e170aaa26941a9835113de183c72782b113d218f44ea429b99a6215211ec2ab1baa27740ab81c913c508061558dd502ae0dc41008d2d08560044809826506a20d541f5886b047a085415b829b143a0ae44fb42b794620ae44fe420f86e2085415c42018556375410085430bfe11d42218e170aaa1ab41a983510c720e8472782b11f2a083c4fb89b5144a223450e420f86e20a1c764820f0d220dac4d489c5138e0a4c2988115036e0adc027871f0fca02642248fd886d71a441b8821506d60a4c0db8e2e86d71a441b88a01140614c408a81b70c1e1b6c027420f86e2281c4e78a410d5e0a4c10a8115036e38bc548820f15790ac619b8db284030aac6ea8201142e283c1b589f705622894348839501ba084c10a849d13690ac61558dd513ee3a5405a8e91189e36844da83ad0c1a196c05b813104f60ac21b5cdd503ca394c66e8e571dd626d405b8547143a28941cb860f075d080615583711baa055c0e48a2b06d627f418d8293071a045410083eb0d22166411e82c10de628c4098865d0f3a1cac37c87210dbe3f446744599871a0c6c1b8821504fa20fc3a382611a9508061c68e95016a3a446278da1137e183432d80b7026209f4100436b8556055c6ea81c9066e0794729814107463bac4df8835016e0fac10a827d0c1e1f54348836b18d5156619285988aab150c2ff86ad0c82385c1a886050a2207d47ad802687d70aac6ea8157144a072451b43a18f6e3ff2174cf8d016606a4783423d936a08f44df42ab85f60aac384898885570aac4ee819b12710aae1d08371055625444fb810d07d6285c2158011202628745128a0f0f2e0ba436b43eb85260c7c1b883eb144a1a441ca8555143a06ec4da82150e6e037438f8a0f0dc60b4a1f5ce9503c63a446d089b5143a196c09883930a9e37cc67542ab87420fac0cd82aa8aab15443cb865d02661b12155c293071a))))) (q (q (q (ReplayFast.packedGroup 6 0x2aa426380c111d223543c182d785260e4c7e1405b83460684079800700b6136414e88ef073a3a6c19f8de508da405c34583b70b62102214ec1a30342001c26d84331cae3a6c16088e30cae230c46c88cd046b20fc071405b83460684079805b020f3754477405b81e6016c6ea81a30342001c32b87ff118623645c388f50d221f5c08a84e508fe01a472b82c111c61fec42188cc80b7068c0d080070a8640442ff86571186236402d88cd1b2a15343f48107107e11fc63c8e5700d1016e2a68543074e0b04219815b18f2394c0a0805a84470eac6d0855f0d32150c74a84551dc218c20eece8904dd016e16b846100b6196c19b8813062a0c4c0ac81dd06a6088c01386491e1d072e0a081871b6601d414e87c2820f04543f487ef0df21de472f877d19d2127c209857101160f44230843c81e7375436d80f3078e00541b981a3046a072c083898509aa286a083ce57034604542338d9509aa1fa4228810689ab0854307827b0e79119e5138a210573136c28e41cb834600540e58a1b08ce038a0e5c01506e6068c0e584d5002a36543f487d9107e37f44fc41cb944e27ec4c6868f1bfa0e4c14981ca846b00544db89b11bfa1f7439181150c7625c40db82b9057a0c741488235134d135635d8106878f03cc0d1855508ea17fc26a8cdd04860f1a2cbca1b1e9a288226ac5ff08ea152c00a85430b2e1b1c26a866d12fa261c0ad89848cdb36543f486f9107e27d42338ce908fe022c3368e5e8d8f286c4fd8007131a085408a8373075a0c740db8ac50399165e2a589b9134e26c40ad89b309ab393c1a88e1688cf261441f89f2878f37dc0508145853a08d2003c52b000d03ce13886f3018604fc09d80f2800f0cec0038b7b0546001c00a814502a2067419d8467078e068c4a5891312a6026c26f84d488cf030c379843b9d7e0b7e23c81fe828b0a8c003801503760bb428b86f308ea030c1a480f71cfa03d41d381030a1a21ac1aa859705be36f421d40f3814203ca003c007054600541d386f3018604ec09f81e5023a0e9c379827101860cf40f28144820f068c4c54007854600542dc8e9506760a8c00a83a71c9e01a400384db03421b1a003c33b054600541d38e4f020e195c034833d000e19ec2308d150cba1fac37286c508ce396c098818f0326031428a850d0a2e401c06381170f7a06140c08405006610f2233c4670d8f068c47746c5834620b2003c549000e19ea360ce290b03106c77442d783260b5c2c0467b834631e232bc1a1034623da32ac19d109d0df60d088c481830684464406f89be05f2011c0bd00de03040508e0300450cee1be82a30676356400a42039b6a080c6d5411d823a12920a2cf7106aa0512138c6f3027e04ec0f280c3074e01d425241459ee209c40774121818a031c0904107852e050400d832f028a33747298515018a045c0c28181020e1ef401b867a8ca3259c36a894e8a4b25a4369894e89ab20244a542538a4a1b5432842038ba213520f4c20303d2094a328c6d31485191e40389550daa25ba0f4c1e9040510ee5ea843a8c5b118c4af45e99a4e370a2cbc6510c8a06c4313458b881e10446da8bd518d116060c781931aee37da16bcdf7007e0b5a2bcc4cf1f0514ee1d38f71031d149e386895485fb0e9c10d8e9d07060bf419c44c388da215c0928d3e894b220c7b6427186be319202cc05900f9040e1af8102811b09c47868eca80cb0194046449b84423482225c3e51a35111e4a386cf12910fce2c585870cf10f8e4b386cf12d101be07b80f500de02821e2c19d12b10dae10a827b1c3902b605480ac85ab06744a740ad80f602b214dc9771c2625ca0d2c8cd0da6235a090c1170311041678983c6802b068c00a8105034a0a6c6ea813d136614ac2a481c313721a4409086cf105626dc4d88f191e2616a423f89af12e2179422541218766269c09e89b3038626e432e8549067a34543f586e505aa26c409084ff0af1001e0038d14834b068c00a8105034a0a6e6ea89a2834b354c0d088cc82b7345432e87eb0dca0b52082c015020a354c0ce891e820b00540d1807f833a248a021cda10276157c1d58f47189e1a6432a833f1d1234ac2c085910a8a1f2200ac04300fe00546d08c4f0176158c03a855f07563d1c2c1808d0939010e00a807f020a313c05b855f00860bec6958feb0c1a025c0ce86c7121e24cc2f6809b0aea35c462540978abe11d469586150caa0f1200ac15b1baa010c0d1815b002a01fc40b807b08f200841e78f771b2e17e42cb401580fe056c02181a3002a06d46ea89e113ae152c2938096802b056c6ea81a480170054005806f017e175a0d2c15b0086068c4f081a512f1025e14189db1b2a183c20a84630fd21fb472f88330dce025a141c81d1ca1069602181a306ee08541cb854d0d22183c36087e90dbe0a440d289d3046b0e8c15841a5872e1534307829b0d81056e021810505f6056c0ce815482b704147d581050086330c0ad8d950c1e1fb438b819d121e2154497415b833a24f2082c04303460674498407f834201fc02181a31baa236203fc87b0346010c0828fab0346010c08282fb00fd03ae0ce885080ff068c021810502b60cd429e807f01d6217c0bac1a502ab24f4367893a81d705541b580ea80ff373c7c98db7060601fa0adc04303460ef4082415584f60a0c460410591b2) (q (ReplayFast.packedGroup 6 0x62111c193031e145406380c503523de2050c7bd02320612023caa9031629e2021cda1189e02ec2b180750756157c7a381a9027605c427f8043089214fc05083e50a36011a097c12f1b42313c05d856300ea016c0b880070ac2107c021c04300221b82097c12f0446107c02d84ff0182068c11288471baa25f2112cdd513e1088e02d8171083e04bc1128451002a09641118dd50845088e1ca80150346097c2cc82150445097e6ea8a0c84b3266c5198315139508966ea8451002a04bc1128d150fd21f640d18293072a097c707841f0fda1b9c29489710a92096212fc12f0d1e005420f8dd513063f0c4d7422588a200540d1812f083e37544c68a13062a26e20b8ce51017e02ec0d4814309e218aa097c05b09fe04bc0608171034637544fc842b13e905c602d84ff018204bc0b889811c26068c4be4171883e04bc0b8854900b613fc06081a3087a089404d825f072e37544fc880f1e7a196c2f288530d7d097e4d58e13134d08964f88e8913fd03060f280c082e304bc02d84ff02e209540608a091c26097a097c05b09fe0a6c11281a3076e384c0978986844b0a6c16b854d08ce0e5402d84ff03461144249883f0fd21afc32d8f9b09fe203c11244938922127c74d8e4f092626da24fc8751365124e1a88d2c88cf016c0038015037627ac70981a313b50b5e02d829b03463754510842b144d04be2ae8e4f028612142688d8b0d2e15041a8812f0a410a6e20f85490536119c68a87e90fda1b9c16b852b0346127c4c1825984b2183c249449f8a5615241ce8de51322183c439849388c606ae2a481aa85af119c68a87e90d220a6c12a82d70029119e02d84671342384c0d1898c88cf016c14d8255002a0a4c1c9841f06e208542958dd50346284c513809b0c963cf42f28c4b0ebe1d9c39b87010e1e344c5a3429b88a2016c24884670536068c4b8446782e2114420f8d150fd21d8402d81a31baa26bc4db809b03e307c479e417180b613fc0b88467135a030619b80c088cf016c20f843d874e0bb437980c303ca10f20b8c05b08a22744709817088a30b8c20f805b074e0bb437980c3087b09c4006c5150a1a04fc09d84ff01de0ba400684a48847068c4c3441f80b60f1e27f807b09c10d3618e8d6284bf068c4fd4171834626e2097c5cf025d02f629f82ed0de609c405e825f0a2e04fc09d856302e202841f28047869a011a1bec37d13f10ede4cc8e9b13150df6107898a853b404c02d425f85da1bcc05e8515027e04ec2244259931a21cc4c142259baa287a111cdd51365072e388825e81e7077403440c18746072a02dc05b0182088c77580f306fa089400a81a1034623e447288d111de08541c98e890b322402079c2231b4204c462780b70b06030402d852b044a00540d081a3022a10cc2a484db08fe139412c8e8901e623f212cc54901e623b2112ce9504470304111837d00b6068447c809b120614ac4008415044a24040be85ed1991089611180c10342068c74488ee8447030402d852b1baa0a740d181a1000e195c46188d911da153467d86f90f4a20b42b840c180b614ac0608623189e36842c180bb0ac601d411181a304b2368409d8eeb0ac2010c1124315842a0e4c2cc4225802a0dcc6d08131189e02dc2af8699000e26144d889f30136085414983930b3228642888225016a3a4420d860d0cb638a42ba85210ed61db435586f91f861cb40c68b4705660bca12cc5610086282a111c0c11b42313c05d856300ea02dc311858300b614ac2b081a3044609640218283802a261c67d86ff0ded09660218a0c8447188c6d08c4f0176158c03a8131016e160c2a480f31dd636842b08043002a045426d813113e2260c4d7829307263a4432d8e5b0f063f0c5548171166903ce26d8463082a15c43d187270f02116c7848e5a8183016c00380c10346088c12c82831d3628a44f28993076e136407989c3072e08542cc8314876f3a6c289831585f628ea141ca0b142a394416080b70a0626c212cca1b1d3628f2111c1a30182016c295822304b2375400389d9130a026c14184d900f60c544d88503041e02dc72989f2862b0dcc37981e5026227cc1498d1502261fa418c86f90be90a0e2a48463106615c44d887a303ca1f945a742599baa282a111cdd51435030602d852b0346375406040f384e21bcc061813b01de308412c40c1818203cc348854d04460a0c7298e57016e283428189b28507001c0838315076e261c1418970876f1fec2a68cfb0dee1c043f286bf0846196c2a6869120723a3c23e81e6862b27c44c18235135d088e0038107058228344c3809b19f6118c20a86f70dfa1be439f87630f4a1e7c2498570820f005416089da81e703040038a13144226344f08e571ca2393c1608cfb13f602dc1c589b90dee1c441b540c18182041c00380f30d22136c2a48223062a20cc1d18397020e001c07986911b2a118c3f489831f860a44158431589b61524419854908c6056c4f84223935e03b44b84107800e03cc34885490de60794098863d13e203b44be40f38a9200540f2815b13a5030623f84db0a9212c40038a13131a278467d81150dee1bec37c877b0f4a165c2b8841f0e7e141459a405b8a5603cc0d081a3020e03cc0d0805b0b0610cc2a48da1027604c47758c4f0abe001c26d847f044638fc00a8f691d220454096865b09ca) (ReplayFast.packedGroup 6 0x94c23f82f7054e21ba17bc4b106710a9e3f18cfb144e1c043488e8e83eb068c18381f50d3e1adc2a484b10b1e3a540df855500221b640ce894b02521fcc410894d002a244c17b82b5022a03b42ce86930d2a2a8c54c85bf0b0907d674a8315054e07d437042a789620c5434c85610dc2313c2af8e91016a06d405d85910c22151415386c0868f1cbc39886e70f12142217bc2f71d210c1e18383a50022155474a856d08f201ec282849d1f0204e45f98c68867311e403d8505093a0084208888b113e314a183ce95060d07d623c8021111607d212fc47900f6141412f83ce860f005406a82a30dc10bae40b81b510de11d41d681b70ade013a170c56d01e5095e49189311fee244a11ec07b08f23ddc42d8dc30b91011e0ce8046846f17fc69f404787ce01140238237202214ac2a480150c460bac0618007121e0d2449e893b06f224bc68a815b0fd224d437c87d904d61a9c31c85e5068908de022847507ce005406180f5047a02a40034047808e0a8c02283ad077a0cd41f581e98a7a07a20f6c88d1221011e15180450dc60a8c022847509620f9c0f68373008e1a3c11b83a701860bb437980f50692146408180a907120d9410981a312aa24fc2938293072a359a11bc3e703da011c1b9852b054615241a3825705c208dc0d18955127e1ac42934237842a1a3c1f38045069202dc0d18955072e3654307823684af06d402241ed854601141f38e8308860b841a383ad03d908de41887e90dbe1be43ec86a70d4a08dc686410b8bd6042a128c92d03da2472120c743069d02ce44582b4808f068c4a94045808a095c00a804704823eac022c04506720bb42a3862307ce06741db815101660c1c25285710f4a1be41288007047a068c4a68cfb12250ce6022849507ce313c05b819d0166054413b8549076e0c1c2528878860f15840d183ca85f312d43eb406f924a24b4495806f12190b860d1891284ef068c4a740b38346252a022c0450166095e1f382eb02a21bcc0618cc3087502ce0228623008a0bb428c86f301860e9c1f3815101660944003838908f203d40ff80831d7e0c1c13942518de604c4176854701860e9c0ce83e704360bf419c82730c1a073c03181db029608f40ce81a312aa107c49f865d05260be20edc47904a102ce37980c3074e0f9c0a8819d0166076c003823d834624c20edc3e702a20e9c06186f301660bb42868515054600ec0ed880b1d7e07fc2eb864b080612b20edc0c304ed02ce10d81db0db9011600a82e1008a011e1de83191fd638541f3831502a206747738c4f1b4202d474886cd047a202c05b80bb0262183432d80b307ca011c3478257122a11144a042578836085404d85991766095c5e2441b922215d414983930b35011e48d8947008e11121f2c19d124a24ac48685751a4a383a022c2e107ce0c540a88c4f0176011444386e0868f068c49140458756157c34c8541008a144420d834685c3127c24a8241848200540ce83e709a218b41f384d5033a118c1704241892a127c1f3819d002a0bec1f2895f123a24b44b78215036e09021f2c2fb07ce05440ce84df122e259c26383e489bf0f9c0ce801509be2494170c91506e208543078cc305c2250226fc3e7033a0bec26f854b0a5606aa26fc92b121a131e04d806e892b0f9c0ce84a50929127e24f8fab098d135623183e489a3118c49244c787ce0674252c1a30ddd127e7d5849587ce14ac0a8819d0346252c4aa841f1caa248c0d5c60f106606ac6ca44939b2a1fc43a481c083eb1a6c30a81f51101122e3008628869b183c1a643e7803215cc1f341ab8fd21fb437381aa88cf13fc22e43e78032035418a8019036a006403d85890a0a11e407c845d014a0f9a22fc7fb13720e4c4fd445d81ee03e405d80bf014a158c22f44518a0a030221ec51f0b4d07061b482811bfd035615a8c4f1b4202fc05d85fd0276158c06a81c087cf0f9c21b8d6c8847378c3f4434d85260d3220fc15105a90b6e29f82da84830de412042c786be0b1a20bc52f0b8504be1b4812e811b023471843e582a20f121b5c39306d50eb60da83ac826b14bc09a43b7892a02221c5c1e507650d2e332848a863700544d2431585460052051c0a30d450b5e1c38e2685731edc6628ccd1d690a7608a82b885370744619425f8c5e03e2079c07b08f203ca11cc34b047104be1c6900e8203150427f864b1e7a12a42f2879881e714145bc83370b15016e080812c8033006402d80f309fe0cfc0ee40f3825e006414e8007071203cc02d829b1f72097c748429d8032004402d429b989e006212fc3ab0d3216bc6b580b483bb193c15a40f39d2a0066097801901e63a6c0ee40f3834203cc09786c501e6016c00c812f00d215740a18d910cb613c424284d107d2097c2a68e51016e393c160838b0d7e1fb4373845d0c1e1774467425f83420a6a079c05b003204bc12f80f28537006409784331d36195a12fc1430a7e12142ae87f7082e1e9a089c2930636044a112c29306361e6a00ccdd5003204bc0d08224803337540d0812f0032016c32b81a311da026c12f88f509be217212fcf3d0bca099433d88531a2909660d081a311b100660d08018844b068c46140199baa0a740978657025e016c0d188f5044a39bc2f28018844b04bc02d87d70fca345433d8cdd1ca60cdc28b858d08da35dc6a0401989fa))) (q (ReplayFast.packedGroup 6 0x6ec13b876912cd0406037800d02a20114023819d00ca0c5400a8155036a40444b7892b12ce040448d415580de067400a8373062a00340a88045008e01944a9892312aa09dc1cb86911cae365449f87e905261b7c12b82130c1105460ce884b16f60e0468b819d034222ac18a8b7b001a3f4c70988af0252177c29e875280df003400c806f002a17bc006801903420f9c2f988f480df37540d0800d07ce00640a384330a56019447a865700de23bc2d385b3022a11fc26d850d0c72128466e87771e8619ea08fc3a7031e064c06280c70a2a1434402411989fe0462012c21b07060094185824882330cdc0a080a18eba0282080cd951cae1fa441f894681e705043ed406f879223d2032ce95002a0674037800d00ca2dec02381e304ed01960d1800d00de0f9c00c81bf0202160c6d0806500d2068414e80f311dd04060d181a111e903ce27f80f281cf00340a88147003101be006806f012e0112037c87b001a3fac00c400d83420034073810100de19340ce820103e9003608080e7001a0a52037c10100de003446c86d311c1040608c883903420464744810082330cec073811900de37540ba411980de003442f410180de00340ce88ac81cf01bc74a801480df0684080806f001a039c32b869116f6097c2b3856d10c20dcc0a385f3070e16cc30085a7079201a40d286390a1a069c66e811508fe055425087770efe3ed43808213199e0632080c1a1001a099411380b100de039c32b86d30d222dec12f856f0aca159c2b688ed01360a0c1608069082a03b44778f3d1a5a13fc08083551796047c08c861d0e390a0e037800d01ce195c369826511da026c0068265044e02c4073806f054622fc0db83a11745039e0ce80e7050600347d5884c81cf068407342839d12097a073c37104ca067412f800d1baa22cc7e98e13115e039c45a42658342097c0379011202600342ff85ab06a22dec72780690cae1a4422a863906ce150c2b285670ada069c08a847f09421ddc3bf873f0e02104c0c6808b08da110212fc06f001a0a540378dd5033a0034424425385420d92120c4c30c8613b211ec337035e1a2a0fac00d11621b4c45e41a5801a06920d3c00d11de1b4c4814155801a23ac36988e280df01bc00681539baa21ea093c3ed011d01be00681a31d2a3a4405a83ab0cb618342b6856f16f636846278eeb1c9e04c405b806f00d1041e2c3846d0a0a0f72037cc790a92068403788cc81e70ad41d5855f11de07741ef8fed0819023e18e863e80ff0e7463740438b221482006c043001a37540a8901108ea01fc2b78d53036a0eb40ce804f02aa06dc04740dd86e206dc19382be801b010c17d80431baa01fc006819d07c501fe021809700fe010c1cf87c7001a04ac0ce83c5126e330c4a1837301ba384c0df896101ce245a06ec0430f8e00344b380430f8e00341cf812b126e0dcc66189431fd63a5448b81ed124d01fe6ea8043834601fc00680dd0086110c20f80f30d0e041a079c2a713b5010e03f8043001a06ec18b40dd80fe003406e8443083e01fc0dd807f03ca003403f80dd088628342f9898706e20a8c4fa80e7142a13fc1e18479024d0376021824101ba010c15181b510de03cc11e40dd8086206403f800d062e19cc262837301ba15cc43740dd81ce05c4129407f8346037472b81a700fe010c18a80dd034e05440da8015048210ac70b845502520d446668153068207d449f897d021a16da0fac12908ea15bc17581d1181107c61b880e7836e039a0d3c0dd02e2097a06ec00d008603740ce852481bb0c5406e8475075a06d40d18127801a276c170898681e715a407940dd834600340218a0d033a1494093856f01ba0f2419c40dd930e26cc51083970d220c544ed8e552072105406e82651ca6285405b848d19f5037618a89db130e0dc44d9821513ea0a4c04d80dd0e6e28543af81f0824f15ac18b86d31491010e74a800d008607d409382d5034e09da0fac1e3008600340ce8650824f155c6e5835906a20d2c0938fe51021010e00683150ac2078c06a86db189e010c05b81a3141a0a0c50a41ed84f606dc10a868f07260a4c18e8e250d4238ba037c293063a0d1c6ee400d801a0cec00682fb00dd039e149831d0799023e48e86cf123501be0068dd50ade0ef418c8335033a023c2238fab07d6005429e80e708ea07b40fa83a100dd07d64af86cf12b907b648681ed123901be04d81b700de065e13d81d11845039e41d83ad032d023e1de8dbb1fd60cd41cf8355011e38dc23c80e7009e2d143e780f8801b00340fa82a785460abc00a41f583460a9c00682f7202606741e481f512aa1a4479e85e5033a252c489809b1a5a0d9c295864b0a8215242b7841518962f9c3b3847d0e02063408484fb09510bde006847909160a9c094856f05d62a7417b84430c0a00540e3819d009e06dc48942f78a9206744a58931129a03b448942eb833a2212170c1b7203a03ca153c479001a122c170400d83ea0034120c19d0c8d00360d181f5001a11d417582a3002a030c13880f6847b11d41d68e08801b12c400682a3047a0052006c1f51032205c15384ff018209041d380c30ae609c4176800d0de50906120847900f6119a120c1f509fe030440b886f01360dcc1208a2706fa26da120c45f0d1e1b3c2f689fb1372312c149821504810a9e0fa88190a92) (q (ReplayFast.packedGroup 6 0xdf600389cc86cf001c51a4365800e23ca1acc00711f50d3e00384e68697001c2344347800e138a1a2c00709d10cee00389a88673001c4ea4317800e27f218ac00713ed0c2e0038a04860f001c50342f7800e23fa176c00712c50bae0038a1685d3001c4e242e1800e28fa16cc00714810b560038996857f001c50e42af800e2912153c00712a10a860038876853b001c511429b800e283a14ac00712f50a3e00389e28507001c46e4277800e24e2136c00713cd099600389e884bf001c4ee425d800e27b212cc00713dd095e003896484a3001c4a24249800e25b2120c00712d508ee00388c6846b001c4bf422b800e2672105c007131d07d6003898883d3001c4ca41e5800e22e20ecc007120d070600389be835b001c4e341ab800e26d20d3c007144906960038a4a8347001c48441a1800e273a0cec007133d05d604080e91f59056e279846a82ab18d47ba4151800e067c4da4145800e067c4fb40e3800e3f8a05ec0071f8102b6003819f1449005e27f8016808f001c0118a1d008e030c2e44047800e26d400380ad13ee07244ee8047069a2892056c00713ba394c7758cdd03ca02dc5128547136a183c1cb80c109fe285c1d78a0f000e27741b980ad000e07944da8989042a3bac51283970c1e394c05b83a30392288c34782b104f63f1a04cc27d1c55008e00380231bb60724023c0d50dc1008e0038ddb039202f4023802313da29145258a35147e045400381c913da06d44ce800b02aa0eb414381b7066e2fdc50281790cba0f02011c047017a001c6ed80990046291c51b8a41036a045431d899f075a156414381b7188a2fdc33e868102de3ec2011c0071bb61b4401181150c7637f43ee87e10e461ba415d8ce90116038c23a80f901ea01d413887bf028a124c4d440e3800e376c22889fc8047001c515849308ea008c4e24099800e0dbc6ed89ef13d2278c3688553036a25ec143809913aa3e5433440999ca6079405b82d90635011e00380bd1bb6072402389ed1496001c0e48a45147e1a442a8841d01da0ce44ce4047800e14cc1b7868f1bb602f42288f95008e05445038a4714820a4c04c4047800e1b44071804714721e1c5014047800e1b441c8815b022a1f8c2cf8417008e0a042b989a882b7001c3688a01092609744e285731329038e00385530da20dbc4f4815113ce10540f2847f06361bd40714155800e07244f681b5075a15644ce40bd800e056c6ed81c9017a0f1c51a40bd800e056c27f8ddb01823e54003815513de28dc50380ad075a02f44cf800b139e06dc0ef819682ab001c1b786d102ea05545188493015a02f44e34155800e124c0aa80ad017a25d44d4817d850e19a20aac00702aa26fa0bac00713d2278c4ea80ad017a189418d415b800e107427f8ddb039203040ad89ed149601945028293000e072427f80c1140a29140aa826d1399056e003868f1bb613fc0608fa30a6a0db420e81c91f2a05440aa8175139e1abc5238a070a9e10540be8745038207b40a3807b02b505f614987290e7e023c25f82ee82eb001c36881750926271a0bac0070da213fc060807b02ea26a423c825d08ce25d20bac6d10925056e23c845c82ab0e9c06182ed04e215cc43580ef0a2a143411082e882a3001c4f789e913aa1b4412e862512f615cc18d40238de604ec011406180c2314a04cc41501321c7c1a14147800e0a3a080c0071312288c5078e9f136903ae0038989036e2772054c0a9000e0762073c0071f9d02ae0038989051223ca054c00711e6231c13e88d280df001c7ab89b513ee1dbc5124065800e2dda00ac00711ba00544834047800e0dd44bf8995133e18ec29780459e8a1a9200cc00711e6242447d88c70da2082a00acdfd11fd003600381b712fd001e0d18007002a0fac00a8007003206740068047037609da00ac00d000e011418a801508ea06d46618fff03d1005600a8019033a0c540068007008a01bc3478923008e0e5c13b8e57127e019412b80e280cb11d405486031d0a03d405580bb0359005600c819d002a0c540068007008a019423a81b51ffe0942003c01900de06740d0800d16f604040a888af02aa0e6c0738147000e03ac14983bd06323e7412088b482ab00640328655033a06840a888af072a04042a68b7b00de0dec347800d0eaa056c3f488b50fb239bc6a98de101d62134149817d036e1b7c459822b1f0a31220a8c01919862dea080c01900ca1954037819d0342003400a88ab02020e6c0a38e57109a08d44574101803206840ce80650caa22ac1cb8015062a2dec037800d053a22d47d5884d042a06dc2cc88b31f0a04046288335115e14f414d4101834200640ce800d002a01bc14e88b500ca1954455839716f63eac42682150b3222cc1ce8ee1036e09ec1bd823b0bca033200ccdd5001a0064080821b03420f9c0a384330a92019432b83a702a209641c185bd067a3a74763867b0362056c67e88ef0f2a194c7694151820200341f380650cae00640d08147086601bc14e88ef023213fc33d83950eaa197414987e90fd61f64396826b0c72047c098831d05e504066ea81a1001a0f9c00c8147086601bc1bd852b00ca195c4668015053a23bc6ca81010fd2180c37c87d904d618e41a24101801a0f9c0d080650cae00640a384330a9214ac476882d035501be0ce800d00de05440238101074e) (ReplayFast.packedGroup 6 0x80c08a83c105023b7c6018c7d02f21644751804100b5008e00880a7053a07640d482410962008a053c0110352375412040118352001c0f28e89000e06a40f28007075a001c1b2836d071a0d5c141829300220e1c30085b3037e0f2431c81a305ee1a4408a823f05750046003836506ae0a0c149836d071a08ec0e382f70856192c79e901309fe004403485e5083e068c34882870132029c1d28705023e1ca41e141c7800e08ec1b2835705060a4c1b6838d0a6204540f886390c92190415d82b50e3e1c940d187290ee21ba43488ce90e6e107c1188213042a08b42ff83a5058206c403485f708fe19747d281c7004e128426b84b90b9e31620f8c00706ae0a0c11d845503e20d620d4c157020e06a4111c0072091082e14680aa83ef024c20f820a839b096c6858f228353041c0d441c58aba02fc79041a982ae0e82083c2fb0616055c6a9825d063e0dcc086839d08263eac0ec822b17b20d540838411035221ac1be41a9842a06dc0e641079f5608ac6a9825d063e0dcc0868e95016a3a446278da106fa183432d80b702620e4c22286630a0e1cac39786f90e421c5c0c682c9046635ea05cc1f70529028e1af826881430e9c014829d06ca02e472782bf020e028c14d809308ca3a5427f8119038a069c18a81310cba064c0c7811f0142145406280c70cfa06a40c184a71f5a100c5e741c588ca10540498537074e393c15f825f06ea1a3c74a84ff0232069c18a83dd05260e5432e81c505e611f439586f90ec206346ba842c8147041c14e80b90a6e0e9c72782bf04be1a3c74a84ff0232069c18a8293072a19740f38131027e04ec1ee81c505e611f439684490fd6031424d80831fb2028c0ca860d07121464129827883cf13fc1d38222838b19741ca854f05e61cac398872d0e761e243f584c908a63f62083c3a70172393c15f854f06ca097c14e82eb08fe0714083829a838b024c319850a820f097c14e82eb0c7614dc1ba81010c0634fa080c25f022a0d940fa80ab01d6024407e8ce90dfa1bec3858723054a0af205cc6b306c900a61b2850d00520c54047ccdd0d6500a6291850d0a1e0a741b286b30202124429f882b053600a432d8e9103ce069c32e82be8053097c149836501261acc11382e306f61a3c15083dd011e06ac71f83a70582069c0c98195057e0e5420a8465026204ec05b82f306c21cac39780290ec21b7c39d86e7085e07142ec848108b611642f583d90ab61d32047c365044e0b8c12a808f0e5e1b9c0378eaf017104061b286b3053a151417582e306f6148c287836502020afc23f810706320cf412f8293022a18ec1a187250e461dc437487dd0946063434483d101161794236843e820f0d9428782e3020208e41b282e30a0a041c34582b5013908e61b2850d074e064c0ca813b018a01cc286874b0a1e040411c846d0c3e314c7bb4239887210d45a6410183c613dc0808d8a844f153c2a982bf03c6069a0e2c4150f890406160809d8cb601ba01bc1c51b0a00dc07c409581c6067c11380cb013a025407580ab0a6a03f408a82eb0572032c04a822701d602ac20e80b1174503f61b882390319027604a841d044e032c18c809d016204041b880fd01d602ac29a82630546063437e86fb0e161c8c15282bd0c723d8a151c095056604545d382eb0c960a741558e0484c72f546628ccd0f9e3ad41f3811505d503f604e80fc8203027407140fd864a038a04ec19f083a089c04e82c10d0e040204ec0cb044e02ac20e80b10546025418c8157013a0b8c0a08e5307660a5c188832b1c0e370c06287331772045c5d086f100a203f45cc409d8196089c2dc82eb057e11fc296841d016202540a2843b0196051405580b10632098c04e859507ca3a5408043e5857e069c33c83e48877032c11380ab012a10ec0d581d10af62ea221dc0951d2a069c20a855308ca1a445f385ed0b520a7220fc09101360d6220bc425082e1f3220dc02d084a036c1eb84178fce0d2a1c8c5db013a186a1c7c38f03560e5c0d3438f87220e3c0d0426d821e09b2209c19904811046348868f03490bd617a836a87db0f1c1b2828107490c5e14d81c11dbe0c5a0ebc14703e906462ae81d703210f7e0278b8517162daa1e1c1311f490e8614e82d383360902103c22b000e08ea0fbc1f71b02081c0f48411000e335c1f683eb19860ef41cf8235063207441c9829309b204341b98479079e1a6c0ae82ef0e561be4390818d05a6022c31c85b501f202743058077103e0f7c2d684aa840f04341b9853109ba0b5472b82350822001c23c8629045617941db41f783ee14041e181f7021a0a8c1f6819904760fac66183bd073e14f411a820703a20e84018c03118050f0e0fb82a302ae13ec09441f7821a0a8c0ab81f702521e8408681f707860fb60cd81f487870a8c0ab812907860fb4208c19904750fb61f58cc30a7a07ba0fbc1990336360411d81f507d6330c1cf853d108a08d20f5c1f70f9e07aa1f3cb9d173608345a442398dfa1bec385872304710f9632e8bc2876f0c7c149863b1b250b26149810d1f65029605282c8839306ac0e8831482cf059c1db4007800e0722044c00701110f8e003847a87bb001c7ca43cd800e3c7a1e3c0071ead0f160038f608783001c78543b7800e1d3a1d7c00712310eb600388e6874b001c469439f800e25d21cdc0071251)))) (q (q (ReplayFast.packedGroup 6 0x7fc1e784c31b7a1914168863680b7030c1d38e531c9e016c02340198d3e008c02f801100320cb435940198746017c00c904880bf0e1434b80dd065e0e8c1458e530282021402f80a30191037634f802281ab11c404440a781aa1a7c05380dc81ab1a7c05380230a021a7c053857d0045033e34f80a71052008a053c785014d02c60cc8088814f3f4c08280a70c02001c2ff8e210161029e0538620816302c4008820b00ca412409e8ba3066e03ac1928bb481530ca4193825e814f029c06a8628814f047c34f80ed00463f4c2fc85f1035e18042ff8007066e1a1432080a7002202c403280cf01522efc5d481f91769047e34f80ed00463f4c1114107820e09dc08a82ec820f043413640ed9afe035634f80d501bb11dc01140d588ee08dc0038fd32092001c06a86490c3a3f4c05385a9066e19cc282823d0bc20b5c0a08069002202a403280b1177e2ed45d08bbd03f212e45d48dc91771035630e869f2032317c35680070022008c286808e814f192434e409d8602018c7b58626808b1a3c20a8df51c21009e01380a700d1009e242809d1b1500661c083b8802b0eac2af86191d85004600c8fab002a0d941d683210032005401380d503460d9400886d1075a037414182931f3a0bdc02283a51b2a1fc43a483ed025d0116368853706da0e9c0768639008a0692076c4ff0da20b040d4811e81bb006400a802701aa068c1b280110da214dc1b683ad07060cf406e83a704363a741b182c11d8e06c42198d1d008a031c06286391e9e009206ec3650da20e341b683a51b2a1fc43a483ed0769035606a887d0749035662780b71b4204c41b283ad04aa02d43068e9107da196c213402780323eac8244015804e412400a843d0031005600c802703b2035406e81a31cae10cc72983650da2154c2de828302820cdc1d180ed043604642f482f7002a0c9408a847f0fae13943f284bb1c0103b606a8019004e076406e81a306ca1b442de828309260e9206eceeb01ab4124013c399003300648248cc31aa608ec00c887b034603541d6865d086615741ca81e5020e14dc32d839d0d220ddc141810d05260c7c0db82c90e3e1c9439181930e521cdc37487dd02620bbc1098215031a073c1d2841f045208c413a8d17076e1aa4353861706a60bdc31c87cb1f0a049401340d5873a08ec00c887b0346154c0f280d5074a05841418cc3075a0c7c149839506ee06dc164871f1a2e1f9439483550d861dcc17840d58476006443d81a3072e08541ce85530d2207941bb827b01aa0eb419a80ed0d8602643f487eb039e1c8436f86e50522387c1878433026233ac17b8e1303b214dc6638283021a0ab406e86a103d503b600c887b0c1e068a06ac27b042a154c0e881488033006474a83a51dce0eb41c981e30866153c1d5855f0d92196c05a860d056a08ec6d08c4f026202dc06a833d105638e434682f70152136444440d59dce0eac2af86c90cb60eb405a860d1d2a0e9411d81270505006611d81a30d22154c00c83a71baa0d9406a83371c9e10cc08c8cdd1ca60bdc2868517018e03140de828301da0d641848558837b050419b81170a0a06120d4c22508650696727806881ab37541b283ad064203520bec3a703261ef428a900681ab068c00c8dd506ca00441d6823b06ee1b44160817d0865006611d8377074a00641ac80d5073a3a2419f83b903b2354c1a9828305620eb429e81d1063a07b464340d583460e941cb823b042a154c3488365015206941d680d50da236543f487f10dbe1d241da82e705ca05220d2c1a3072e085434881a505220d4c36f8e170fd219d40ec41a5866e05041d182150346154c7468313039e196c0a4c60f01330e5c20c86c2803308ec20e809b029237540d183a5072e1a4411d837706ca02a400c8e450132008c3828e53066e0e8c0a081ca8293068c2a98691047617942f681d9004616a479e814905060bdc0768432804f31043508c44804706a40088023004e02248088143833e0a9a013c0231d120044065802301aa050c01385f307d903861b9836d04bd02be14f81a6804f004401180d506ae0f7406581430c0202bc12687ad01c22f5c0f080271936324c2148316804f18041c3824f043e09345eb86070b660efc32086810c42009c2e5840c815f18041c380af034a134c12581df043a3eb46f341a5870e00f47f740e18c0209345da8bd7176e181c2d98be10cfa1a045cc8bbf178603845de414386ae032c17d820b027a02c4032810104121f3c6ce8fe0827b0a3c04a82948203067c0fa400d801a0ce2077c21b1de214ea06ac0230022032c8088f190bfe3cf4741845501ce035431c819f0a620402073c19f05d50356073837304bd029e18a81a70356197479c4065819607da020c19f0535008e00881a90482375405e40118022029c0ec81a90482008c020805b867a15cc13880c30a7603dc077835f06aa088423a8c3a8083070c14e837d034a01040b882af0c1e0c2c7ec87ed0e2e0df41c683c106420a0475d8d6280830df418582e10a620b840d285530c1e04f415786cb1fb210543f683670e2e06f442a822a8047004405381d90352008c12082af05820a7412e836900ca0c2c1c6837d008208ac10a827d0782208c64082610b060692020c1b501aa0df427b825d06160a740d2860f02e239440e2855d1c9e050c170854506ba) (q (ReplayFast.packedGroup 6 0x145414680a1067a401c0154033851a050409d80a71baa360406580a1067a00ac019821b0a7500ce0658d811baa02aa015c36102422094055401399d234041a1400380262d6c0018c35041a30fa001c0331872004c5ad802d182e013461e815f187e000c1fa8c370056168c0fd8c2300ce174c0248bfb069e1e3468783d7083a39d40444049809a30f40098b5b005a305c0af80331872000c1fa8c37010a034a001c013006630e4027812f00262d6c0268c3d006630e40168c1702be2fec1a7878b0f261bc4376801316b6013461e804b02be03940368de70006019c6da8da905c62fec09b403380262d6c0168c170096013461e815f09720d3c3c5875707de16fc61f402d987e004c5ad804d187a379c106817b005a30d46238dc507c630e2016c01301b62d6a009c033009a30f409e8033009a30f409a80510066055c01683f9187230fc2df80130092013461e809d01fe308c02983ef0eb634a41a384911aad0146019804d187a05ac61a4033805a0fe461c8c3f0b7e004c024804f009a30f41a7878b0eae113c1f78bdb089a014c08f402d80260124027804d187a0fc40168ba3006601ec07480fb00a205ac0ae8165186a305c5fb809d01fe308c03880f101060a1408a84eb0a760c0c0cd81c880a3032c044834f083a1e3c3ba834a806700b45d180330026012402780630f5e015402880fd00ae0ef4034405781021ea40644051810200cc7d680a900a23a0c137405182b615dc824402d809230dc02780df082e30fa009c049009e013461e84b101f6004c03b80e91746014461b802d084a015c5fb805d182e12e461c8dc9187e308c2e082ca80af12640b283451a060f52028c049096203ec00980e9174601dc0268c3d07f230e425c8c1700ba049a009c049096203ec02a8013186a03f4028803900f901460248013186a014460b809d184612c407d805900ae30e42e280611885015e024804f186e015c5d182cb187d0166009806b1869015e0098c3501fa012425880fb00aa3d02028c04d187a12e461c83f917f60124258866a8027012425880fb009e013461e805118720fe40308c3f186e310c0b385bb05962fdc5d18013182e10245fd4051987e013461e84b9182e12dc623817b0f7101260268c3d07fa100c61f8c39186e012461a816717ee016402884b900ae305a02cc049186a013461e807b08de05ac0444051809a30f461f8049186a100c61b83fd187216fc0fc8c2302ce2fdc01a805900ae055c60b834f00a2034209ec16517ed012623c8048826b057460b404981fa0ff461c806b009230fc2018c370b462052024cc3f07fa30e42df8403186e013461e87b50f66343c3ab865f07de2fdc02484ae80d703f40268c3d096212e409a804d187a12dc25c806b188d04d67f48c16825f371c6f340db809a05a461e40d38cfa3112068cc6107dd021624b8da51a060d12035c305182d0136035804d188d01ae0698085080e2d6c61f820d186a379c76680d117b50136042840716b6034c0358c3f041a30d42008c370056168c1fd8c39009a16fc2ea87b50f66343c3ab83d707de1074260808902ee305a069c08508f2021423b8010810b140406d8c3907fe2d6c0278de7025e2f6c0698084825f056431340db81b630dc02783e9081613d407d812f17461414267412f8b8e30fa06dcc3f080a2d6c06d820d1869036e2028b5b07ee30e40268c3f0b7e013c33f84fb0d02311c0978c450b42175431487b3086e1d5c5d183ef01b613040088c170762379a097c04f089e2f6a093c18b17ed047e62181591845045617f82c282230de40db8327022218ec3758134800b153c00240639b02004200bcebd03be018c7ef8017030d044e05c83ae820b2d4c0768bee8133153c307865d0131040600383a10336090c29b839b049202246ca847508460b6a021cda1016a3a446278065008503f66c080ed866e009e013807b0021009e06580dd01da0cfc01381f501fa3af40d5833d01d61f3c0cb40fd867a0cfc06580dd004e07d408281730632097c07580950536008c048853701fa04540f382ea804f041419f80cb01ba05cc0bf817902023af40e48c03067a097c08a8da1004e0baa080c33f0196037408080a70205041619f80cb01ba0fb405580230d3e0404081c0cb0141040610d81731e6605f2076c0dd067e0c5206ec19f002103661b982c881870d4c16340a981d2199a032c4cd091d01161438281073d00667af81011ebe01940a880cb00320b0413780bd0a6e010474a833d105602b47b180e70aa218e423f804480cb032c00c8f5f017a01042f6853700ca09fc10a8ead0c720802042c0f70021017e1448199075d016e1f98ef880770fac042805b0de633c406180d900be053c0a583490076022405480dd04be04340ed86b901d62fe206ec0d90186017c1a4819b0111017e06c86f3026206ec0618c4f19e2008c02f8277054e092412882570da2044a06cc1bb19e2011a02fccf10376030c627819b04be0afc0d3831505260c7c6b2860d0041016e1d380c30de6016c1a4830101b2086c11082de80b733c402d81bb0de6017c1a040a38da2066c12440858de606ec6788479074e030c042835506663dc4139861306620ea41868684810b030c1d3819501ee03d428c80330862017e06183a71ee20d5402d880b02063afc17e81950bae145473e847901ea) (ReplayFast.packedGroup 6 0xebc048800100460dec128805304920e5434782770526008401382ed020e18ec3448ce90dee1bec39b8723045e0af2013c143005e15741ce8089032601ac7c2805f0059008600082510526050c04880230a6e0dec017805304920e5434780890fae1f8439b86e9042a33a40c6839b05da042424284ef08961ea200fcd8105d5007601f80f8801f0cec149831a8013354c05c4005807614f2000cee7000a00040a08337023213fc66e80c1030a145c0088109198602b41c7815100561bdc008819f014e02f429b81fd0126024402081f50c060332000ccc32092033c1d080010012066c3688032801314dc01d838f019e001424383a3034e06ac307800908ea0d2405b86290c4e17940f98603024a075c2e6853904be003c389827b1af5003e10a827b0559002601d80cf05360f3c0048391004100262f28415034e00ec0d5860f044e001440682bf0a6e0dec1c780cf0822121c38381b30bfa097c33880090fd21dac361800f08c2189c02884fb0b9a1a0c2c98639003e3efc17c81ee801f105422b845b097a02dc3308be680131f64354863910fd000682480cf074214dc1bd841100760014406801d034e0a8415381ab057e15443078d950fd21fb437c87d90dce39bc13585e50c721694007829b0bda10542f381f50e760004240848304be0434004400f8a6e090c002847506920b6c05d800f05320aa412f8df7021a091200ed049019e0e8429b837b007600140cd8101006602241cd8d95003a003c244814b08ea1fa41548b5d0df21f6428b8109031a0adc73740059986010c0248107004e0134175825f0c760a9c00d85370d1e395c15f8005082a0a6c0da8028809b010c01380150146066c00d803b0092010c013801504920bb41cd86bb04ed01260138537008600541d18cc7003600ec72b824306620124098814b009a028c0cd804f01120e6c36b84750692132c3df8e6f0bca15e2026c331002a0e3c00d82eb034e0a9c0d583cb057e154c087860f009a1b0c32d8d2f0f620082026c47f0fd21fac3bc86e5094233ac31c865b0d090126663801b00760e8c7a48bd10ba2005402c40438746393c021838b1ebe006a021ccc3008e006a013c0270196330c00d40278022330c067829d1cae0b4c1c580468037412400d8011002a039c056819f004e01340a08e531f723da409683370d7a0602015c60f011e151c01587e50e221b0c3fa865b039e03ca013c011033e038c0158023028a0f7434f829301420d0c0d581c91e5e1c7a00dc011033e019402a9049002a006c0218069009201bc8248011002a019402a801b033e010c013850500b60cf4345405b827604fc1d3833d07e605ec036816d00b60b741e98645036209e4062807280db0e9c0c481210239009e1d3818f018e031428280268037006c14b832f1ca63a340ac81f30c410196824806d00ca0eca036c0112092067c00a804300d20124037806586c6004a021c2c100de196c19e84f70d1500a617582bf04be04440fa4019983a306c14081c8802b36846278019000e004477380230d3e0052003cc4f01763a446d08065016a1844003855f0d3217ec2c040159d2202d40328015010e01b40cf80288033054c2fd855f0d32006400880070a8a010a036c6990abe1482035c277036e0eba022c06700760e3c0228007019601ac14a81e9040e051c3a8406b8076001c0db831b04ba183c10a80630da21cf41ee4067833a06dc12c406386de1b4403c405b8f9e016c6564061808a06ac13d81f480bb001c0084059804a207a02bc0d5005f330c1288fab075e095c02b839b02c200ba02bc04f073a04ac1078276805f00ec008809104ee0ebc0db828900063614017404f809e014e04485fb10f5013e06a8248806709242398088805f37541ce812b009e009431380330b962f7c1ed802e8067009434d8dd5073a04ac0278033005d013e0278107173100ce1ed84fb0afe14fc420402f8196004a00ccdd50161004e00880590082016400880570056009400c803307ba008c28280a70126038c0cf814502060a4c23281c9002600bc02980e701fa0772019c02500b2015c00c8011005600440cf8032805f00947bb8f811b6a2f5c1ef401980220cf400c85bd0022010400c802b033e024c232805d177603bc6de802e80bb004401583b30392014c1d5855f189e02347768bac804b009423c847708da01666ea805781120664008404d814e0282012c04d08f211dc008846d2092010402c809300ba00641c1805705820e9c10d8e9d1d2a01a42de8ec70a7606c402480c7018a3b3c67e80250ba232a40ba8d5f007a2e04102800280af00441d9805680bb004402080930066008c34f810300af072402983ab0abe1b347768ba880670044824805701c60384020853501261054150808f1dd6395c2868547015a01a4348803302a2014c0aa8f751eca07540e9876b0432085c2d386f90e760a740c684810215016623b847901b9015e0fa80950535015600880192091014e14d80af03550146342868b09f61962026c04d073a0eec23c8477002200ac026837f00bd013623b8479009a0042027c39d025604a2026c02b0d65012e01580b10056032c2389048805736046ea802b078d01260d3865d062900ae282802a80670284300880301861ad2013c117030a060c1978026805736041d380cb1baa029c019818f0326))) (q (q (ReplayFast.packedGroup 5 0xe7c6ea871f0e4a00bc39486e9021a1e5c0fe81a10136025c0e04007803e006c0058013002200940108007189e3a441de80b70cfe005c017800d05ea0022010c0210bca007c00d8015001600340e88dd5005e044c27c827b042a096404c826480430094314401f801604c46db80b71b42004c0088025002a006c01b8001000a0034010801f052a0b541a6819c8043002c0098011007606b46ea813300ad007e13d8197042a1f54033400d802600440128015003600dc000803b001a0cec001827b0469006e7d5800a803300540058013002200ec18d8fab1baa0e7c01781b701b100566a9800b802a006400a80130022009401d801b00c2002c01b8047000605c402280ea8017000400980110076005400d800b03be018403d80130022009407c80f70176045c00f87bf007a379a00fc13b004d006e00a80130022009400d801f004203e407b809f017e158c08b8027867a0602010c013002201ec00a401f80ea0074052401b802a004c008803b0002008c1ee804702e2393c1a8835b0036007c010800f0636348c174401f8002008c18382591b620b6200dc00100460c5400f8db104bd00660098011004a017405981c30dc1005600083cd004e005400980110076009400d81ab062a0744153801902ca062c63b81ef175e01841238628803300041e68027002a00a400980110076009400d801906820afc0d5831503a20a9c01185370d1e00ac6058c09180605a41e5806116ae194c75280b309560a6c0d383f91e461544603872b09661be439d842103f900ae00c82bf0026004401d81ab00020c540e882a7004614dc1bd8025059a07bc1e581230236099c3df81a701ea3c8c04590210e5500660008315054e0afc0998013002200ec0d581d1190600640b281691d7e30145b480ff00e100a600083cd004e004c008803b03560c540e88015054e00940e28f270052320c638816502ba05a40308c0500322da40c8814d006a1efa014c001079a009c00a8013002200ec79381e303560c540e882a7004a0d0440f80290cde043c341865305d500a60f1881f0cde1a0c16282cf0061009e00980110002008c01d819b0736013c010c28100c5005627a8013002200ec0d58001062a074415383cd057e13ec00a82eb039a069a00ec0390039006e09c8ebd081d005e62780bb1b42158c0b9816f0cfa295c07c4013802606646ea80208027032c00d80a7033e000402586b300260f7405081c9004e005c6384027833e000405380cb00361acc00980a103920f7407680251f02178c7388bd707c20a6c6da83df0126039406b8b4b1abe0412009c0cb0ca619dc009402182863eac0a1839d0256) (ReplayFast.packedGroup 3 0x8a40fe400580160e740038e4f002600440128015003600dc0008005078a0034004806b032e0eba004c00d03a2002c0038303016e004c0088025002a006c01b8001000a0c8c0048293052a09ec0cb81b906d6004c00880250016001c181807f029a1efc00e8001000a31cc63a800d0646008c29b837b0e261c5437c8703002e105c20d8210802f06345d4816301d22d9a004c00b000e01fc098801b0002008c1bd868f05de1cac36f82150011001e00980110036002c00b80070002196c7488dd5002a044c0128037000a00340cb8067036e1974132401780360054005801300220004011853700760cec18d81ad0032)) (q (ReplayFast.packedGroup 1 0x2c1ce80071c9e004c0088025002a006c01b8001004614dc1bd868f0076001419d800f06360e7c1cd81a1036e04341ca800301b21c7c39287370dd2) (ReplayFast.packedGroup 0 0x4a000c2be800080071404000c00703c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23934 : (runProg 6 (evenMask 217) (s23934,get4 s23934 0) p23934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h78 h79 h80 h88 h100 h103 h120 h124 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u77 := (R u109 (R u93 (R u79 Z660 79) 93) 109)
  have good : Claims4 f s23934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4007,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u20 Z1002 20),Z5688,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨(R u100 Z1855 100),(R Z7214 u128 128),(R u100 Z1855 100),(R u100 Z1855 100)⟩,(R u120 Z2775 120)⟩,⟨⟨(R u65 Z221 65),Z4547,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1206 20),(R Z6124 u88 88),(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u45 Z2095 45),(R (R Z7577 u88 88) u128 128),(R u45 Z2095 45),(R u45 Z2095 45)⟩,(R u124 Z3094 124)⟩,⟨⟨(R u65 Z441 65),Z4887,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,Z6536,Z1394,Z1394⟩,(R u124 (R u100 Z2285 100) 124),Z3458⟩,⟨⟨(R Z612 u80 80),Z5452,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1530 93),(R Z6827 u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u49 Z2492 49),Z3716⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4077,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),Z5742,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1928,Z7390,Z1928,Z1928⟩,(R (R u120 (R (R Z2888 u88 88) u116 116) 120) u128 128)⟩,⟨⟨Z277,Z4707,Z277,Z277⟩,⟨Z1304,Z6208,Z1304,Z1304⟩,⟨Z2159,(R (R Z7661 u88 88) u116 116),Z2159,Z2159⟩,Z3169⟩,⟨⟨Z501,Z4967,Z501,Z501⟩,⟨(R u20 Z1418 20),Z6604,(R u20 Z1418 20),(R u20 Z1418 20)⟩,(R u109 (R Z2328 u77 77) 109),Z3564⟩,⟨⟨(R u16 (R u14 Z792 14) 16),Z5508,(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨(R u93 Z1590 93),(R Z6920 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2524 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4314,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1120,Z5846,Z1120,Z1120⟩,⟨Z1974,(R Z7507 u88 88),Z1974,Z1974⟩,(R u124 Z2973 124)⟩,⟨⟨Z332,Z4800,Z332,Z332⟩,⟨Z1335,(R Z6356 u88 88),Z1335,Z1335⟩,⟨Z2209,(R Z7811 u128 128),Z2209,Z2209⟩,Z3235⟩,⟨⟨(R u79 Z544 79),Z4993,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1460 u84 84),Z6676,(R Z1460 u84 84),(R Z1460 u84 84)⟩,(R u109 Z2361 109),Z3596⟩,⟨⟨Z928,Z5558,Z928,Z928⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6977 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2579 49),Z3843⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4452,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1170,Z6012,Z1170,Z1170⟩,⟨Z2030,Z7542,Z2030,Z2030⟩,(R Z3023 u60 60)⟩,⟨⟨Z369,Z4837,Z369,Z369⟩,⟨Z1359,(R Z6464 u88 88),Z1359,Z1359⟩,Z2255,Z3326⟩,⟨⟨Z575,Z5036,Z575,Z575⟩,⟨(R u93 Z1495 93),(R Z6800 u116 116),(R u93 Z1495 93),(R u93 Z1495 93)⟩,Z2435,Z3672⟩,⟨⟨(R Z984 u84 84),Z5607,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u100 Z1753 100),Z7086,(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u113 Z2720 113),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4031,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u20 Z1007 20),Z5707,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨(R (R u100 Z1865 100) u116 116),Z7219,(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,Z2780⟩,⟨⟨(R Z244 u77 77),Z4552,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u20 Z1213 20),(R Z6148 u116 116),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u109 Z2116 109),(R Z7606 u116 116),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨Z459,Z4897,Z459,Z459⟩,⟨Z1402,Z6552,Z1402,Z1402⟩,(R u45 Z2306 45),Z3530⟩,⟨⟨(R Z617 u80 80),Z5459,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R Z1552 u78 78),(R Z6838 u128 128),(R Z1552 u78 78),(R Z1552 u78 78)⟩,(R u113 Z2507 113),Z3722⟩⟩,⟨⟨⟨Z35,Z4088,Z35,Z35⟩,⟨Z1098,Z5796,Z1098,Z1098⟩,⟨Z1943,Z7493,Z1943,Z1943⟩,(R (R u120 (R (R Z2892 u88 88) u116 116) 120) u128 128)⟩,⟨⟨Z289,Z4736,Z289,Z289⟩,⟨Z1311,(R Z6231 u128 128),Z1311,Z1311⟩,⟨Z2185,(R (R Z7676 u88 88) u116 116),Z2185,Z2185⟩,Z3183⟩,⟨⟨(R Z508 u78 78),Z4974,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u20 Z1430 20),Z6620,(R u20 Z1430 20),(R u20 Z1430 20)⟩,(R u45 Z2332 45),Z3572⟩,⟨⟨(R u16 Z797 16),Z5527,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨(R u93 Z1594 93),(R Z6959 u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2532 49),Z3763⟩⟩,⟨⟨⟨Z88,Z4351,Z88,Z88⟩,⟨(R Z1142 u88 88),Z5862,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1980 39),(R (R Z7511 u88 88) u128 128),(R u39 Z1980 39),(R u39 Z1980 39)⟩,(R u124 Z2983 124)⟩,⟨⟨(R Z349 u103 103),Z4811,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1344,Z6408,Z1344,Z1344⟩,⟨Z2215,Z7846,Z2215,Z2215⟩,(R Z3260 u128 128)⟩,⟨⟨Z548,Z5001,Z548,Z548⟩,⟨(R u29 Z1474 29),Z6714,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2383 45),Z3619⟩,⟨⟨(R Z932 u84 84),Z5575,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6985,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2612 113),Z3854⟩⟩,⟨⟨⟨Z141,Z4496,Z141,Z141⟩,⟨Z1186,Z6032,Z1186,Z1186⟩,⟨(R (R Z2056 u36 36) u56 56),(R Z7546 u116 116),(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,(R u124 Z3030 124)⟩,⟨⟨Z380,Z4847,Z380,Z380⟩,⟨Z1369,(R Z6480 u88 88),Z1369,Z1369⟩,(R (R Z2268 u36 36) u60 60),Z3337⟩,⟨⟨(R u16 Z583 16),Z5046,(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1501 29),Z6807,(R u29 Z1501 29),(R u29 Z1501 29)⟩,Z2452,Z3680⟩,⟨⟨(R u20 Z990 20),Z5638,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1765,Z7091,Z1765,Z1765⟩,Z2743,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4047,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u20 Z1014 20),Z5723,(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R Z7237 u88 88) u128 128),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,(R u120 Z2815 120)⟩,⟨⟨(R u14 Z261 14),Z4651,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1254,Z6179,Z1254,Z1254⟩,⟨Z2136,Z7625,Z2136,Z2136⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z475,Z4954,Z475,Z475⟩,⟨Z1408,Z6572,Z1408,Z1408⟩,(R u109 Z2315 109),Z3536⟩,⟨⟨(R (R u79 (R Z772 u77 77) 79) u80 80),Z5479,(R (R u79 (R Z772 u77 77) 79) u80 80),(R (R u79 (R Z772 u77 77) 79) u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z6873 u116 116) u128 128),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2512 113),Z3729⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,Z5802,Z1105,Z1105⟩,⟨Z1949,Z7498,Z1949,Z1949⟩,(R u113 Z2927 113)⟩,⟨⟨(R Z297 u78 78),Z4740,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1321,Z6256,Z1321,Z1321⟩,⟨Z2189,(R Z7712 u116 116),Z2189,Z2189⟩,(R Z3207 u128 128)⟩,⟨⟨Z512,Z4980,Z512,Z512⟩,⟨(R u124 Z1443 124),Z6636,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u45 (R u14 Z2336 14) 45),Z3578⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5535,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1625 16),Z6968,(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u113 Z2556 113),Z3774⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4379,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,Z5968,Z1146,Z1146⟩,⟨(R u39 Z1987 39),(R Z7521 u128 128),(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z2987 124)⟩,⟨⟨(R u16 Z358 16),Z4819,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1349,Z6420,Z1349,Z1349⟩,Z2237,Z3268⟩,⟨⟨(R u79 Z556 79),Z5007,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u93 Z1484 93),Z6726,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2394 45),Z3635⟩,⟨⟨(R u20 Z941 20),Z5586,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨Z1712,Z7029,Z1712,Z1712⟩,(R u113 Z2616 113),Z3861⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4528,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1193,Z6072,Z1193,Z1193⟩,⟨(R u120 Z2070 120),(R Z7567 u88 88),(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z3034 124)⟩,⟨⟨(R Z401 u80 80),Z4853,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1382,Z6496,Z1382,Z1382⟩,Z2272,Z3422⟩,⟨⟨Z595,Z5420,Z595,Z595⟩,⟨(R u29 Z1505 29),Z6815,(R u29 Z1505 29),(R u29 Z1505 29)⟩,Z2456,Z3686⟩,⟨⟨(R u20 Z994 20),Z5654,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨(R u100 Z1799 100),(R (R Z7112 u88 88) u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u120 Z2762 120),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4066,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u29 Z1057 29),Z5736,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u109 Z1906 109),Z7312,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2822 120)⟩,⟨⟨(R u14 Z265 14),Z4702,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1286 93),Z6199,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2151,(R (R Z7637 u88 88) u116 116),Z2151,Z2151⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z489,Z4961,Z489,Z489⟩,⟨Z1413,Z6588,Z1413,Z1413⟩,(R u109 Z2320 109),Z3542⟩,⟨⟨(R u16 (R u14 Z788 14) 16),Z5497,(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨(R u93 Z1580 93),(R Z6905 u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2518 113),Z3737⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4115,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1116,Z5838,Z1116,Z1116⟩,⟨Z1970,(R Z7503 u88 88),Z1970,Z1970⟩,Z2946⟩,⟨⟨(R u39 Z310 39),Z4746,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1329,Z6284,Z1329,Z1329⟩,⟨Z2198,Z7761,Z2198,Z2198⟩,Z3216⟩,⟨⟨(R Z537 u15 15),Z4986,(R Z537 u15 15),(R Z537 u15 15)⟩,⟨Z1451,(R Z6660 u116 116),Z1451,Z1451⟩,(R u109 Z2356 109),Z3591⟩,⟨⟨(R u20 Z896 20),Z5541,(R u20 Z896 20),(R u20 Z896 20)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6973 u88 88),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,Z2575,Z3799⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4414,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1155,Z5992,Z1155,Z1155⟩,⟨(R u39 Z1999 39),Z7534,(R u39 Z1999 39),(R u39 Z1999 39)⟩,Z2997⟩,⟨⟨(R u16 Z364 16),Z4827,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1355,Z6440,Z1355,Z1355⟩,Z2242,(R (R Z3286 u56 56) u60 60)⟩,⟨⟨Z568,Z5023,Z568,Z568⟩,⟨(R u93 Z1489 93),Z6793,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 (R u79 Z2412 79) 109),Z3644⟩,⟨⟨Z954,Z5601,Z954,Z954⟩,⟨(R Z1736 u36 36),Z7082,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R u49 Z2688 49),Z3874⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4534,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z1200,(R Z6099 u128 128),Z1200,Z1200⟩,⟨(R u120 (R u100 Z2075 100) 120),(R (R Z7572 u88 88) u116 116),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,Z3051⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4869,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1386,(R Z6512 u116 116),Z1386,Z1386⟩,(R u124 Z2280 124),Z3452⟩,⟨⟨Z605,Z5432,Z605,Z605⟩,⟨(R u29 Z1509 29),(R Z6822 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R (R Z2484 u80 80) u128 128),Z3708⟩,⟨⟨(R u20 Z998 20),Z5661,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R u100 Z1848 100),Z7204,(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u120 Z2771 120),Z3976⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4008,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z1004 20),Z5693,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨(R u100 Z1857 100),(R Z7215 u88 88),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u120 Z2776 120)⟩,⟨⟨(R u65 Z226 65),Z4548,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u20 Z1207 20),Z6128,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u45 Z2096 45),Z7581,(R u45 Z2096 45),(R u45 Z2096 45)⟩,(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩,⟨⟨(R u65 Z446 65),Z4888,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1395,Z6540,Z1395,Z1395⟩,(R u124 Z2287 124),Z3510⟩,⟨⟨(R Z613 u80 80),Z5455,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1531 93),(R (R Z6828 u88 88) u128 128),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2496 49),Z3718⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4078,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),Z5745,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,(R Z7489 u88 88),Z1936,Z1936⟩,(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩,⟨⟨Z283,Z4708,Z283,Z283⟩,⟨Z1307,(R Z6211 u116 116),Z1307,Z1307⟩,⟨Z2161,(R (R Z7666 u88 88) u128 128),Z2161,Z2161⟩,Z3180⟩,⟨⟨Z505,Z4968,Z505,Z505⟩,⟨(R u20 Z1421 20),(R Z6608 u116 116),(R u20 Z1421 20),(R u20 Z1421 20)⟩,Z2329,Z3566⟩,⟨⟨(R u16 (R u14 Z793 14) 16),Z5510,(R u16 (R u14 Z793 14) 16),(R u16 (R u14 Z793 14) 16)⟩,⟨(R u93 (R u79 Z1591 79) 93),(R Z6947 u88 88),(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u49 Z2525 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4318,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,Z5852,Z1121,Z1121⟩,⟨Z1975,(R Z7508 u88 88),Z1975,Z1975⟩,(R u124 Z2975 124)⟩,⟨⟨(R u79 Z334 79),Z4802,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1336,Z6367,Z1336,Z1336⟩,⟨Z2210,Z7825,Z2210,Z2210⟩,Z3237⟩,⟨⟨(R u79 Z545 79),Z4996,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u29 Z1469 29),Z6680,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u109 Z2363 109),Z3613⟩,⟨⟨Z929,Z5566,Z929,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6980 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2587 49),Z3847⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4462,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1171,Z6016,Z1171,Z1171⟩,⟨(R u39 Z2032 39),Z7543,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3026 124)⟩,⟨⟨(R u16 Z370 16),Z4838,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1360,(R Z6468 u88 88),Z1360,Z1360⟩,(R (R Z2263 u36 36) u60 60),Z3327⟩,⟨⟨(R u16 Z576 16),Z5037,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u93 Z1497 93),Z6803,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u16 Z2444 16),Z3675⟩,⟨⟨(R Z985 u84 84),Z5620,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1755,Z7087,Z1755,Z1755⟩,Z2731,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4032,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u20 Z1008 20),Z5718,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨(R (R u100 Z1867 100) u116 116),Z7220,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,Z2785⟩,⟨⟨Z247,Z4603,Z247,Z247⟩,⟨Z1215,Z6152,Z1215,Z1215⟩,⟨(R u109 Z2121 109),(R Z7611 u128 128),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩,⟨⟨(R u14 Z465 14),Z4903,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1403,Z6556,Z1403,Z1403⟩,(R u45 (R Z2312 u13 13) 45),Z3531⟩,⟨⟨(R u16 (R u14 Z682 14) 16),Z5462,(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1553,(R Z6857 u116 116),Z1553,Z1553⟩,(R u113 Z2508 113),Z3725⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4095,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1099,Z5797,Z1099,Z1099⟩,⟨Z1945,Z7494,Z1945,Z1945⟩,(R u49 Z2895 49)⟩,⟨⟨Z292,Z4737,Z292,Z292⟩,⟨Z1315,Z6244,Z1315,Z1315⟩,⟨Z2186,(R (R (R Z7677 u88 88) u116 116) u128 128),Z2186,Z2186⟩,Z3203⟩,⟨⟨Z509,Z4977,Z509,Z509⟩,⟨(R Z1436 u60 60),Z6624,(R Z1436 u60 60),(R Z1436 u60 60)⟩,(R u45 (R u14 Z2333 14) 45),Z3574⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5530,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 (R u79 Z1595 79) 93),Z6961,(R u93 (R u79 Z1595 79) 93),(R u93 (R u79 Z1595 79) 93)⟩,(R u113 Z2553 113),Z3765⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4352,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1143 u88 88),Z5868,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1981 39),Z7513,(R u39 Z1981 39),(R u39 Z1981 39)⟩,(R u124 Z2984 124)⟩,⟨⟨Z353,Z4812,Z353,Z353⟩,⟨Z1345,Z6412,Z1345,Z1345⟩,Z2225,(R Z3261 u128 128)⟩,⟨⟨(R u79 Z550 79),Z5003,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u29 Z1477 29),Z6718,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 (R u39 Z2384 39) 45),Z3620⟩,⟨⟨(R Z933 u84 84),Z5576,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7009,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2613 113),Z3855⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4519,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1187,Z6052,Z1187,Z1187⟩,⟨(R u100 Z2067 100),(R Z7553 u116 116),(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u124 Z3031 124)⟩,⟨⟨Z386,Z4848,Z386,Z386⟩,⟨Z1370,(R Z6484 u88 88),Z1370,Z1370⟩,Z2269,Z3339⟩,⟨⟨(R u16 Z584 16),Z5049,(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1502 29),Z6810,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u16 Z2453 16),Z3682⟩,⟨⟨(R u20 Z991 20),Z5641,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R u39 Z1782 39),Z7093,(R u39 Z1782 39),(R u39 Z1782 39)⟩,Z2751,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4048,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1042,Z5724,Z1042,Z1042⟩,⟨Z1871,(R Z7256 u128 128),Z1871,Z1871⟩,(R u120 Z2817 120)⟩,⟨⟨(R u14 Z262 14),Z4655,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u29 Z1255 29),(R Z6188 u88 88),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2138,(R Z7633 u88 88),Z2138,Z2138⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u14 Z476 14),Z4955,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1409,(R Z6579 u116 116),Z1409,Z1409⟩,(R u109 Z2316 109),Z3538⟩,⟨⟨(R (R u79 (R Z773 u77 77) 79) u80 80),Z5488,(R (R u79 (R Z773 u77 77) 79) u80 80),(R (R u79 (R Z773 u77 77) 79) u80 80)⟩,⟨(R u29 Z1564 29),Z6876,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2513 113),Z3732⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4103,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,Z5806,Z1107,Z1107⟩,⟨Z1963,(R Z7500 u128 128),Z1963,Z1963⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z298 u78 78),Z4742,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1323,Z6264,Z1323,Z1323⟩,⟨Z2191,(R (R Z7722 u116 116) u128 128),Z2191,Z2191⟩,(R Z3208 u128 128)⟩,⟨⟨Z522,Z4982,Z522,Z522⟩,⟨Z1445,Z6644,Z1445,Z1445⟩,(R u45 Z2337 45),Z3581⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5536,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1626 16),(R Z6970 u128 128),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u113 Z2557 113),Z3793⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4402,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1147 u88 88),Z5980,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1989 39),Z7523,(R u39 Z1989 39),(R u39 Z1989 39)⟩,(R u124 Z2988 124)⟩,⟨⟨Z360,Z4821,Z360,Z360⟩,⟨Z1350,(R Z6428 u116 116),Z1350,Z1350⟩,Z2238,Z3274⟩,⟨⟨(R u79 Z557 79),Z5010,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u93 Z1485 93),Z6735,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 (R u39 Z2396 39) 45),Z3637⟩,⟨⟨(R u20 Z942 20),Z5587,(R u20 Z942 20),(R u20 Z942 20)⟩,⟨(R Z1733 u36 36),(R Z7030 u128 128),(R Z1733 u36 36),(R Z1733 u36 36)⟩,(R u113 Z2617 113),Z3866⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4531,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨(R Z1195 u88 88),(R Z6080 u116 116),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2071,(R Z7568 u88 88),Z2071,Z2071⟩,(R u124 Z3035 124)⟩,⟨⟨(R Z402 u88 88),Z4854,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1383,Z6500,Z1383,Z1383⟩,(R u100 Z2273 100),Z3427⟩,⟨⟨Z599,Z5424,Z599,Z599⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6817 u128 128),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,Z2466,Z3688⟩,⟨⟨(R u20 Z995 20),Z5656,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨(R Z1817 u103 103),Z7165,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u120 Z2763 120),Z3888⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4067,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),Z5737,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1920 u103 103),Z7321,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R Z2839 u103 103)⟩,⟨⟨(R u14 Z267 14),Z4703,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1287 93),Z6200,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2152,(R Z7638 u88 88),Z2152,Z2152⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z495,Z4964,Z495,Z495⟩,⟨Z1414,Z6592,Z1414,Z1414⟩,(R u109 Z2322 109),Z3543⟩,⟨⟨(R u16 (R u14 Z789 14) 16),Z5498,(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨(R u93 Z1581 93),Z6906,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2521 113),Z3738⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1117,Z5841,Z1117,Z1117⟩,⟨Z1971,(R Z7504 u88 88),Z1971,Z1971⟩,Z2965⟩,⟨⟨(R u79 Z328 79),Z4749,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1330,Z6288,Z1330,Z1330⟩,⟨Z2199,Z7789,Z2199,Z2199⟩,Z3232⟩,⟨⟨(R u79 Z539 79),Z4989,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u124 Z1452 124),(R Z6664 u116 116),(R u124 Z1452 124),(R u124 Z1452 124)⟩,(R u109 Z2357 109),Z3593⟩,⟨⟨(R u20 Z898 20),Z5552,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R Z6974 u88 88),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,(R u49 Z2576 49),Z3811⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4426,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1160,Z5996,Z1160,Z1160⟩,⟨(R u39 Z2001 39),Z7535,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2999⟩,⟨⟨Z366,Z4831,Z366,Z366⟩,⟨Z1356,(R Z6452 u88 88),Z1356,Z1356⟩,Z2243,Z3318⟩,⟨⟨Z569,Z5024,Z569,Z569⟩,⟨(R u93 Z1490 93),(R Z6794 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2420 109),Z3647⟩,⟨⟨Z979,Z5602,Z979,Z979⟩,⟨(R u100 Z1749 100),(R Z7083 u88 88),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u113 Z2708 113),Z3875⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4535,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u20 Z1202 20),Z6108,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨(R u120 Z2076 120),(R Z7573 u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 Z3081 124)⟩,⟨⟨Z406,Z4871,Z406,Z406⟩,⟨Z1388,Z6516,Z1388,Z1388⟩,(R u124 (R u100 Z2282 100) 124),Z3454⟩,⟨⟨Z606,Z5438,Z606,Z606⟩,⟨(R u29 (R u14 Z1510 14) 29),(R (R Z6823 u88 88) u116 116),(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,(R (R Z2485 u80 80) u128 128),Z3710⟩,⟨⟨(R u20 Z999 20),Z5662,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R u100 Z1849 100),Z7207,(R u100 Z1849 100),(R u100 Z1849 100)⟩,(R u120 Z2772 120),Z4003⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4027,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z1005 20),Z5700,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨(R u100 Z1859 100),Z7216,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2777⟩,⟨⟨(R u65 Z232 65),Z4550,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1209,Z6132,Z1209,Z1209⟩,⟨(R u109 Z2110 109),(R Z7582 u116 116),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩,⟨⟨(R u65 Z447 65),Z4889,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1396,Z6544,Z1396,Z1396⟩,(R u124 (R u100 Z2288 100) 124),Z3527⟩,⟨⟨(R Z614 u80 80),Z5457,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1533 93),Z6832,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2505 49),Z3719⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4079,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1091,Z5746,Z1091,Z1091⟩,⟨Z1937,Z7490,Z1937,Z1937⟩,(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩,⟨⟨Z285,Z4730,Z285,Z285⟩,⟨Z1309,(R Z6212 u116 116),Z1309,Z1309⟩,⟨Z2183,(R (R Z7667 u88 88) u116 116),Z2183,Z2183⟩,Z3181⟩,⟨⟨(R Z506 u78 78),Z4970,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u20 Z1424 20),Z6612,(R u20 Z1424 20),(R u20 Z1424 20)⟩,(R u45 Z2330 45),Z3569⟩,⟨⟨(R u16 Z795 16),Z5516,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R u93 Z1592 93),Z6948,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2527 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4326,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1138,Z5855,Z1138,Z1138⟩,⟨Z1976,(R Z7509 u88 88),Z1976,Z1976⟩,(R u124 Z2976 124)⟩,⟨⟨(R u79 Z340 79),Z4806,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1341,(R Z6399 u128 128),Z1341,Z1341⟩,⟨Z2211,(R Z7835 u116 116),Z2211,Z2211⟩,(R Z3258 u128 128)⟩,⟨⟨Z546,Z4997,Z546,Z546⟩,⟨(R u29 Z1470 29),Z6684,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R Z2381 u78 78),Z3614⟩,⟨⟨(R Z930 u84 84),Z5567,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6981 u88 88) u128 128),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2588 49),Z3848⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4471,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1172,Z6020,Z1172,Z1172⟩,⟨(R u39 Z2034 39),Z7544,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z3028 124)⟩,⟨⟨(R u16 Z371 16),Z4842,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1362,(R (R Z6472 u88 88) u116 116),Z1362,Z1362⟩,(R (R Z2266 u36 36) u60 60),Z3333⟩,⟨⟨(R u16 Z578 16),Z5042,(R u16 Z578 16),(R u16 Z578 16)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z6805 u128 128),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u16 Z2445 16),Z3677⟩,⟨⟨(R Z986 u84 84),Z5632,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1756,Z7088,Z1756,Z1756⟩,Z2734,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4043,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u20 Z1009 20),Z5719,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z7221 u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z2787⟩,⟨⟨(R u14 Z255 14),Z4604,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u20 Z1218 20),Z6156,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u109 Z2122 109),(R Z7612 u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩,⟨⟨(R u14 Z471 14),Z4952,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1406,Z6560,Z1406,Z1406⟩,(R u109 Z2313 109),Z3533⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z5463,(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1554 29),(R Z6862 u128 128),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2509 113),Z3726⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4099,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1101,Z5800,Z1101,Z1101⟩,⟨Z1946,(R Z7495 u116 116),Z1946,Z1946⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z294 u78 78),Z4738,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1316,(R Z6248 u88 88),Z1316,Z1316⟩,⟨Z2187,(R Z7680 u88 88),Z2187,Z2187⟩,(R Z3205 u128 128)⟩,⟨⟨(R Z510 u78 78),Z4978,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1440,(R Z6628 u128 128),Z1440,Z1440⟩,(R u45 Z2334 45),Z3575⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5531,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1616 16),Z6963,(R u16 Z1616 16),(R u16 Z1616 16)⟩,(R u113 Z2554 113),Z3767⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4366,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1144 u88 88),Z5960,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1983 39),Z7514,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z2985 124)⟩,⟨⟨(R u16 Z355 16),Z4815,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1347,Z6415,Z1347,Z1347⟩,Z2231,Z3263⟩,⟨⟨(R u79 Z551 79),Z5005,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u29 Z1481 29),(R Z6719 u88 88),(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u45 Z2385 45),Z3632⟩,⟨⟨Z934,Z5579,Z934,Z934⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7010 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2614 113),Z3856⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4520,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1190,(R Z6056 u88 88),Z1190,Z1190⟩,⟨(R u120 (R u100 Z2068 100) 120),(R (R Z7556 u116 116) u128 128),(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,(R u124 Z3032 124)⟩,⟨⟨Z392,Z4850,Z392,Z392⟩,⟨Z1380,(R Z6488 u88 88),Z1380,Z1380⟩,(R u100 Z2270 100),Z3359⟩,⟨⟨Z593,Z5050,Z593,Z593⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6811,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,(R u16 Z2454 16),Z3683⟩,⟨⟨(R u20 Z992 20),Z5645,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨(R u39 Z1783 39),(R Z7095 u88 88),(R u39 Z1783 39),(R u39 Z1783 39)⟩,Z2754,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1044 29),Z5732,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 (R u39 Z1873 39) 45),Z7285,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,(R u120 Z2818 120)⟩,⟨⟨Z263,Z4656,Z263,Z263⟩,⟨(R u29 Z1266 29),Z6192,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2140,(R Z7635 u88 88),Z2140,Z2140⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u14 Z478 14),Z4957,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1410,(R Z6580 u116 116),Z1410,Z1410⟩,(R u109 Z2318 109),Z3539⟩,⟨⟨(R (R u79 (R Z774 u77 77) 79) u80 80),Z5489,(R (R u79 (R Z774 u77 77) 79) u80 80),(R (R u79 (R Z774 u77 77) 79) u80 80)⟩,⟨(R u29 Z1566 29),Z6888,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 Z2515 113),Z3733⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4104,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z5809,Z1108,Z1108⟩,⟨Z1964,(R Z7501 u88 88),Z1964,Z1964⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z299 u78 78),Z4744,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1327,Z6268,Z1327,Z1327⟩,⟨Z2192,Z7725,Z2192,Z2192⟩,Z3209⟩,⟨⟨(R Z533 u15 15),Z4984,(R Z533 u15 15),(R Z533 u15 15)⟩,⟨(R u124 Z1446 124),(R Z6651 u128 128),(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u45 (R u14 Z2338 14) 45),Z3585⟩,⟨⟨Z883,Z5537,Z883,Z883⟩,⟨Z1628,(R Z6971 u88 88),Z1628,Z1628⟩,(R u113 Z2558 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4403,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R Z5984 u88 88),Z1148,Z1148⟩,⟨(R u39 Z1996 39),Z7531,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z2989⟩,⟨⟨(R u16 Z361 16),Z4824,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1353,Z6432,Z1353,Z1353⟩,Z2239,Z3280⟩,⟨⟨Z562,Z5011,Z562,Z562⟩,⟨(R u93 Z1486 93),Z6750,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2409 109),Z3639⟩,⟨⟨(R u20 Z943 20),Z5593,(R u20 Z943 20),(R u20 Z943 20)⟩,⟨(R Z1734 u36 36),Z7039,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R (R Z2649 u36 36) u56 56) u60 60),Z3868⟩⟩,⟨⟨⟨Z178,Z4532,Z178,Z178⟩,⟨(R Z1196 u88 88),Z6084,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 Z2072 120),(R Z7570 u88 88),(R u120 Z2072 120),(R u120 Z2072 120)⟩,Z3038⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4857,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1384,Z6504,Z1384,Z1384⟩,(R u124 (R u100 Z2276 100) 124),Z3430⟩,⟨⟨Z600,Z5426,Z600,Z600⟩,⟨(R u29 Z1507 29),(R Z6818 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,Z2472,Z3691⟩,⟨⟨(R u20 Z996 20),Z5657,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨(R u100 Z1845 100),Z7202,(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R u120 Z2764 120),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4070,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),Z5738,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1924,(R Z7332 u88 88),Z1924,Z1924⟩,(R u120 Z2869 120)⟩,⟨⟨Z270,Z4704,Z270,Z270⟩,⟨(R u93 Z1292 93),Z6203,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2156,(R Z7640 u88 88),Z2156,Z2156⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z499,Z4965,Z499,Z499⟩,⟨(R u20 Z1415 20),Z6596,(R u20 Z1415 20),(R u20 Z1415 20)⟩,(R u109 Z2323 109),Z3547⟩,⟨⟨(R u16 (R u14 Z790 14) 16),Z5501,(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨(R u93 (R u79 Z1582 79) 93),(R Z6911 u116 116),(R u93 (R u79 Z1582 79) 93),(R u93 (R u79 Z1582 79) 93)⟩,Z2522,Z3739⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4119,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1118,Z5842,Z1118,Z1118⟩,⟨Z1972,(R Z7505 u88 88),Z1972,Z1972⟩,(R Z2967 u60 60)⟩,⟨⟨Z329,Z4750,Z329,Z329⟩,⟨Z1332,Z6351,Z1332,Z1332⟩,⟨Z2203,(R (R Z7807 u116 116) u128 128),Z2203,Z2203⟩,Z3233⟩,⟨⟨Z542,Z4990,Z542,Z542⟩,⟨(R u124 Z1455 124),(R Z6668 u116 116),(R u124 Z1455 124),(R u124 Z1455 124)⟩,(R u109 Z2358 109),Z3594⟩,⟨⟨Z926,Z5553,Z926,Z926⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z6975 u88 88),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,(R u49 Z2577 49),Z3823⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4450,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1167,Z6000,Z1167,Z1167⟩,⟨(R u39 Z2002 39),Z7539,(R u39 Z2002 39),(R u39 Z2002 39)⟩,Z3018⟩,⟨⟨(R u16 Z367 16),Z4833,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1357,(R Z6456 u88 88),Z1357,Z1357⟩,Z2246,Z3324⟩,⟨⟨(R u16 Z572 16),Z5027,(R u16 Z572 16),(R u16 Z572 16)⟩,⟨(R u93 Z1492 93),Z6798,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 (R u79 Z2421 79) 109),Z3649⟩,⟨⟨Z980,Z5603,Z980,Z980⟩,⟨(R u100 Z1750 100),Z7084,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u113 Z2713 113),Z3876⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4536,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1203,Z6116,Z1203,Z1203⟩,⟨Z2083,(R Z7574 u88 88),Z2083,Z2083⟩,(R u124 Z3082 124)⟩,⟨⟨(R u1 Z408 1),Z4874,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1389,Z6524,Z1389,Z1389⟩,(R u100 Z2283 100),Z3455⟩,⟨⟨Z607,Z5443,Z607,Z607⟩,⟨(R u93 Z1527 93),(R Z6824 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R (R Z2486 u80 80) u128 128),Z3713⟩,⟨⟨(R u20 Z1000 20),Z5675,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨(R u100 Z1851 100),Z7208,(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R u120 Z2773 120),Z4004⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4030,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u20 Z1006 20),Z5701,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨(R u100 Z1862 100),Z7218,(R u100 Z1862 100),(R u100 Z1862 100)⟩,Z2778⟩,⟨⟨(R u65 Z233 65),Z4551,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u20 Z1212 20),Z6136,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u109 Z2115 109),(R Z7587 u128 128),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R u124 Z3101 124) u128 128)⟩,⟨⟨(R Z455 u77 77),Z4896,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1400,(R Z6548 u116 116),Z1400,Z1400⟩,(R u45 Z2300 45),Z3528⟩,⟨⟨(R Z616 u80 80),Z5458,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1535 93),(R Z6833 u116 116),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2506 113),Z3721⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4080,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,Z5752,Z1095,Z1095⟩,⟨Z1940,Z7492,Z1940,Z1940⟩,(R (R u120 (R (R Z2891 u88 88) u116 116) 120) u128 128)⟩,⟨⟨Z286,Z4732,Z286,Z286⟩,⟨Z1310,Z6224,Z1310,Z1310⟩,⟨Z2184,(R (R Z7673 u88 88) u116 116),Z2184,Z2184⟩,Z3182⟩,⟨⟨(R Z507 u78 78),Z4973,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u20 Z1427 20),Z6616,(R u20 Z1427 20),(R u20 Z1427 20)⟩,(R u45 Z2331 45),Z3570⟩,⟨⟨(R u16 Z796 16),Z5521,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6956,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u49 Z2530 49),Z3762⟩⟩,⟨⟨⟨Z87,Z4350,Z87,Z87⟩,⟨Z1140,Z5856,Z1140,Z1140⟩,⟨(R u39 Z1978 39),(R Z7510 u88 88),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2978⟩,⟨⟨(R u79 Z343 79),Z4808,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1342,(R Z6404 u88 88),Z1342,Z1342⟩,⟨Z2212,Z7844,Z2212,Z2212⟩,(R Z3259 u128 128)⟩,⟨⟨Z547,Z5000,Z547,Z547⟩,⟨(R u29 Z1473 29),(R Z6707 u128 128),(R u29 Z1473 29),(R u29 Z1473 29)⟩,Z2382,Z3615⟩,⟨⟨(R Z931 u84 84),Z5572,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6982,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2589 49),Z3850⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4495,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1173,Z6024,Z1173,Z1173⟩,⟨(R u39 Z2039 39),(R Z7545 u128 128),(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z3029 124)⟩,⟨⟨(R u16 Z373 16),Z4844,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1364,(R Z6476 u88 88),Z1364,Z1364⟩,(R (R Z2267 u36 36) u60 60),Z3335⟩,⟨⟨Z581,Z5045,Z581,Z581⟩,⟨Z1500,(R Z6806 u88 88),Z1500,Z1500⟩,(R u16 Z2451 16),Z3679⟩,⟨⟨Z988,Z5633,Z988,Z988⟩,⟨Z1763,(R Z7089 u116 116),Z1763,Z1763⟩,Z2742,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4044,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1011 20),Z5720,(R u20 Z1011 20),(R u20 Z1011 20)⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z7226 u128 128),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,(R u39 Z2807 39)⟩,⟨⟨(R u14 Z256 14),Z4616,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1225 u56 56),Z6164,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨Z2133,(R (R Z7622 u116 116) u128 128),Z2133,Z2133⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u14 Z472 14),Z4953,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1407,Z6564,Z1407,Z1407⟩,(R u109 Z2314 109),Z3534⟩,⟨⟨(R (R u79 (R Z771 u77 77) 79) u80 80),Z5476,(R (R u79 (R Z771 u77 77) 79) u80 80),(R (R u79 (R Z771 u77 77) 79) u80 80)⟩,⟨(R u29 Z1555 29),(R Z6863 u116 116),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2511 113),Z3727⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4101,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1102,Z5801,Z1102,Z1102⟩,⟨Z1948,Z7497,Z1948,Z1948⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z295 u78 78),Z4739,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1317,Z6252,Z1317,Z1317⟩,⟨Z2188,(R Z7706 u116 116),Z2188,Z2188⟩,(R Z3206 u128 128)⟩,⟨⟨(R Z511 u78 78),Z4979,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1442,(R Z6632 u116 116),Z1442,Z1442⟩,(R u45 Z2335 45),Z3577⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5533,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1623 16),Z6964,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2555 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4378,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1145 u88 88),Z5964,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1984 39),(R Z7516 u116 116),(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z2986 124)⟩,⟨⟨Z356,Z4817,Z356,Z356⟩,⟨Z1348,Z6416,Z1348,Z1348⟩,Z2235,Z3267⟩,⟨⟨(R u79 Z555 79),Z5006,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z6723,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,(R u45 (R u39 Z2393 39) 45),Z3633⟩,⟨⟨Z936,Z5580,Z936,Z936⟩,⟨(R u113 (R u65 Z1705 65) 113),Z7014,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2615 113),Z3857⟩⟩,⟨⟨⟨Z172,Z4527,Z172,Z172⟩,⟨Z1192,Z6068,Z1192,Z1192⟩,⟨(R u100 Z2069 100),Z7559,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u124 Z3033 124)⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4852,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1381,(R (R Z6491 u88 88) u128 128),Z1381,Z1381⟩,(R u124 Z2271 124),Z3375⟩,⟨⟨Z594,Z5056,Z594,Z594⟩,⟨(R u29 Z1504 29),(R Z6812 u116 116),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u16 Z2455 16),Z3684⟩,⟨⟨(R u20 Z993 20),Z5646,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R Z1789 u36 36),Z7096,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R Z2756 u56 56),Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1056 29),Z5733,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u109 Z1905 109),(R Z7308 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2820 120)⟩,⟨⟨(R u14 Z264 14),Z4675,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨(R u93 Z1281 93),Z6196,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2150,(R Z7636 u88 88),Z2150,Z2150⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z488,Z4960,Z488,Z488⟩,⟨Z1411,Z6584,Z1411,Z1411⟩,(R u109 Z2319 109),Z3540⟩,⟨⟨(R u79 (R Z776 u77 77) 79),Z5494,(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨(R u29 Z1568 29),(R Z6895 u116 116),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 Z2516 113),Z3735⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4114,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1111,Z5810,Z1111,Z1111⟩,⟨Z1969,(R Z7502 u88 88),Z1969,Z1969⟩,Z2942⟩,⟨⟨Z300,Z4745,Z300,Z300⟩,⟨Z1328,(R Z6272 u116 116),Z1328,Z1328⟩,⟨Z2197,(R Z7747 u128 128),Z2197,Z2197⟩,Z3211⟩,⟨⟨Z536,Z4985,Z536,Z536⟩,⟨(R u124 Z1449 124),(R Z6656 u116 116),(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u45 (R u14 Z2339 14) 45),Z3589⟩,⟨⟨(R u20 Z894 20),Z5540,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1653 u80 80) u88 88),(R Z6972 u88 88),(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R Z2574 u116 116),Z3797⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4404,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1153,Z5988,Z1153,Z1153⟩,⟨(R u39 Z1998 39),(R Z7533 u116 116),(R u39 Z1998 39),(R u39 Z1998 39)⟩,Z2991⟩,⟨⟨(R u16 Z362 16),Z4825,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1354,Z6436,Z1354,Z1354⟩,Z2240,(R (R Z3285 u56 56) u60 60)⟩,⟨⟨Z565,Z5022,Z565,Z565⟩,⟨(R u93 Z1488 93),Z6751,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u109 Z2411 109),Z3642⟩,⟨⟨Z953,Z5599,Z953,Z953⟩,⟨(R Z1735 u36 36),Z7054,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u49 Z2682 49),Z3873⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4533,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R Z1198 u88 88),Z6088,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z7571 u88 88),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,Z3043⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4858,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1385,Z6508,Z1385,Z1385⟩,(R u124 Z2278 124),Z3451⟩,⟨⟨Z601,Z5429,Z601,Z601⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z6821 u88 88),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,(R Z2483 u80 80),Z3707⟩,⟨⟨(R u20 Z997 20),Z5658,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R u100 Z1846 100),(R Z7203 u88 88),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2768,Z3975⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4075,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),Z5741,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1925,Z7344,Z1925,Z1925⟩,(R (R u120 (R Z2887 u116 116) 120) u128 128)⟩,⟨⟨Z276,Z4706,Z276,Z276⟩,⟨(R u93 Z1293 93),Z6204,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2158,(R (R Z7642 u88 88) u128 128),Z2158,Z2158⟩,Z3158⟩,⟨⟨Z500,Z4966,Z500,Z500⟩,⟨Z1416,(R Z6599 u128 128),Z1416,Z1416⟩,(R u109 Z2325 109),Z3563⟩,⟨⟨(R u16 (R u14 Z791 14) 16),Z5502,(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨(R u93 Z1583 93),(R Z6916 u128 128),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2523 49),Z3741⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4120,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,Z5845,Z1119,Z1119⟩,⟨Z1973,(R (R Z7506 u88 88) u116 116),Z1973,Z1973⟩,(R Z2970 u60 60)⟩,⟨⟨(R u79 Z331 79),Z4799,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1333,(R Z6355 u88 88),Z1333,Z1333⟩,⟨Z2205,Z7810,Z2205,Z2205⟩,Z3234⟩,⟨⟨(R u79 Z543 79),Z4991,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u124 Z1458 124),(R (R Z6672 u116 116) u128 128),(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u109 Z2360 109),Z3595⟩,⟨⟨Z927,Z5554,Z927,Z927⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R Z6976 u88 88) u116 116),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,(R u49 Z2578 49),Z3830⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4451,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1169,(R Z6008 u116 116),Z1169,Z1169⟩,⟨(R u39 Z2003 39),(R Z7540 u116 116),(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R Z3020 u60 60)⟩,⟨⟨(R u16 Z368 16),Z4836,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1358,(R Z6460 u88 88),Z1358,Z1358⟩,Z2249,Z3325⟩,⟨⟨Z574,Z5028,Z574,Z574⟩,⟨(R u93 Z1493 93),Z6799,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 (R u79 Z2424 79) 109),Z3671⟩,⟨⟨(R Z983 u84 84),Z5606,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u100 Z1752 100),Z7085,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u113 Z2719 113),Z3877⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4546,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1204,Z6120,Z1204,Z1204⟩,⟨(R u45 Z2084 45),(R Z7575 u88 88),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3088 124)⟩,⟨⟨(R u65 Z434 65),Z4884,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z6535,Z1392,Z1392⟩,(R u124 Z2284 124),Z3456⟩,⟨⟨Z611,Z5449,Z611,Z611⟩,⟨(R u93 Z1528 93),(R Z6826 u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R (R Z2487 u80 80) u128 128),Z3715⟩,⟨⟨(R u20 Z1001 20),Z5678,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R u100 Z1853 100),(R Z7209 u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R u120 Z2774 120),Z4006⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23934 ok23934)
