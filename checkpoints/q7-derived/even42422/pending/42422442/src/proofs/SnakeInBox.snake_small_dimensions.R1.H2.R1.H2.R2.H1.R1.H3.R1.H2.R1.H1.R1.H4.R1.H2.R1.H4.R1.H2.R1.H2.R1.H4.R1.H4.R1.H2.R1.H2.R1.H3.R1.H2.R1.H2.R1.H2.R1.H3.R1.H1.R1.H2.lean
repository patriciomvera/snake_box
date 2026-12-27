import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s25376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135014319085289502) (lf 57349) (lf 57349)) (node (lf 8929043885775664726162) (lf 123156577386536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1744981) (lf 16845946950) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 891820484265033796) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1140957189) (lf 13423370312) (lf 1140957189) (lf 1140957189)) (node (lf 4362575925) (lf 8265060175009817395246) (lf 4362575925) (lf 4362575925)) (node (lf 794717) (lf 1130537662458789992) (lf 794717) (lf 794717)) (lf 141304359002305)) (node (node (lf 1302559) (lf 900818886352863248) (lf 1302559) (lf 1302559)) (node (lf 125907840344261) (lf 7896125303430559924288) (lf 125907840344261) (lf 125907840344261)) (node (lf 1876069) (lf 114358605185036) (lf 1876069) (lf 1876069)) (lf 3178809)) (node (node (lf 10920724715757726105608) (lf 7822284265248361283614) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1679437) (lf 138001863180296) (lf 1679437) (lf 1679437)) (node (lf 68726792429645) (lf 135250937036836) (lf 68726792429645) (lf 68726792429645)) (lf 3244399))) (node (node (node (lf 1597579) (lf 878297596391964716) (lf 1597579) (lf 1597579)) (node (lf 134153036538020) (lf 9297969755648862617644) (lf 134153036538020) (lf 134153036538020)) (node (lf 1761367) (lf 2097403) (lf 1761367) (lf 1761367)) (node (lf 65428660084791) (lf 8707800060372300988486) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 3154255887) (lf 14362001475) (lf 3154255887) (lf 3154255887)) (node (lf 1135012671898681516) (lf 100067638165556) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 8523620447) (lf 458760) (lf 8523620447) (lf 8523620447)) (lf 3416479)) (node (node (lf 1368227) (lf 954873077803057168) (lf 1368227) (lf 1368227)) (node (lf 98531217821732469624815622) (lf 139650862661696) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15906676901) (lf 91268994875406) (lf 15906676901) (lf 15906676901)) (lf 3195205)) (node (node (lf 15771984011) (lf 117658348077086) (lf 15771984011) (lf 15771984011)) (node (lf 114912724033677) (lf 891797947766325260) (lf 114912724033677) (lf 114912724033677)) (node (lf 130307497500845) (lf 8707908129171172032550) (lf 130307497500845) (lf 130307497500845)) (lf 3473789))) (node (node (node (lf 107763146522757) (lf 11678277678) (lf 107763146522757) (lf 107763146522757)) (node (lf 35737953558581) (lf 9371846803936382615596) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106603593) (lf 1130531062973005892) (lf 48934106603593) (lf 48934106603593)) (lf 1112522164304265398)) (node (node (lf 1225023080250851340) (lf 1144052856904466556) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 12819292335) (lf 9371909858729212428340) (lf 12819292335) (lf 12819292335)) (node (lf 12986944728738600517712) (lf 1098986069003108360) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3277077)) (node (node (lf 8412526040113757855906) (lf 6346436652957855711262) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 57730333745223) (lf 116561923440716) (lf 57730333745223) (lf 57730333745223)) (node (lf 15638257831) (lf 17181032462) (lf 15638257831) (lf 15638257831)) (lf 3293523)) (node (node (lf 1062952877763674276) (lf 7379481348182792060968) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 7449698319) (lf 137999849668628) (lf 7449698319) (lf 7449698319)) (node (lf 140203773452463) (lf 130855037943876) (lf 140203773452463) (lf 140203773452463)) (lf 107214463729680))) (node (node (node (lf 79791760605864921497911300) (lf 954868679756505152) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1548467) (lf 7084360467899201519662) (lf 1548467) (lf 1548467)) (node (lf 2056413) (lf 114357464399952) (lf 2056413) (lf 2056413)) (lf 9445872513900345131228)) (node (node (lf 1499271) (lf 1144006672784883728) (lf 1499271) (lf 1499271)) (node (lf 140750441922748) (lf 112162400469046) (lf 140750441922748) (lf 140750441922748)) (node (lf 1892581) (lf 1062977062656868360) (lf 1892581) (lf 1892581)) (lf 3162407)) (node (node (lf 6715398561535624495238) (lf 7084333437505344225310) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 128106595147973) (lf 123159664394326) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 15972810772) (lf 15638257865) (lf 15638257865)) (lf 3473761)) (node (node (lf 131403384938639) (lf 7822320299542938452008) (lf 131403384938639) (lf 131403384938639)) (node (lf 123709085556937) (lf 137999715860516) (lf 123709085556937) (lf 123709085556937)) (node (lf 140753462165712) (lf 17181573200) (lf 140753462165712) (lf 140753462165712)) (lf 139646432993296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 783718705078321192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325255864357) (lf 139649252048936) (lf 64325255864357) (lf 64325255864357)) (node (lf 48933972254741) (lf 2056280) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664461493) (lf 8707800059272789360708) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 5167489029) (lf 13691543628) (lf 5167489029) (lf 5167489029)) (node (lf 4094074925) (lf 8265096203806836424750) (lf 4094074925) (lf 4094074925)) (node (lf 8389369933) (lf 76969572139016) (lf 8389369933) (lf 8389369933)) (lf 17249050849)) (node (node (lf 1288081174635470862) (lf 1144013269854748688) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 125908377247941) (lf 9371864829330008408128) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258149) (lf 17181016076) (lf 7047258149) (lf 7047258149)) (lf 3391803)) (node (node (lf 127554691580068) (lf 9298023791147809767454) (lf 127554691580068) (lf 127554691580068)) (node (lf 44535388872717) (lf 10402594824) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484331) (lf 1153030367264423972) (lf 16980484331) (lf 16980484331)) (lf 3277173))) (node (node (node (lf 872488965) (lf 900827139401121836) (lf 872488965) (lf 872488965)) (node (lf 65424767508519) (lf 9371765739143089799212) (lf 65424767508519) (lf 65424767508519)) (node (lf 103367511432038939215151174) (lf 138004279394360) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 65427854778423) (lf 140750776631366) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 783713206178758790) (lf 15033172035) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4362592287) (lf 9298023803242437673012) (lf 4362592287) (lf 4362592287)) (node (lf 6376054815) (lf 720904) (lf 6376054815) (lf 6376054815)) (lf 3547567)) (node (node (lf 29140078370853) (lf 1144024264971190288) (lf 29140078370853) (lf 29140078370853)) (node (lf 963880284776317062) (lf 9298077857433082495048) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1892455) (lf 747675609374965774) (lf 1892455) (lf 1892455)) (lf 3342661)) (node (node (lf 59926403915789) (lf 9298167906335885885470) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 137998105247756) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735147) (lf 13959299128) (lf 8523735147) (lf 8523735147)) (lf 3383707))) (node (node (node (lf 4764803079) (lf 1008905283517022260) (lf 4764803079) (lf 4764803079)) (node (lf 1405154423445291048) (lf 112161729380396) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1549287205854937160) (lf 140750642962500) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 1040507)) (node (node (lf 1466515) (lf 10603446288) (lf 1466515) (lf 1466515)) (node (lf 17114325167) (lf 139650057355316) (lf 17114325167) (lf 17114325167)) (node (lf 1585320401457315920) (lf 1044943972181000200) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473693)) (node (node (lf 1368103) (lf 8264898036627138740254) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 123158993305676) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577781959) (lf 891790797451083790) (lf 16577781959) (lf 16577781959)) (lf 3178841)) (node (node (lf 1062952877763625100) (lf 7379508369780556333096) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322920488879407054862) (lf 138001997414420) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 16040960209) (lf 13288276038) (lf 16040960209) (lf 16040960209)) (lf 109964249595920))) (node (node (node (lf 2885787659) (lf 1008913531800387648) (lf 2885787659) (lf 2885787659)) (node (lf 1564851) (lf 7379517380278345973806) (lf 1564851) (lf 1564851)) (node (lf 2056415) (lf 1130533262801600592) (lf 2056415) (lf 2056415)) (lf 9335178535360133824700)) (node (node (lf 14429905043) (lf 900814488306286608) (lf 14429905043) (lf 14429905043)) (node (lf 614467) (lf 9298113876334496874550) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 1099008059235991560) (lf 1876131) (lf 1876131)) (lf 3375405)) (node (node (lf 8486322024707295297670) (lf 95668115193886) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 114362699792580) (lf 139653010145376) (lf 114362699792580) (lf 114362699792580)) (node (lf 128108474212521) (lf 91270471270436) (lf 128108474212521) (lf 128108474212521)) (lf 3162467)) (node (node (lf 1071961176664260750) (lf 9371846801737359360040) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 123159329734856) (lf 16845684774) (lf 123159329734856) (lf 123159329734856)) (node (lf 16577896691) (lf 16375513176) (lf 16577896691) (lf 16577896691)) (lf 878296495940796446)))) (node (node (node (node (lf 1335429) (lf 900812295390167080) (lf 1335429) (lf 1335429)) (node (lf 93091568025198314593337364) (lf 95669054717996) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 134704470319301) (lf 16846258284) (lf 134704470319301) (lf 134704470319301)) (node (lf 1135041812513980596) (lf 1062957271447437380) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 94567463469188) (lf 1144026468625399884) (lf 94567463469188) (lf 94567463469188)) (node (lf 8389107757) (lf 123156980039726) (lf 8389107757) (lf 8389107757)) (node (lf 15101305037) (lf 1062927584632881160) (lf 15101305037) (lf 15101305037)) (lf 3162371)) (node (node (lf 1843359) (lf 1144014369366392848) (lf 1843359) (lf 1843359)) (node (lf 8412634141899923931268) (lf 9298113881832055013440) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 936825694213242892) (lf 7852564549) (lf 7852564549)) (lf 3375425)) (node (node (lf 1400875) (lf 7896125284738862252062) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 138004279394312) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130307900154029) (lf 107763280150566) (lf 130307900154029) (lf 130307900154029)) (lf 3252619))) (node (node (node (lf 1409392645) (lf 11544059948) (lf 1409392645) (lf 1409392645)) (node (lf 11437512781245968695334) (lf 7896071249239915102252) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 14430134471) (lf 135248185573432) (lf 14430134471) (lf 14430134471)) (node (lf 140204310421687) (lf 1062963868517204048) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 95668115988614) (lf 1144037461594194016) (lf 95668115988614) (lf 95668115988614)) (node (lf 8523341879) (lf 109963242962996) (lf 8523341879) (lf 8523341879)) (node (lf 15101321431) (lf 2097160) (lf 15101321431) (lf 15101321431)) (lf 3260681)) (node (node (lf 95119098552453) (lf 1144026463994478608) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646665) (lf 117661166649416) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 107761669537806) (lf 7047274535) (lf 7047274535)) (lf 3342663)) (node (node (lf 11068532865973856059404) (lf 9372080983420424912926) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 8707854109071898132620) (lf 140747891376140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735087) (lf 15972810808) (lf 8523735087) (lf 8523735087)) (lf 3539327))) (node (node (node (lf 13355835527) (lf 1144013269854871604) (lf 13355835527) (lf 13355835527)) (node (lf 1007677) (lf 117659287601196) (lf 1007677) (lf 1007677)) (node (lf 761931) (lf 108862053744710) (lf 761931) (lf 761931)) (lf 2056427)) (node (node (lf 5704687637) (lf 819747494782369808) (lf 5704687637) (lf 5704687637)) (node (lf 1441187619047702584) (lf 8265006136212335362102) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821471) (lf 1044949469739221000) (lf 17248821471) (lf 17248821471)) (lf 3408159)) (node (node (lf 88859811084653856798556166) (lf 7084324430306089467934) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 139651667968076) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 11006148628) (lf 1908841) (lf 1908841)) (lf 3342681)) (node (node (lf 11142112669538808283150) (lf 7379517376979811090472) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 6510223437) (lf 138004682096660) (lf 6510223437) (lf 6510223437)) (node (lf 17248919785) (lf 135253218738246) (lf 17248919785) (lf 17248919785)) (lf 116561319460880))) (node (node (node (lf 11476787339) (lf 13087801408) (lf 11476787339) (lf 11476787339)) (node (lf 1466539) (lf 7527136368864564609070) (lf 1466539) (lf 1466539)) (node (lf 1728667) (lf 138004279394392) (lf 1728667) (lf 1728667)) (lf 141304358953199)) (node (node (lf 1302683) (lf 1144008871808172048) (lf 1302683) (lf 1302683)) (node (lf 1663171) (lf 138550679928886) (lf 1663171) (lf 1663171)) (node (lf 1892515) (lf 1152999579327774732) (lf 1892515) (lf 1892515)) (lf 3408175)) (node (node (lf 57727112241189) (lf 8264952079822667284510) (lf 57727112241189) (lf 57727112241189)) (node (lf 1663051) (lf 16844488712) (lf 1663051) (lf 1663051)) (node (lf 7315742763) (lf 107763145932836) (lf 7315742763) (lf 7315742763)) (lf 3211625)) (node (node (lf 3691421747) (lf 9298077839840896450600) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 1130517866820010022) (lf 5839151123) (lf 5839151123)) (node (lf 16577880243) (lf 135255768875116) (lf 16577880243) (lf 16577880243)) (lf 864780749256523806)))) (node (node (node (node (lf 1335431) (lf 11275624488) (lf 1335431) (lf 1335431)) (node (lf 1098981675319574692) (lf 7379508371979579588652) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134155184283858) (lf 16846323828) (lf 134155184283858) (lf 134155184283858)) (node (lf 1135041811574325428) (lf 1153049061109858372) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 112161729912964) (lf 14228676692) (lf 112161729912964) (lf 112161729912964)) (node (lf 16980123837) (lf 139649654702126) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 1098968476816801800) (lf 16980353229) (lf 16980353229)) (lf 3285391)) (node (node (lf 319523) (lf 12885426192) (lf 319523) (lf 319523)) (node (lf 5839069255) (lf 123158187999296) (lf 5839069255) (lf 5839069255)) (node (lf 15638241477) (lf 747675606019375118) (lf 15638241477) (lf 15638241477)) (lf 3506497)) (node (node (lf 11611234443) (lf 9371864810638310735902) (lf 11611234443) (lf 11611234443)) (node (lf 112713566560397) (lf 138005219033096) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980484301) (lf 127554489745446) (lf 16980484301) (lf 16980484301)) (lf 3375485))) (node (node (node (lf 4630814725) (lf 1144021519279570988) (lf 4630814725) (lf 4630814725)) (node (lf 12819292327) (lf 7822320301741961707564) (lf 12819292327) (lf 12819292327)) (node (lf 16577716439) (lf 936856485035114564) (lf 16577716439) (lf 16577716439)) (node (lf 140204310192311) (lf 1062977062656868440) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 44531361898505) (lf 16913031292) (lf 44531361898505) (lf 44531361898505)) (node (lf 12953575607) (lf 112162266251316) (lf 12953575607) (lf 12953575607)) (node (lf 14967038111) (lf 936856480001851400) (lf 14967038111) (lf 14967038111)) (lf 3408145)) (node (node (lf 99517413499013) (lf 15033171984) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 9371954905720602493000) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 127552879132686) (lf 6912794663) (lf 6912794663)) (lf 3359055)) (node (node (lf 130304812884133) (lf 7379472340983537303592) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747527) (lf 16845488142) (lf 7449747527) (lf 7449747527)) (node (lf 17114718439) (lf 114362363281476) (lf 17114718439) (lf 17114718439)) (lf 107213926793232))) (node (node (node (lf 22541129293831) (lf 13087719478) (lf 22541129293831) (lf 22541129293831)) (node (lf 417835) (lf 9371954890327439704108) (lf 417835) (lf 417835)) (node (lf 12765696389844770111562) (lf 1130538759688732742) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 14020088513050138345532)) (node (node (lf 1761427) (lf 954855485616750608) (lf 1761427) (lf 1761427)) (node (lf 175926223028280) (lf 8265042165009354391606) (lf 175926223028280) (lf 175926223028280)) (node (lf 1153045214564942032) (lf 127550328864776) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178789)) (node (node (lf 127005338443943) (lf 8264916051025648255006) (lf 127005338443943) (lf 127005338443943)) (node (lf 57730333745161) (lf 9298167936022699835476) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282128667113555558440) (lf 13288128532) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539291)) (node (node (lf 96218744414351) (lf 8265006128515753967656) (lf 96218744414351) (lf 96218744414351)) (node (lf 6510223377) (lf 16845668388) (lf 6510223377) (lf 6510223377)) (node (lf 1153052362330144976) (lf 129756331606096) (lf 1153052362330144976) (lf 1153052362330144976)) (lf 548880))) (node (node (node (lf 1155085) (lf 1144019869408149568) (lf 1155085) (lf 1155085)) (node (lf 2056363) (lf 9298023799943902789678) (lf 2056363) (lf 2056363)) (node (lf 1810525) (lf 138005219033176) (lf 1810525) (lf 1810525)) (lf 9445881521099197104318)) (node (node (lf 156136825323532) (lf 11677319184) (lf 156136825323532) (lf 156136825323532)) (node (lf 97926681079912863791333380) (lf 8265042170506912530496) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 1153011673955860492) (lf 1990851) (lf 1990851)) (lf 3424565)) (node (node (lf 31338833158153) (lf 9297978755151535980574) (lf 31338833158153) (lf 31338833158153)) (node (lf 15772262603) (lf 1269768) (lf 15772262603) (lf 15772262603)) (node (lf 9224444023324234301610) (lf 127554355527716) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3195245)) (node (node (lf 16308936883) (lf 116559507521576) (lf 16308936883) (lf 16308936883)) (node (lf 14295916691) (lf 2056248) (lf 14295916691) (lf 14295916691)) (node (lf 68727329415253) (lf 1062957271447273528) (lf 68727329415253) (lf 68727329415253)) (lf 1008913529518686238))))) (node (node (node (node (node (lf 155655) (lf 1144021518340046878) (lf 155655) (lf 155655)) (node (lf 1482805) (lf 9298167911833444024360) (lf 1482805) (lf 1482805)) (node (lf 46734814781461) (lf 13959913552) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104664576181) (lf 1153030369411907652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3020038157) (lf 1135017070347386952) (lf 3020038157) (lf 3020038157)) (node (lf 4362575917) (lf 112161863598126) (lf 4362575917) (lf 4362575917)) (node (lf 6241820749) (lf 1130537662727225452) (lf 6241820749) (lf 6241820749)) (lf 17249067233)) (node (node (lf 157234323775502) (lf 918833285130780688) (lf 157234323775502) (lf 157234323775502)) (node (lf 112713432342661) (lf 8265060184905422045248) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315726437) (lf 9395961868) (lf 7315726437) (lf 7315726437)) (lf 3211577)) (node (node (lf 128104447402149) (lf 7896071241543333707806) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 138001997414408) (lf 59928551710789) (lf 59928551710789)) (node (lf 68726792233005) (lf 17181212708) (lf 68726792233005) (lf 68726792233005)) (lf 3285391))) (node (node (node (lf 1597587) (lf 810742501865848876) (lf 1597587) (lf 1597587)) (node (lf 1499191) (lf 9371756731943835041836) (lf 1499191) (lf 1499191)) (node (lf 65426915254355) (lf 138001863180344) (lf 65426915254355) (lf 65426915254355)) (node (lf 69826975162455) (lf 1153035867104346182) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 3154370575) (lf 14362894422) (lf 3154370575) (lf 3154370575)) (node (lf 1564735) (lf 7896071253637961613364) (lf 1564735) (lf 1564735)) (node (lf 6510338079) (lf 13153894408) (lf 6510338079) (lf 6510338079)) (lf 3449251)) (node (node (lf 1400995) (lf 1008916274136809488) (lf 1400995) (lf 1400995)) (node (lf 127008023060679) (lf 9372081002112122585152) (lf 127008023060679) (lf 127008023060679)) (node (lf 16443547845) (lf 7231871352502177021966) (lf 16443547845) (lf 16443547845)) (lf 3227973)) (node (node (lf 8633859947400709554314) (lf 9298122870339612098590) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306155323533) (lf 936833944040112140) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127393965) (lf 9003056034351061729318) (lf 139104127393965) (lf 139104127393965)) (lf 3506557))) (node (node (node (lf 1105927) (lf 13087653934) (lf 1105927) (lf 1105927)) (node (lf 31339772813353) (lf 7822338316140471222316) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332287348809) (lf 1130533261996294212) (lf 53332287348809) (lf 53332287348809)) (lf 1144050110474928310)) (node (node (lf 1225023080250851336) (lf 774706000279355408) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 12819292319) (lf 123157382692916) (lf 12819292319) (lf 12819292319)) (node (lf 12986944728738600517712) (lf 140750642249736) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375389)) (node (node (lf 8412490009117514285188) (lf 6715371534432717832222) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166964745) (lf 9298113888429124780108) (lf 48933166964745) (lf 48933166964745)) (node (lf 16577847527) (lf 936826793187803150) (lf 16577847527) (lf 16577847527)) (lf 3391829)) (node (node (lf 1062944631225090188) (lf 8264925063722461151272) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449665551) (lf 1269780) (lf 7449665551) (lf 7449665551)) (node (lf 1144045712696983726) (lf 135253084520516) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 105564055535632))) (node (node (node (lf 9740205152082650513412) (lf 963875879145463872) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1548459) (lf 8264952088618760306734) (lf 1548459) (lf 1548459)) (node (lf 1810587) (lf 138002668650576) (lf 1810587) (lf 1810587)) (lf 9445872513900345131196)) (node (node (lf 1761415) (lf 783720896249823248) (lf 1761415) (lf 1761415)) (node (lf 1597507) (lf 9371864823832450269238) (lf 1597507) (lf 1597507)) (node (lf 1925349) (lf 1099005860212703240) (lf 1925349) (lf 1925349)) (lf 3309863)) (node (node (lf 8486322024707362447522) (lf 7379481342685233922078) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128107132035271) (lf 138552827412566) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257833) (lf 16509747220) (lf 15638257833) (lf 15638257833)) (lf 3490145)) (node (node (lf 855780147877691534) (lf 7896107275837910876200) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027432137) (lf 1130537657895387172) (lf 14027432137) (lf 14027432137)) (node (lf 140753327947984) (lf 15570108504) (lf 140753327947984) (lf 140753327947984)) (lf 139651063988240)))) (node (node (node (node (lf 1106053) (lf 878297596123529256) (lf 1106053) (lf 1106053)) (node (lf 64325255864341) (lf 9372080988917983051816) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327403610133) (lf 15570526312) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664330421) (lf 9002947964452679057476) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5167751181) (lf 13690830915) (lf 5167751181) (lf 5167751181)) (node (lf 499765) (lf 116559910174766) (lf 499765) (lf 499765)) (node (lf 761933) (lf 738668406630367240) (lf 761933) (lf 761933)) (lf 17249050817)) (node (node (lf 1302671) (lf 864791188308672528) (lf 1302671) (lf 1302671)) (node (lf 117111747289221) (lf 7896161332227578953792) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 882782497342423052) (lf 7852630117) (lf 7852630117)) (lf 3506491)) (node (node (lf 127554691580068) (lf 9371810767442782191646) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162573) (lf 8255111176) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726093) (lf 8707908128071660404772) (lf 15906726093) (lf 15906726093)) (lf 3309941))) (node (node (node (lf 1409359877) (lf 918828892922937388) (lf 1409359877) (lf 1409359877)) (node (lf 11437260579666835947558) (lf 7379562415175108132908) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 12617996333166656897094) (lf 138004547862584) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 13798732086116386390102) (lf 1153049061244076102) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 86871016292486) (lf 15033983072) (lf 86871016292486) (lf 86871016292486)) (node (lf 8523358271) (lf 9371810779537410097204) (lf 8523358271) (lf 8523358271)) (node (lf 1040479) (lf 15570108424) (lf 1040479) (lf 1040479)) (lf 3383707)) (node (node (lf 88255274378863047984037892) (lf 1008918473160097808) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 116561655005256) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449944167) (lf 8560036925811680657422) (lf 7449944167) (lf 7449944167)) (lf 3162439)) (node (node (lf 11068316684945203691532) (lf 9371954882630858309662) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8707854109071898132676) (lf 1044920335097200652) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324271) (lf 720952) (lf 69826438324271) (lf 69826438324271)) (lf 3408255))) (node (node (node (lf 4765048839) (lf 1008913530995081268) (lf 4765048839) (lf 4765048839)) (node (lf 1405158271937331240) (lf 9371864818334892130348) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1549291054346977352) (lf 140754334285892) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 2072827)) (node (node (lf 3556941843) (lf 1134993975837704208) (lf 3556941843) (lf 3556941843)) (node (lf 17114325151) (lf 9372080995515052818484) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401323098192) (lf 1062958370958917640) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3490077)) (node (node (lf 30239724216359) (lf 92369580261406) (lf 30239724216359) (lf 30239724216359)) (node (lf 44535120437257) (lf 9298167931624653324364) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 8560181040999756775438) (lf 16577781927) (lf 16577781927)) (lf 3211609)) (node (node (lf 1433647) (lf 8264952085320225423400) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407022094) (lf 138002668584980) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 17248936169) (lf 127556637229126) (lf 17248936169) (lf 17248936169)) (lf 112155286855696))) (node (node (node (lf 9597722763) (lf 12885426211) (lf 9597722763) (lf 9597722763)) (node (lf 1564843) (lf 8264961095818015064110) (lf 1564843) (lf 1564843)) (node (lf 1826971) (lf 1130537660848177232) (lf 1826971) (lf 1826971)) (lf 2089087)) (node (node (lf 12282224775) (lf 918828887084204048) (lf 12282224775) (lf 12282224775)) (node (lf 680003) (lf 117659958689846) (lf 680003) (lf 680003)) (node (lf 1925351) (lf 140753326931976) (lf 1925351) (lf 1925351)) (lf 3391789)) (node (node (lf 1384489) (lf 9297942726354516951070) (lf 1384489) (lf 1384489)) (node (lf 127556839325892) (lf 9372081019704308629600) (lf 127556839325892) (lf 127556839325892)) (node (lf 15638012073) (lf 8707610890496253411364) (lf 15638012073) (lf 15638012073)) (lf 3228003)) (node (node (lf 1071961176664227982) (lf 7822338313941447966760) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1728595) (lf 137999849816102) (lf 1728595) (lf 1728595)) (node (lf 16443662547) (lf 2097240) (lf 16443662547) (lf 16443662547)) (lf 783715955963707422)))) (node (node (node (node (lf 1597573) (lf 918826693899681832) (lf 1597573) (lf 1597573)) (node (lf 134702322573477) (lf 9297942734051098345516) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206597) (lf 15973179502) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135041812513849524) (lf 1098986069003272260) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 112159649513604) (lf 1008922877850550356) (lf 112159649513604) (lf 112159649513604)) (node (lf 1024061) (lf 9298167915131978907694) (lf 1024061) (lf 1024061)) (node (lf 16980386013) (lf 129749619998728) (lf 16980386013) (lf 16980386013)) (lf 3187075)) (node (node (lf 1843393) (lf 900825483422728208) (lf 1843393) (lf 1843393)) (node (lf 8412670170696942895236) (lf 9371900858127027437632) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 8707800028486463782924) (lf 7852564517) (lf 7852564517)) (lf 3408193)) (node (node (lf 3154485291) (lf 8265060166213724373022) (lf 3154485291) (lf 3154485291)) (node (lf 114912724082885) (lf 138004547862536) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484325) (lf 108862791794726) (lf 16980484325) (lf 16980484325)) (lf 3449251))) (node (node (node (lf 2483134469) (lf 13087637548) (lf 2483134469) (lf 2483134469)) (node (lf 12282388647) (lf 8265006130714777223212) (lf 12282388647) (lf 12282388647)) (node (lf 16577650899) (lf 138005219033144) (lf 16577650899) (lf 16577650899)) (node (lf 135805995245751) (lf 1098992666073038928) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 783713206178758790) (lf 1144037463741677664) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 4228243487) (lf 9298059832039456702516) (lf 4228243487) (lf 4228243487)) (node (lf 17114603743) (lf 114354578456584) (lf 17114603743) (lf 17114603743)) (lf 3293449)) (node (node (lf 125905692598437) (lf 14227767312) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453701) (lf 9298122893429356281928) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 108861181181966) (lf 7986864231) (lf 7986864231)) (lf 3457353)) (node (node (lf 11068532865973856010252) (lf 6641602578033813061672) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 8707854107422429315212) (lf 747682759824424974) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13503584176538450182190) (lf 16375513144) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 107214463729699))) (node (node (node (lf 1368199) (lf 1008906383028650038) (lf 1368199) (lf 1368199)) (node (lf 516147) (lf 9371909854331165917228) (lf 516147) (lf 516147)) (node (lf 1007709) (lf 138001997561926) (lf 1007709) (lf 1007709)) (lf 2072701)) (node (node (lf 10182981059645083369476) (lf 864783491727163408) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1441187619047702584) (lf 105565330604086) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15101305041) (lf 1062963868517138440) (lf 15101305041) (lf 15101305041)) (lf 3473695)) (node (node (lf 88859811120682653817520134) (lf 7379472335485979164702) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333810761) (lf 9372081008709192351820) (lf 57730333810761) (lf 57730333810761)) (node (lf 57731139051561) (lf 11140382740) (lf 57731139051561) (lf 57731139051561)) (lf 3359067)) (node (node (lf 11142328842320922066958) (lf 8264961092519480180776) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5436448785) (lf 138005084798996) (lf 5436448785) (lf 5436448785)) (node (lf 15906709713) (lf 17181491270) (lf 15906709713) (lf 15906709713)) (lf 123158389325840))) (node (node (node (lf 13624270987) (lf 1135012670153392192) (lf 13624270987) (lf 13624270987)) (node (lf 1466523) (lf 7896071250339426730030) (lf 1466523) (lf 1466523)) (node (lf 2056395) (lf 138004547862616) (lf 2056395) (lf 2056395)) (lf 9445881521099734106334)) (node (node (lf 1269907) (lf 864786790262095888) (lf 1269907) (lf 1269907)) (node (lf 1728707) (lf 139650191573046) (lf 1728707) (lf 1728707)) (node (lf 1990891) (lf 9395404812) (lf 1990891) (lf 1990891)) (lf 3457327)) (node (node (lf 31338833174537) (lf 98966650126366) (lf 31338833174537) (lf 31338833174537)) (node (lf 630859) (lf 137999715434504) (lf 630859) (lf 630859)) (node (lf 16040960235) (lf 108862657576996) (lf 16040960235) (lf 16040960235)) (lf 3260777)) (node (node (lf 7717969971) (lf 9371864816135868874792) (lf 7717969971) (lf 7717969971)) (node (lf 102158438002440724053245970) (lf 137999850078246) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16309182643) (lf 17181802604) (lf 16309182643) (lf 16309182643)) (lf 900827138461597726)))) (node (node (node (node (lf 1597575) (lf 1134999476013858856) (lf 1597575) (lf 1597575)) (node (lf 134153036538034) (lf 7896017206044386557996) (lf 134153036538034) (lf 134153036538034)) (node (lf 134154714497220) (lf 16510050422) (lf 134154714497220) (lf 134154714497220)) (node (lf 2023543) (lf 1153051260133146692) (lf 2023543) (lf 2023543))) (node (node (lf 1171471) (lf 1144030862041055299) (lf 1171471) (lf 1171471)) (node (lf 12685058221) (lf 9372080992216517935150) (lf 12685058221) (lf 12685058221)) (node (lf 1826911) (lf 11140382728) (lf 1826911) (lf 1826911)) (lf 3293443)) (node (node (lf 352291) (lf 1135012667535654928) (lf 352291) (lf 352291)) (node (lf 4899528711) (lf 9298167925027583557696) (lf 4899528711) (lf 4899528711)) (node (lf 15638241445) (lf 9529622542) (lf 15638241445) (lf 15638241445)) (lf 3522881)) (node (node (lf 15772000427) (lf 8265096195010743402526) (lf 15772000427) (lf 15772000427)) (node (lf 130305886871693) (lf 17181925384) (lf 130305886871693) (lf 130305886871693)) (node (lf 16980484269) (lf 130853024677926) (lf 16980484269) (lf 16980484269)) (lf 3391869))) (node (node (node (lf 11074117765) (lf 864786796906020910) (lf 11074117765) (lf 11074117765)) (node (lf 135802505322663) (lf 8265042159511796252716) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577650887) (lf 1130517868833275972) (lf 16577650887) (lf 16577650887)) (node (lf 1144050111280365782) (lf 140753058463832) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 44531361882121) (lf 17046986878) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953575599) (lf 9371864822732938641460) (lf 12953575599) (lf 12953575599)) (node (lf 17114587295) (lf 107758045659144) (lf 17114587295) (lf 17114587295)) (lf 3457297)) (node (node (lf 125906229502117) (lf 16912449552) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 138551887888456) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040927463) (lf 129751902421006) (lf 16040927463) (lf 16040927463)) (lf 3408207)) (node (node (lf 130303739076749) (lf 8264916056523206393896) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436399631) (lf 140747891392526) (lf 5436399631) (lf 5436399631)) (node (lf 16040911023) (lf 13154058308) (lf 16040911023) (lf 16040911023)) (lf 95668450738192))) (node (node (node (lf 40133315338247) (lf 900827140743299136) (lf 40133315338247) (lf 40133315338247)) (node (lf 1007659) (lf 138550008840236) (lf 1007659) (lf 1007659)) (node (lf 1827037) (lf 140750777180230) (lf 1827037) (lf 1827037)) (lf 114852565098911132447113276)) (node (node (lf 1302663) (lf 1008898681950502928) (lf 1302663) (lf 1302663)) (node (lf 175926223011896) (lf 109963377180726) (lf 175926223011896) (lf 175926223011896)) (node (lf 843877) (lf 129749620555784) (lf 843877) (lf 843877)) (lf 3195173)) (node (node (lf 127005875314855) (lf 94568603549726) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877828) (lf 138552693194836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282128667113555558440) (lf 13959299092) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3318163)) (node (node (lf 131403384971431) (lf 105564391079976) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 137999715598372) (lf 53331750395977) (lf 53331750395977)) (node (lf 140753462198504) (lf 130855843250256) (lf 140753462198504) (lf 140753462198504)) (lf 1597456))) (node (node (node (lf 1140957195) (lf 1144019866924638272) (lf 1140957195) (lf 1140957195)) (node (lf 2056347) (lf 7896107279136445759534) (lf 2056347) (lf 2056347)) (node (lf 6510321749) (lf 17181139032) (lf 6510321749) (lf 6510321749)) (lf 9408965512754617893054)) (node (node (lf 156136825651220) (lf 1135002771930857488) (lf 156136825651220) (lf 156136825651220)) (node (lf 97926681115941660810297348) (lf 109964048269376) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 91268860657676) (lf 1990819) (lf 1990819)) (lf 3359031)) (node (node (lf 57728185999397) (lf 9371765731446508404766) (lf 57728185999397) (lf 57728185999397)) (node (lf 13758980235) (lf 2056200) (lf 13758980235) (lf 13758980235)) (node (lf 1941613) (lf 129753378816036) (lf 1941613) (lf 1941613)) (lf 3244397)) (node (node (lf 12282388627) (lf 9298113868637915480104) (lf 12282388627) (lf 12282388627)) (node (lf 16309215443) (lf 13154607172) (lf 16309215443) (lf 16309215443)) (node (lf 68727329300565) (lf 1062963868517138488) (lf 68727329300565) (lf 68727329300565)) (lf 10603487262))))) (node (node (node (node (node (lf 286727) (lf 774711505823563816) (lf 286727) (lf 286727)) (node (lf 29140480991253) (lf 9371954888128416448552) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135158293) (lf 16846028880) (lf 64327135158293) (lf 64327135158293)) (node (lf 134706483601589) (lf 936856480538820676) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5167521805) (lf 1144024269602144328) (lf 5167521805) (lf 5167521805)) (node (lf 532541) (lf 9298077843139431333934) (lf 532541) (lf 532541)) (node (lf 8389369941) (lf 1130537662861443182) (lf 8389369941) (lf 8389369941)) (lf 17249067201)) (node (node (lf 157236471259150) (lf 12080021520) (lf 157236471259150) (lf 157236471259150)) (node (lf 125908377215173) (lf 112163071557696) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852597349) (lf 127552744914956) (lf 7852597349) (lf 7852597349)) (lf 3277113)) (node (node (lf 11342758052) (lf 8265006123018195828766) (lf 11342758052) (lf 11342758052)) (node (lf 42336231399437) (lf 114359611817992) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845590604) (lf 1107975676205924388) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3482023))) (node (node (node (lf 7158066364012550996100) (lf 819749701120606252) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 31339772796967) (lf 8264961094718503436332) (lf 31339772796967) (lf 31339772796967)) (node (lf 65426915254343) (lf 138001997414456) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975162423) (lf 1044943972181147718) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 96217938911371) (lf 1144031966183538774) (lf 96217938911371) (lf 96217938911371)) (node (lf 4362592311) (lf 8265006135112823734324) (lf 4362592311) (lf 4362592311)) (node (lf 778327) (lf 13288128520) (lf 778327) (lf 778327)) (lf 3482023)) (node (node (lf 1466531) (lf 13422362640) (lf 1466531) (lf 1466531)) (node (lf 118210990497927) (lf 7822338331533634011208) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443547813) (lf 7305658328797149446158) (lf 16443547813) (lf 16443547813)) (lf 3260741)) (node (node (lf 1417261) (lf 9371909846634584522782) (lf 1417261) (lf 1417261)) (node (lf 130306960629957) (lf 1130517865075179532) (lf 130306960629957) (lf 130306960629957)) (node (lf 9298226494919463764140) (lf 13153894456) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3539325))) (node (node (node (lf 1006706695) (lf 1135014320159031342) (lf 1006706695) (lf 1006706695)) (node (lf 35737953558569) (lf 7896125292435443646508) (lf 35737953558569) (lf 35737953558569)) (node (lf 53332287332425) (lf 1130534361507938372) (lf 53332287332425) (lf 53332287332425)) (lf 9372058511608756486326)) (node (node (lf 3422724115) (lf 810734797835190288) (lf 3422724115) (lf 3422724115)) (node (lf 17114325175) (lf 9371954894725486215220) (lf 17114325175) (lf 17114325175)) (node (lf 1585320401457348696) (lf 936857579513495560) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391773)) (node (node (lf 8412526037914533249156) (lf 7084306415907579953182) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259986953) (lf 117661435084876) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 140747018272782) (lf 16040911047) (lf 16040911047)) (lf 3359063)) (node (node (lf 1062952877763674252) (lf 95668786282536) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12322920488879407054918) (lf 16844783636) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 16040960233) (lf 17181474884) (lf 16040960233) (lf 16040960233)) (lf 105557613084688))) (node (node (node (lf 9740205152083120300038) (lf 1008911880586788928) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1548443) (lf 98967723868206) (lf 1548443) (lf 1548443)) (node (lf 1827027) (lf 1044949473161969744) (lf 1827027) (lf 1827027)) (lf 9445872513900345000124)) (node (node (lf 1761463) (lf 819749693805658128) (lf 1761463) (lf 1761463)) (node (lf 565315) (lf 8265096208204882935862) (lf 565315) (lf 565315)) (node (lf 1990885) (lf 140753058463752) (lf 1990885) (lf 1990885)) (lf 3457321)) (node (node (lf 8486285992611741450374) (lf 7895990176750040891422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035269) (lf 139652339056726) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 2097172) (lf 15638241481) (lf 15638241481)) (lf 3514795)) (node (node (lf 1071961176664260774) (lf 109962437656616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 15101206733) (lf 1130538757407031332) (lf 15101206733) (lf 15101206733)) (node (lf 7986913395) (lf 15838576728) (lf 7986913395) (lf 7986913395)) (lf 878294296917508126)))) (node (node (node (node (lf 1138821) (lf 810740302842593320) (lf 1138821) (lf 1138821)) (node (lf 64324987297813) (lf 7895990184446622285868) (lf 64324987297813) (lf 64324987297813)) (node (lf 64327135043605) (lf 16846225512) (lf 64327135043605) (lf 64327135043605)) (node (lf 134705544077493) (lf 1153035866970128452) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 112711552835723) (lf 13691805772) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389107765) (lf 117659421818926) (lf 8389107765) (lf 8389107765)) (node (lf 1024093) (lf 9529573384) (lf 1024093) (lf 1024093)) (lf 17248821441)) (node (node (lf 14966579343) (lf 918834384642424848) (lf 14966579343) (lf 14966579343)) (node (lf 8412670172896167502018) (lf 8265096213702441074752) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 936825693676175372) (lf 7315693637) (lf 7315693637)) (lf 3522875)) (node (node (lf 15570641062) (lf 109961766567966) (lf 15570641062) (lf 15570641062)) (node (lf 59928551661581) (lf 16845045768) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726061) (lf 9003056033251550101540) (lf 15906726061) (lf 15906726061)) (lf 3162487))) (node (node (node (lf 2483101701) (lf 918841537910636588) (lf 2483101701) (lf 2483101701)) (node (lf 93696104730989123407855654) (lf 7527136367765052981292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672326) (lf 138004682096696) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13798700558169410289718) (lf 1153051260267364422) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 95667109314694) (lf 1135030262339436640) (lf 95667109314694) (lf 95667109314694)) (node (lf 4228309039) (lf 7822320306140008218676) (lf 4228309039) (lf 4228309039)) (node (lf 778271) (lf 15972810760) (lf 778271) (lf 778271)) (lf 3178761)) (node (node (lf 88255274414891845003001860) (lf 13690830864) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8486466154191170060422) (lf 9298113886230101524552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986815079) (lf 8781397854696597929998) (lf 7986815079) (lf 7986815079)) (lf 3260743)) (node (node (lf 11068532865973856059428) (lf 138549069316126) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 8117504253868195217548) (lf 1130531059214909452) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735143) (lf 15570108472) (lf 8523735143) (lf 8523735143)) (lf 3473791))) (node (node (node (lf 1171591) (lf 12080021539) (lf 1171591) (lf 1171591)) (node (lf 516157) (lf 7896161321232462676012) (lf 516157) (lf 516157)) (node (lf 1549291054346960968) (lf 936857584546742342) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 2089211)) (node (node (lf 5704425491) (lf 1144001175226662928) (lf 5704425491) (lf 5704425491)) (node (lf 9371810785588483047582) (lf 7527136373262611120182) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 141302345490641) (lf 140750776483848) (lf 141302345490641) (lf 141302345490641)) (lf 3522845)) (node (node (lf 30239724199943) (lf 9371702681051725103134) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333745221) (lf 9371954907919625748556) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 8781541969884674048014) (lf 15503777959) (lf 15503777959)) (lf 3277145)) (node (node (lf 61026049810471) (lf 98967321215016) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712209) (lf 16845045780) (lf 1712209) (lf 1712209)) (node (lf 16040927441) (lf 129755660517446) (lf 16040927441) (lf 16040927441)) (lf 112163272884240))) (node (node (node (lf 11476770955) (lf 12886237248) (lf 11476770955) (lf 11476770955)) (node (lf 1564827) (lf 100067235512366) (lf 1564827) (lf 1564827)) (node (lf 1728715) (lf 140754334384208) (lf 1728715) (lf 1728715)) (lf 14093884496544902398014)) (node (node (lf 14429905031) (lf 11543085072) (lf 14429905031) (lf 14429905031)) (node (lf 1614019) (lf 123157516910646) (lf 1614019) (lf 1614019)) (node (lf 1990887) (lf 78074720927756) (lf 1990887) (lf 1990887)) (lf 3457325)) (node (node (lf 31338833174565) (lf 9371729702649489375262) (lf 31338833174565) (lf 31338833174565)) (node (lf 127557309112518) (lf 139654889193596) (lf 127557309112518) (lf 127557309112518)) (node (lf 1049465172316979368) (lf 9002758795676143108132) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3309923)) (node (node (lf 8781505959233624260750) (lf 8265060171711282511912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5839167571) (lf 1130511269750145062) (lf 5839167571) (lf 5839167571)) (node (lf 16443662515) (lf 129757942218856) (lf 16443662515) (lf 16443662515)) (lf 878297595452440606)))) (node (node (node (node (lf 1138823) (lf 954870334661230632) (lf 1138823) (lf 1138823)) (node (lf 134702859460773) (lf 9371729710346070769708) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098999269653364932) (lf 16846274670) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1103514964915290292) (lf 140750642413636) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 112161729912970) (lf 14228414548) (lf 112161729912970) (lf 112161729912970)) (node (lf 12953559221) (lf 9371954891426951331886) (lf 12953559221) (lf 12953559221)) (node (lf 14832804045) (lf 11006148616) (lf 14832804045) (lf 14832804045)) (lf 3219847)) (node (node (lf 15033958558) (lf 918839882200645648) (lf 15033958558) (lf 15033958558)) (node (lf 8412670172895966150788) (lf 117660629778496) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 1153035863212032012) (lf 6778560549) (lf 6778560549)) (lf 3440961)) (node (node (lf 90068884478223274941366282) (lf 112160789856286) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323595) (lf 138004682096648) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906676941) (lf 114360350015526) (lf 15906676941) (lf 15906676941)) (lf 3187075))) (node (node (node (lf 2483200005) (lf 1135001675037114412) (lf 2483200005) (lf 2483200005)) (node (lf 135801968418983) (lf 105564659515436) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804653068487) (lf 891820488761327684) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323415) (lf 1107999865461997648) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 9346855575561) (lf 16912769148) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341871) (lf 9371846808334429126708) (lf 8523341871) (lf 8523341871)) (node (lf 15101321375) (lf 135247849521160) (lf 15101321375) (lf 15101321375)) (lf 3326217)) (node (node (lf 99517145063557) (lf 1144030862041055248) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166964805) (lf 9371909869724328706120) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 114358739402766) (lf 7449927751) (lf 7449927751)) (lf 3391821)) (node (node (lf 95119232770189) (lf 6715389554328785485864) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898083468) (lf 1130494775464869902) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718443) (lf 2097208) (lf 17114718443) (lf 17114718443)) (lf 107212987154448))) (node (node (node (lf 1630343) (lf 1008913531129298998) (lf 1630343) (lf 1630343)) (node (lf 516139) (lf 123156845821996) (lf 516139) (lf 516139)) (node (lf 778315) (lf 1130531063107223622) (lf 778315) (lf 778315)) (lf 14020088513050675347516)) (node (node (lf 1302675) (lf 900812289282998288) (lf 1302675) (lf 1302675)) (node (lf 1441187619047702584) (lf 9298023804341949300790) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17248821469) (lf 1098992666072973320) (lf 17248821469) (lf 17248821469)) (lf 3490079)) (node (node (lf 100617059377319) (lf 7527046288075924013086) (lf 100617059377319) (lf 100617059377319)) (node (lf 48933703852041) (lf 9298122900026426048596) (lf 48933703852041) (lf 48933703852041)) (node (lf 1621353597059760200) (lf 936839987327189012) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3391835)) (node (node (lf 11142328850567594852366) (lf 100066832859176) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 6510223433) (lf 138005219033108) (lf 6510223433) (lf 6510223433)) (node (lf 17248919761) (lf 13959364688) (lf 17248919761) (lf 17248919761)) (lf 286736))) (node (node (node (lf 13624500363) (lf 1135012667535679552) (lf 13624500363) (lf 13624500363)) (node (lf 2056371) (lf 8265006131814288850990) (lf 2056371) (lf 2056371)) (node (lf 1663131) (lf 138004682096728) (lf 1663131) (lf 1663131)) (lf 9445881521099734106302)) (node (node (lf 1269899) (lf 918829986595848208) (lf 1269899) (lf 1269899)) (node (lf 1613893) (lf 9372080996614564446262) (lf 1613893) (lf 1613893)) (node (lf 1925315) (lf 90169349013516) (lf 1925315) (lf 1925315)) (lf 3522863)) (node (node (lf 57728185999399) (lf 8264961087021922041886) (lf 57728185999399) (lf 57728185999399)) (node (lf 876619) (lf 91269867290632) (lf 876619) (lf 876619)) (node (lf 15906726091) (lf 114360215797796) (lf 15906726091) (lf 15906726091)) (lf 3309929)) (node (node (lf 12282405043) (lf 7896161319033439420456) (lf 12282405043) (lf 12282405043)) (node (lf 14430150867) (lf 1130533259983028262) (lf 14430150867) (lf 14430150867)) (node (lf 9224480056519836713138) (lf 17181884534) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 918841536971112478)))) (node (node (node (node (lf 1204363) (lf 1144006675268616232) (lf 1204363) (lf 1204363)) (node (lf 134152566751396) (lf 8264952087519248678956) (lf 134152566751396) (lf 134152566751396)) (node (lf 1098999269653364932) (lf 16846340214) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 69826975260759) (lf 936857580050448454) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 25840603766799) (lf 1144030866671910996) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091061) (lf 7379517383576880857140) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 1062940778772611080) (lf 6510338135) (lf 6510338135)) (lf 3318163)) (node (node (lf 417827) (lf 1144019866924613648) (lf 417827) (lf 417827)) (node (lf 6912925767) (lf 9371954901322555981888) (lf 6912925767) (lf 6912925767)) (node (lf 16443613413) (lf 891790796242714638) (lf 16443613413) (lf 16443613413)) (lf 3547567)) (node (node (lf 11745452171) (lf 116558836432926) (lf 11745452171) (lf 11745452171)) (node (lf 121510062301381) (lf 10403020812) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906480301) (lf 17181229094) (lf 15906480301) (lf 15906480301)) (lf 3416479))) (node (node (node (lf 13221601413) (lf 1008901984982138926) (lf 13221601413) (lf 13221601413)) (node (lf 16577388711) (lf 109962706092076) (lf 16577388711) (lf 16577388711)) (node (lf 1108007568553951430) (lf 107762542116932) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1144050111280365750) (lf 140753326932056) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1224988445433233416) (lf 17046683715) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 12953575583) (lf 116560312827956) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 1044942872669356040) (lf 1843297) (lf 1843297)) (lf 3522833)) (node (node (lf 125906229436549) (lf 17046683664) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 139651399532616) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577798375) (lf 134149948997646) (lf 16577798375) (lf 16577798375)) (lf 3457359)) (node (node (lf 130304812884109) (lf 94569274638376) (lf 130304812884109) (lf 130304812884109)) (node (lf 7449747471) (lf 140754333843470) (lf 7449747471) (lf 7449747471)) (node (lf 17114718383) (lf 127556503011396) (lf 17114718383) (lf 17114718383)) (lf 95662008287248))) (node (node (node (lf 40134926016521) (lf 918839882200670272) (lf 40134926016521) (lf 40134926016521)) (node (lf 11585104751533025017898) (lf 139649520484396) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 1810643) (lf 140754334302278) (lf 1810643) (lf 1810643)) (lf 141304224719085)) (node (node (lf 1499295) (lf 11274616848) (lf 1499295) (lf 1499295)) (node (lf 17248559295) (lf 9371846809433940754486) (lf 17248559295) (lf 17248559295)) (node (lf 942181) (lf 134148203937800) (lf 942181) (lf 942181)) (lf 3260709)) (node (node (lf 100617059360903) (lf 9297933719155262193694) (lf 100617059360903) (lf 100617059360903)) (node (lf 99135164195684672269221896) (lf 139652204838996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1621353597059530792) (lf 15570108436) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3375457)) (node (node (lf 105015105872015) (lf 9298023796645367906344) (lf 105015105872015) (lf 105015105872015)) (node (lf 53331750395921) (lf 891802896575283236) (lf 53331750395921) (lf 53331750395921)) (node (lf 130857723298000) (lf 134154378182736) (lf 130857723298000) (lf 130857723298000)) (lf 138546787147792))) (node (node (node (lf 3020005387) (lf 954873085252239432) (lf 3020005387) (lf 3020005387)) (node (lf 9224227824150015983770) (lf 109962840309806) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321741) (lf 17181925464) (lf 6510321741) (lf 6510321741)) (lf 17249067261)) (node (node (lf 156136825651212) (lf 1144009971319816208) (lf 156136825651212) (lf 156136825651212)) (node (lf 97926681115943859833552900) (lf 9298059838636526469184) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1597603) (lf 9395699724) (lf 1597603) (lf 1597603)) (lf 3424567)) (node (node (lf 57727112224777) (lf 7379562407478526738462) (lf 57727112224777) (lf 57727112224777)) (node (lf 15772246155) (lf 10402332680) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478797) (lf 130852890460196) (lf 68726792478797) (lf 68726792478797)) (lf 3342701)) (node (node (lf 16308953267) (lf 8265105207707556298792) (lf 16308953267) (lf 16308953267)) (node (lf 14430134419) (lf 16845930564) (lf 14430134419) (lf 14430134419)) (node (lf 68727329169461) (lf 17180590136) (lf 68727329169461) (lf 68727329169461)) (lf 10940039198))))) (node (node (node (node (node (lf 548871) (lf 878296496611885096) (lf 548871) (lf 548871)) (node (lf 31339638464533) (lf 138549740404776) (lf 31339638464533) (lf 31339638464533)) (node (lf 64327403610181) (lf 1269848) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104664461525) (lf 8560226106682844512324) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 42334217707533) (lf 954875284275494988) (lf 42334217707533) (lf 42334217707533)) (node (lf 8389140541) (lf 9371864819434403758126) (lf 8389140541) (lf 8389140541)) (node (lf 761941) (lf 9395339272) (lf 761941) (lf 761941)) (lf 141304358772929)) (node (node (lf 157236471513119) (lf 1135006070465789968) (lf 157236471513119) (lf 157236471513119)) (node (lf 117111478853765) (lf 9298077853035035983936) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258181) (lf 134149814779916) (lf 7047258181) (lf 7047258181)) (lf 3359035)) (node (node (lf 127554691580068) (lf 105563719991326) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162629) (lf 138002668584968) (lf 59928820162629) (lf 59928820162629)) (node (lf 13429720636300764741676) (lf 140748494667812) (lf 13429720636300764741676) (lf 13429720636300764741676)) (lf 3228021))) (node (node (node (lf 1089541) (lf 864785697394393132) (lf 1089541) (lf 1089541)) (node (lf 65425170178103) (lf 100067101294636) (lf 65425170178103) (lf 65425170178103)) (node (lf 65426781003847) (lf 16845045816) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 1062958370959065158) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 96217938911367) (lf 15033720928) (lf 96217938911367) (lf 96217938911367)) (node (lf 4362592303) (lf 105565196386356) (lf 4362592303) (lf 4362592303)) (node (lf 8523604055) (lf 13959299080) (lf 8523604055) (lf 8523604055)) (lf 3514795)) (node (node (lf 1351717) (lf 1135017065582231568) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 112163608428616) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15369543845) (lf 7674593210272011567118) (lf 15369543845) (lf 15369543845)) (lf 3293509)) (node (node (lf 59926403964965) (lf 123155906297886) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793800333) (lf 85221547114508) (lf 121509793800333) (lf 121509793800333)) (node (lf 1957999) (lf 13288128568) (lf 1957999) (lf 1957999)) (lf 3359103))) (node (node (node (lf 2617319431) (lf 900827139937992756) (lf 2617319431) (lf 2617319431)) (node (lf 35737953542185) (lf 8265060173910305767468) (lf 35737953542185) (lf 35737953542185)) (node (lf 12691792317210438565960) (lf 1130537660042870852) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1024123)) (node (node (lf 5570207763) (lf 918821190502694928) (lf 5570207763) (lf 5570207763)) (node (lf 12819226783) (lf 138550545711156) (lf 12819226783) (lf 12819226783)) (node (lf 1585320401457348688) (lf 108857557303304) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440925)) (node (node (lf 8412526040113556504708) (lf 7895963155152276619294) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933703852101) (lf 9371909871923351961676) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 882783598196326414) (lf 16040911015) (lf 16040911015)) (lf 3490135)) (node (node (lf 8707709974640019669132) (lf 6715425583125804515368) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322848423588385046542) (lf 138001863180308) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 17248936173) (lf 114362497499206) (lf 17248936173) (lf 17248936173)) (lf 107215269134352))) (node (node (node (lf 9740205152083120300036) (lf 1008911876090257472) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 2056381) (lf 7084369475098456277038) (lf 2056381) (lf 2056381)) (node (lf 1827019) (lf 1130531063778312272) (lf 1827019) (lf 1827019)) (lf 9445872513899808129212)) (node (node (lf 12282224787) (lf 864785690750451728) (lf 12282224787) (lf 12282224787)) (node (lf 581699) (lf 116560447045686) (lf 581699) (lf 581699)) (node (lf 1876163) (lf 1071986461069115400) (lf 1876163) (lf 1876163)) (lf 3326251)) (node (node (lf 8486322021408760414342) (lf 8264925058224903012382) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 138553498501216) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241449) (lf 140753863868436) (lf 15638241449) (lf 15638241449)) (lf 3539297)) (node (node (lf 1071952929991475342) (lf 9298059825442386935848) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101206729) (lf 11141341222) (lf 15101206729) (lf 15101206729)) (node (lf 7852679219) (lf 15972810840) (lf 7852679219) (lf 7852679219)) (lf 774708756708950046)))) (node (node (node (node (lf 1204357) (lf 864783498371137576) (lf 1204357) (lf 1204357)) (node (lf 93091568025198314593337380) (lf 8264925065921484406828) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 102762974726248130400632900) (lf 15838961772) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1135041812513980628) (lf 1044942872669519940) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 112711552835717) (lf 1144026463994478659) (lf 112711552835717) (lf 112711552835717)) (node (lf 499757) (lf 9371909855430677545006) (lf 499757) (lf 499757)) (node (lf 15101305045) (lf 78069083783176) (lf 15101305045) (lf 15101305045)) (lf 1157564759124213952)) (node (node (lf 1581215) (lf 12214255632) (lf 1581215) (lf 1581215)) (node (lf 7822338331541218279556) (lf 116561118134336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 1062926485121597452) (lf 7315693605) (lf 7315693605)) (lf 3350935)) (node (node (lf 15570641060) (lf 9371846796239801221150) (lf 15570641060) (lf 15570641060)) (node (lf 100344237589254090412032012) (lf 127553751547912) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127639757) (lf 11140530214) (lf 139104127639757) (lf 139104127639757)) (lf 3228023))) (node (node (node (lf 4630585349) (lf 954857684640227372) (lf 4630585349) (lf 4630585349)) (node (lf 11437512784544570728498) (lf 7822284272944942678060) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 135804116164807) (lf 138005084799032) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421719) (lf 1044949469739286608) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 95668115988618) (lf 1135030264486920288) (lf 95668115988618) (lf 95668115988618)) (node (lf 4228309023) (lf 7896107282434980642868) (lf 4228309023) (lf 4228309023)) (node (lf 8523603999) (lf 16375513096) (lf 8523603999) (lf 8523603999)) (lf 3211529)) (node (node (lf 99517413531813) (lf 1135019264605519888) (lf 99517413531813) (lf 99517413531813)) (node (lf 1035945575395639430) (lf 8265105225299742343240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 9529917454) (lf 7047274567) (lf 7047274567)) (lf 3293511)) (node (node (lf 11068532857727317475340) (lf 139648580960286) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8707800064226900869260) (lf 1130537656284774412) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438291503) (lf 15838576696) (lf 69826438291503) (lf 69826438291503)) (lf 3506559))) (node (node (node (lf 11208351879) (lf 12080930868) (lf 11208351879) (lf 11208351879)) (node (lf 499755) (lf 116559775957036) (lf 499755) (lf 499755)) (node (lf 778333) (lf 1130517868967493702) (lf 778333) (lf 778333)) (lf 2056435)) (node (node (lf 3556941829) (lf 810740295393411088) (lf 3556941829) (lf 3556941829)) (node (lf 1581121) (lf 7822284278442500816950) (lf 1581121) (lf 1581121)) (node (lf 15101321425) (lf 114355115524104) (lf 15101321425) (lf 15101321425)) (lf 3359007)) (node (node (lf 56628540203047) (lf 6641602572536254922782) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166948361) (lf 138552156323916) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 1153035863346249742) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3293529)) (node (node (lf 61026049777679) (lf 7084369471799921393704) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436448841) (lf 138004279394324) (lf 5436448841) (lf 5436448841)) (node (lf 17248936145) (lf 130855172161606) (lf 17248936145) (lf 17248936145)) (lf 116553870237712))) (node (node (node (lf 13624254603) (lf 12885450816) (lf 13624254603) (lf 13624254603)) (node (lf 2056383) (lf 7379562416274619760686) (lf 2056383) (lf 2056383)) (node (lf 2056403) (lf 127553751547992) (lf 2056403) (lf 2056403)) (lf 14093884496544365527102)) (node (node (lf 963870386419810438) (lf 1135001672419213328) (lf 963870386419810438) (lf 963870386419810438)) (node (lf 1630403) (lf 9371954895824997842998) (lf 1630403) (lf 1630403)) (node (lf 1892547) (lf 639588116658765836) (lf 1892547) (lf 1892547)) (lf 3359023)) (node (node (lf 22542605918217) (lf 7084360459103108497438) (lf 22542605918217) (lf 22542605918217)) (node (lf 127557309112516) (lf 137998104625160) (lf 127557309112516) (lf 127557309112516)) (node (lf 7449976939) (lf 11006312484) (lf 7449976939) (lf 7449976939)) (lf 3178857)) (node (node (lf 1466419) (lf 112161460944936) (lf 1466419) (lf 1466419)) (node (lf 7718232147) (lf 1130512369261789222) (lf 7718232147) (lf 7718232147)) (node (lf 16577880275) (lf 17181769832) (lf 16577880275) (lf 16577880275)) (lf 819744752982736926)))) (node (node (node (node (lf 1204359) (lf 1008898686447255592) (lf 1204359) (lf 1204359)) (node (lf 103366241173668) (lf 7084360466799689891884) (lf 103366241173668) (lf 103366241173668)) (node (lf 120960574963908) (lf 16375832692) (lf 120960574963908) (lf 120960574963908)) (node (lf 9298262528114529304756) (lf 8707908145663846449220) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 918828891447050372) (lf 14227767363) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12953559213) (lf 138550143057966) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 1062939679260966920) (lf 16980353237) (lf 16980353237)) (lf 3252619)) (node (node (lf 303139) (lf 954868679756480528) (lf 303139) (lf 303139)) (node (lf 1630279) (lf 9371909865326282195008) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 140746884317196) (lf 16443580645) (lf 16443580645)) (lf 3473729)) (node (node (lf 11745468587) (lf 9298077834343338311710) (lf 11745468587) (lf 11745468587)) (node (lf 130305886871749) (lf 138005084798984) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676909) (lf 11140792358) (lf 15906676909) (lf 15906676909)) (lf 3219847))) (node (node (node (lf 4630683653) (lf 1144008874291871788) (lf 4630683653) (lf 4630683653)) (node (lf 16577388723) (lf 9298023798844391161900) (lf 16577388723) (lf 16577388723)) (node (lf 14967038151) (lf 1130512371275055172) (lf 14967038151) (lf 14967038151)) (node (lf 140204310323383) (lf 140751447720016) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 44531361898509) (lf 16912449603) (lf 44531361898509) (lf 44531361898509)) (node (lf 8523341855) (lf 8265060178308352278580) (lf 8523341855) (lf 8523341855)) (node (lf 17114587351) (lf 891820483057057800) (lf 17114587351) (lf 17114587351)) (lf 3375377)) (node (node (lf 125906229469349) (lf 14362001424) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259987013) (lf 123158724870216) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986798663) (lf 9530179598) (lf 7986798663) (lf 7986798663)) (lf 3457357)) (node (node (lf 130303739125925) (lf 7084324435803647606824) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747531) (lf 10403037198) (lf 7449747531) (lf 7449747531)) (node (lf 16040943791) (lf 108864805060676) (lf 16040943791) (lf 16040943791)) (lf 94562496643088))) (node (node (node (lf 13356032135) (lf 12215148598) (lf 13356032135) (lf 13356032135)) (node (lf 1007679) (lf 9298167914032467279916) (lf 1007679) (lf 1007679)) (node (lf 680011) (lf 1130534361642156102) (lf 680011) (lf 680011)) (lf 14020088513050675216444)) (node (node (lf 1499283) (lf 918826688060915728) (lf 1499283) (lf 1499283)) (node (lf 175926223028284) (lf 9371810780636921724982) (lf 175926223028284) (lf 175926223028284)) (node (lf 17248821457) (lf 140751447654408) (lf 17248821457) (lf 17248821457)) (lf 3522847)) (node (node (lf 96218610196615) (lf 7895981169550786134046) (lf 96218610196615) (lf 96218610196615)) (node (lf 57729796874249) (lf 123159530176596) (lf 57729796874249) (lf 57729796874249)) (node (lf 1621353597059760168) (lf 458772) (lf 1621353597059760168) (lf 1621353597059760168)) (lf 3473755)) (node (node (lf 11142328850567594819598) (lf 7527136365566029725736) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 5436416017) (lf 11007123492) (lf 5436416017) (lf 5436416017)) (node (lf 17248886993) (lf 127557308317776) (lf 17248886993) (lf 17248886993)) (lf 1335312))) (node (node (node (lf 7453250302387237781643) (lf 1135014321366990912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1400987) (lf 105564793733166) (lf 1400987) (lf 1400987)) (node (lf 9224371956932425629850) (lf 138005084799064) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099733975230)) (node (node (lf 156134677839884) (lf 954858784151683088) (lf 156134677839884) (lf 156134677839884)) (node (lf 97926090784102505085681668) (lf 7527172407557188288576) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1925283) (lf 9002749775282748817420) (lf 1925283) (lf 1925283)) (lf 3391797)) (node (node (lf 57727112241161) (lf 100066161770526) (lf 57727112241161) (lf 57727112241161)) (node (lf 614411) (lf 137999849668616) (lf 614411) (lf 614411)) (node (lf 16040943819) (lf 11006574628) (lf 16040943819) (lf 16040943819)) (lf 3178861)) (node (node (lf 12148170899) (lf 8265096200508301541416) (lf 12148170899) (lf 12148170899)) (node (lf 16309199059) (lf 1269816) (lf 16309199059) (lf 16309199059)) (node (lf 2007157) (lf 936856480001851448) (lf 2007157) (lf 2007157)) (lf 1008895937332641822)))) (node (node (node (node (lf 1335435) (lf 783720904101576748) (lf 1335435) (lf 1335435)) (node (lf 1098981675319574692) (lf 98967589650476) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134155184283844) (lf 2097307) (lf 134155184283844) (lf 134155184283844)) (node (lf 69826975260727) (lf 8560226107782356140102) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 2080514063) (lf 14362632278) (lf 2080514063) (lf 2080514063)) (node (lf 16980091053) (lf 8264961099116549947444) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 1098969576328445960) (lf 794719) (lf 794719)) (lf 3326211)) (node (node (lf 1351843) (lf 918844280247222288) (lf 1351843) (lf 1351843)) (node (lf 5839052807) (lf 138551351017536) (lf 5839052807) (lf 5839052807)) (node (lf 15906676933) (lf 90169483231246) (lf 15906676933) (lf 15906676933)) (lf 3178821)) (node (node (lf 15772016811) (lf 9298113863140357341214) (lf 15772016811) (lf 15772016811)) (node (lf 130306155323589) (lf 16845471756) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127590605) (lf 936839987864404006) (lf 139104127590605) (lf 139104127590605)) (lf 3441021))) (node (node (node (lf 13221798021) (lf 1008913530592428078) (lf 13221798021) (lf 13221798021)) (node (lf 1107989974220161190) (lf 9298059827641410191404) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 53332287348821) (lf 138001863344196) (lf 53332287348821) (lf 53332287348821)) (lf 1144050111280234678)) (node (node (lf 10035389073414974177288) (lf 17047249022) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 17114341567) (lf 117659824472116) (lf 17114341567) (lf 17114341567)) (node (lf 53332555800657) (lf 1062957271447273480) (lf 53332555800657) (lf 53332555800657)) (lf 3195157)) (node (node (lf 6641602578041397330052) (lf 1144052852273938448) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 44535120453641) (lf 8265096220299510841420) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257863) (lf 135249460641806) (lf 15638257863) (lf 15638257863)) (lf 3539279)) (node (node (lf 846771849111306380) (lf 9297933724652820332584) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449698375) (lf 137999715434516) (lf 7449698375) (lf 7449698375)) (node (lf 140203773485231) (lf 129755526299716) (lf 140203773485231) (lf 140203773485231)) (lf 98960543219728))) (node (node (node (lf 9740205138888510980100) (lf 918841539252813888) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1564861) (lf 9372080991117006307372) (lf 1564861) (lf 1564861)) (node (lf 1810635) (lf 114359611883600) (lf 1810635) (lf 1810635)) (lf 139104664527037)) (node (node (lf 1761439) (lf 1134999473395925008) (lf 1761439) (lf 1761439)) (node (lf 17248559293) (lf 8265060179407863906358) (lf 17248559293) (lf 17248559293)) (node (lf 106994141370981130044981282) (lf 17180590088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309861)) (node (node (lf 127005875364007) (lf 9371720695450234617886) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912455614661) (lf 9372081013107238862932) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621353596925313064) (lf 15838576660) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3408225)) (node (node (lf 131404458746023) (lf 7527172394363048755240) (lf 131404458746023) (lf 131404458746023)) (node (lf 53331750363153) (lf 1130512369127571492) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753462198480) (lf 135253889826896) (lf 140753462198480) (lf 140753462198480)) (lf 138551552344080))) (node (node (node (lf 5167489035) (lf 13422362691) (lf 5167489035) (lf 5167489035)) (node (lf 1548349) (lf 7896125293534955274286) (lf 1548349) (lf 1548349)) (node (lf 8389402717) (lf 1130533264412213352) (lf 8389402717) (lf 8389402717)) (lf 141304359002337)) (node (node (lf 1279072875734794252) (lf 864790088797028368) (lf 1279072875734794252) (lf 1279072875734794252)) (node (lf 117111747322053) (lf 9371846814931498893376) (lf 117111747322053) (lf 117111747322053)) (node (lf 8929278100447367282850) (lf 108861046964236) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3506487)) (node (node (lf 57728185999369) (lf 7527136360068471586846) (lf 57728185999369) (lf 57728185999369)) (node (lf 1053954476615417994) (lf 16844783624) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792478765) (lf 134151425392676) (lf 68726792478765) (lf 68726792478765)) (lf 3162479)) (node (node (lf 16308920467) (lf 117659019165736) (lf 16308920467) (lf 16308920467)) (node (lf 16309182611) (lf 13288824902) (lf 16309182611) (lf 16309182611)) (node (lf 13724904574675183108148) (lf 7674737355146901635140) (lf 13724904574675183108148) (lf 13724904574675183108148)) (lf 10603749406))))))
set_option maxRecDepth 524288 in
private def p25376 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x39fc113896f022a02144bf83e105fe356c06889808d8b19340b485470a9619ea360c6c50d820bb45054a418a9a0caa505c10b01be0ca469948698a96059a355c12102d11aa615782ad021e25a4041810f00f2021415782a505620a8c35486ab052e1d2634282e08d570abc4ad46a98226095c126874912be266435582971d1e15ec3548ea2844f36dc17782268d831b1408586c08d8b042c69846c19a6a0d7c69942279b6e36446d2854d044e0cbc21d8dc284630abc15280bb00b6011402182f50d8a08c403c8085022225f44bf842d87c21b0469a837b015508c636281150d8a08c415280bb008e012402280430e4a21a40858d331a42037c21647398e7226163d4875c8d8b044c3624791832e07a2362c045009202ec118810f0e4a1b123c0c495082d1aae3a4895f1332127c2408297078e3a3c39c857b1d461aac3cc86588e4b127c24083c70f1e1ce238fc2ef065d1aa622a845104ae09343c046978e8e131a2c2c2ef085b15341974385824215340b44231870a0dc417a82af054a0ac4151824d0176016c03c8049008a10b411886a90b0a1c7c39286870d2e1e42392c4b30c9a0bd415682a5054619e408985bd0e491e46088897e8e4b29c43608a6e8e3f0a94157871f130a042c69b471f821e1b1615789a68d471c843cb87028b0b16143a486970d4516163a485850d461b0624883e10759161657f8a4104a70a5c1704231885a0dd41c2845508a20ab4158825704a6093405d805b008e0124022800700060004261875d0ebe1aac35086fb0e721b143cd83cb0b0a1aa407d8eb30cb6144420682f90e3e1c9434986990efe1b042d980d30a66082c118474587ea10722c2c455008a02ec0248451085a130c3ae86ab0e720f2c2d3874506ea0e141b882f5055a0a94158824d00b601e42c286a914161e4454d867d0d0a2c1a54dc67d0d0a28dc57e859d07c637623c8c79116a1282e1b882af055a0a941588eab1d4a1e463bd8a9b0b3a297a3bdc5991c951d264d5810f16391c8e3d487388b0b001c000850d05f21c8c2c246cb8f221dea353c5e90c1d1a8e0898b088d2f135c315c4910759188650586be885b016c1c2862b05ee1024126845101760ac4156845508ae0dd43108227085a1aac36180fa885b0124022800700021ce43a283cb085a112c3a4874b0d261a543bf87210b66136c17c462180b60e1431582f708120dd422b845508a2095c129824d0c42143428886970cb61e8c35386cb01f51a5e129845508ae0e141ba862b0c42141c1b882f5055a0a94158824d017601e402480450d461aa47538eb50d0a1a5a75acb511c962a6a753c5d50ba2375a351c25308aa115c1c283750c561884288805b05ee1024228837105ea0abc15682a505620a8c12680bb00b201e40238049008a1aa407d86c30d561bec39c82310796186c2d386750d463a9a4f9c493053a1bfe325866685ef001c000844d150e0bda314c7970e41188602d80470092001c00082f90e421a543a5844b0dfe18a431089f29d5315340b3462b86ea0e1422b845508a2093405d805b009218ac11384c70eba1d7c35586a10e8a1b147544eb3800e0004286858705f21c8e3bd87910e453ac63d487448c57016c3c7862a9d5f3a0c3af4ead8d4a1cf2375c79d0dd51e3e355875d098d1e0626386590e8f396c3af46ff84621bfc216462b855a0ac412980470092011437d8739046218ac1e546978cfa2c7a315c007000214cc2d9877f0f021a4c34b871f0f1e0be417b84dd087e18aa37fc7470eca1bfa755c45708aa0abc15282a30c9a19d433c861b096e12ec216898313460a641704ea9885a2aec20480fa8e4f1c9c3ad86de9d4f2a6c7258ea59612043c4cc4e4b89320eca54dcb231536297c565c2971d1d2aee003800105ee1124543c72114171e5c3a549f3800e001400082f909be392c38f46f98ebe1b1e35086c501f51a8e07d86a90d8e1a8c37c821114162a1c52589f31d4a2aea505ca0b0b462972505ca9b1416297c5658ea5832e39fa33ac64d0ce93a8e4d885a312bd3a8600380010a0e0be474fc55b1d3b1c843cb87708d7b03c407a80aa8d53020c72080c1089e114435e86a9078d1e7e37c87930f3d3a6e0cb81e49d33138431e4e979c861e8a74ac0790af63a3a749c30b083d3a46091812504f91aa6354873e9d1f065c0e24e8d86f611da745c26303c93a26325829f0b4619a2370c6470dc108be152822e9d0f1a9435d80c09d0b1c4c741c79d0d893a0673582d29cff04bc14d81be9cfb1c4c37bc79d0ded39ee17882f308ed39de148848d1c8139c647489531cee39c273cc5f7083139de04f89529ceb07d47374e73813e39c62568e589cdf065c14d827c9cdb123407d4e6b9cb61c4a117c1f1045d1b86246865681631e5437040af815e00540584e698f62399e169871b8d521c6a37ac6a90de93996349876909bd3986730866e9cc71e143d64e618f5a1bce3c286f28ddf1ea43774e5f87ea106272ec1350315396e3ce879a9cb30aa416b8e57821239563888e538f521b3a728c1091c9f1ebc36ac7650da91e9e3d487a69c9b0a6c0e04e4b8f2a1da2724c7a70f521c42723c2a71c8b0a1416b80830e3203f4721c6a70d95390604180fd1c7f0304362879d0d71132e2658a49010a23b2265c083011624b216dc49f098d0b6616d824d05b11326265844f0991) (q (ReplayFast.packedGroup 6 0x36546a98d970ed210245438d9912c21aa46cd84210d2908c614382d6800f153428282310176001c6dc80451a6a1534090805900b6010c1c2816703c21e2c0c7803f1baa375c6ed852b0216300c60282ef065e1c942108437086211dc2ee855d1a320bde3b9840104931a643a68448800f02ec02282311a6a2a6c05d8045046234d40858c03180a1534090822700b2016c0ec81dd085a05541198da904fa0bd4177804301ca356c6ea832d08120dbc0038d750a360924101814103720a5c08a8dd9097a0e3417b4249800600043818248885b08c4216450585de010c282467b85de1416072832e800f145400380010812081c17d86a304910ca6326867a84630114021823117722edc28283291a61141602282310a9a016c1778043065e34dc21086a91a3508c62a682ef044e016402d80450086042c54d872514160e5419781e106be10dc21d84310462370c6e08bfd08ee134c5438dbd0a66042c2828da48497092c520c2cf0229141608a82cf0aba092c3b987830e0908c6021854d05de0cbc54d81e1087610840218a8700b2016c28282311bce1aa46b045059aba1aa46f142318a5608c4750838d1bca17546f542318a0a08c41c686a91abe17546b245059482358a113c0bb009214146e38047009214141138d9295ff0bb408f803f00492bf61fa84769477084c10a827c844f14140248045044e2a6c69942278a0a012402282271a6500161038004844f07840ec81cb044d1c0e06986bf0e0516ce1cf8578800b0014000852b0a122bf2113c0490a0a369c6ac82271b6e0bb46e78c0102160484111805900b601e402180ab0e4a003400e80ef0b660d9428c854115fe0c441898167073e0fd420c81831b9a15e46b981c309fe081c0d48605143116ce21080491b920bb46008bff0446010c6e5852b17660e7421c8dd10b66373428f839f062a10042ae8a3b08910e761ce847697670bb421983f51ba216cc6e6851f073e0c521cec42105da048422e839d087a152c0b3855d031e1dcc2938699062a1d3420084488a0b089c11180bb008e01140218505070a2ecc54d8d269767088c1c28a9b1a462ed45d9832986be0bbc1ca832909c213ac21b843115fe11dc1c9837f001a0c4257fc4d3073a0fa2282c505044e02ec0238aff1b29346628f83a506292bfe023804500861da61778d9117ce34845f4835f021602ac392839506520034270843708620c44189849508ed141611380bb00b2016c02287691a6a010c2a68db91ab637542828dd70f170d841ca46218006000431046bf8f2e1afa282c1e11bb636a40858223008604842a68167039615440c78527007e141234ec295022914166018c0505de010c1978725084210dc21d84311bbe11dc2d98dd9074a0c542008413089237743a7820b0a0a17942ff869d0f151da6113805900b61da257ec55b025a2aee36d87708ed3010c2a680450ed234c41af83948eff149c01f83108ed3010c2a681cb05de07845438395065e0d7c21d8dc11b7a370c2d98dbf0baa37122d9c533000e0014281856f0ab61dbc34987690efe137c30f85b28d2b15141974227844e088c34a80bb0092371c05d805b008e011402183851a4e367c6aa810b0152007407784210d511a5611382230d2a2a6c55d462181a6188422446db8f2e1b6a55dc05900b6011c0248045008634946a48d1d024205a420485470a8235344b08d4a8d2b010c1c282ef00b2016c02380450086001c0008a87153634a468c8d2b0812141c4b082fb1a5a1c842a28695065e1d2c21084489537042c0574a8786c629be29f839480ef03d403b4a418812258600380010a0e14ac5204227844610b44b08226885b02ec02d842c9483156c74e82fa8d5310240428aba885b0bd402380490086001c0008dc71b2a0bbc090854d1ab637541ca832f02ce10241b78421030635d428a8449150e0bea113c22700b2016c02480450d520fa426b84d3099e374c02182ef06520e5429f842c94771dcc4a9c7830e991aa6111804912a6135c26984cf1ba6016402d8047008a010c1778363085a03bc197801d0a9a02ac690442d884210ec21880850086282c2168a6f08ee1aa4392c073015510b66ae87251bc5089e0238049008a010c216822692ff0bbc1944961808e01240228043085b042c06f8d330b0a3482113c083044d0e56177832a844f089c05d807912a6016c17a804700920114021842d072a371c22a8d94872b010c02282f5085a282c24884d7099e258451d8197072a25fc7474a3b808e01240218dd305de0cac194854d08622fa423b497f8092010c12f82671cf6374c19585450a9a07924b0ca2b050a39c24a9c227022911561778a40844f043c03c805b0176089c0418085008a254c22a896112fd11564a9873d08a9254e02380490086371c6ca82ef0a9a0cbc2108d5b1baa1c962048aba88ab011402481130e4a114422a83e3147625444a94a6f84623072505c6bd176d2616098802492ff044c4aa897f148d1cf614b859d1d1d1c9639286a582061b4c352873d095a0f1a392c72512b11b3e4c286ce9303169c0f4497f82061204251878e92fb0f1c4b7cead0da5258615d82971d1e1754170495182061e3e3c786ce8d83398c39e46a99a7e08c62968ea0844f02ec02c805b008e0124022804304621aa415782ad054a01e4360897d128a25840418951032e) (ReplayFast.packedGroup 6 0x2f7c23b476d8eda141c01b87710c520bea3b6c5070ab11b8e3718d9e8ed7147c18847658a8e0592196c54d0659137624084dc8ec7152c693475b8a622eca3acc3451ac91d5e1478e408d8b0484362475585da3ada08bc2ed1b25016e08b805a8d33191c34c474d8c961d32316c62d0b651c161e887048ea71254749465b8c8e196a096c11702590bf617282fc845f0904117432185ce0c820a8c11902a119b6324866c8caf191c32b46598c8e1962337c6490cdd1c761a68eb28daf1c7436b46cd8e3a1b32387c7650ec5065638781948d3f1c3c34f46b58e1e1ad21f9c75b07e51a6e3ad869a8e9f1d6c3a7472f8eb61cba39bc7850e6d1cce3c287328dcb1e1437246bb8f0a1aea373c79d0dcd1a463ce86908e6b1e7439a47098f521c2237dc7a90df500263ca800889bf1db426f47418ed6137a22cc75908b11c2e3ab84588e131d4c22c46e78eaa11621f9c74107e50976385825c8d231c2412e41958dce0652004c69100111a6e34d80088d3f1a7c0044d9f8096367a11dc34304750cae177832a9aa7047c6a94d1d8c9e3472019c50f006512e632584b88d5312b4354478d82f61e32282c64d0a09089e17682268beb193c2fa41a38246068a339c64d0ce519de32686768cf3193433c4165824205920b1c12102c50dfe178837e828f047c0a34145823e05120a0c11f0281050e08f814282c304840b0430f85da0c3a18ac2ed062915e632885788ccb192c33246638c96198a330c64b0cc10cb6177832c84030494100413f823e04fa334c64b0cd11b8614986e086230bb4188430d85da0c32434c05310d1398e2a48e628c730b1431c40998c9a02621c2c05707091dfe176877e9d1312647444eb787420c4275ac3f50879072606a80248387070c13181c89b230d346c84eb3806e36426e7c51f1b9d39d61608e749d570dec1d846718a8619c2754c57309fd21a6090823d10d13a9e207875f0e871e743a14d9185ca141c6c84ea582020452751ce8505a10bee17282fa82a704640a946718ce218ea0b4c053024208f40b44ea18056018a738c0510e3d10d602b8584885f10d42174e6385de015421d832c8f2f125420c4411894210423bcc7970ef1357600e80b28e0f1ea4383825c81a7102401b80d2883f04846ae441b8836117420f431385da0c4a730c46d08ce10f2725c27103c5373e176803d1b9d379e2b785869bbf042c0554ddb89de13c401246e38dc61cba6e8c10b1a31373e1d48310874f0e9c1cc8476885f10bc23b47218f2e1c846cb423b809214da11ac235047609f20b3c12102cd019e29f83610a3215b2032c0650002019a6e1ce830da137060cf827c976b2ed43904dbf805e365a6cfc1190a72054a29bc2e70a6e109419046e38eb61b8a6cdc4670755365e1728511080e0bea22ac05708a9364e2f4852309fd364620482fa9acb3554024877500c61ace3ad86b28f1b045c3c64d638c1e07e43094bb3823208a40ba8153176615726b0c5e90c810c9e1778326865701441954221826a087611082610439357e72781069abb015c7544d5b9ab62aa41488a169ab70a1c14082831441356608f803b027d186615484a30e05184e30c84e50c251bb63c286ec9aab14bc2ad4d538a4e051a6a6c06b0121352e2f486109a9317a429186109a5b13ec012412b83aa19247304033822e00cc0d4812a9a5717a4695464380d602a231fc63f09da190a0b4c54b02d11ec615d87908f270bb4247849106291c363d8825d0e3a1c3237ec7930df934ae2a186710c7934a60e081c90332024a693c23d0c79349603580929a4703d40494d1d87ee17d268cc06b015530be091819900491e2600c84fe8f070b9c02583208dbb1b743c1878897a704842a384fe976b1e5c3574bb381621dba224c01708912a1e0cb81e2941730bc1038bd293a313fc32785ef08ed1e6e15382d28d431e6c350875f09891cae3ca872a92c308a44e846558c8e19522f5c64f0bd50be6172850706920be22f5c5eb08ed1e361038509006a04b23c5c507069a156a3b4c19700e202a23a6c60b0cc91c161b9847d071d026625d82cb0cf1025604a800d01311c0e34384c48e03125417f83ac8c73193425b86390ced1aa615980a3021108c615382308d47181c30084fe8d330a442c186588d2b0a1c23f849d0d27131c343c2d70ccf1d8c3b287188c5b193415f84b30d0e19dc2a182990926199c2b984388b6712cc32686870a0b0afc33c44dd898a102c07d44b98932199a21cc64b0cca199c2f4851d09fd104e00e8017097202aa197c055065d1046263866f073b1e9c3ae432f85de10ec2a4832e84970b2419442278a320c3202dc5090255001e1628674800b02ec02480071b8e001c0238049000a364a02cc411082611da021c4bd022900160038049008a34cc0248007000a30045ff80430216016454d80ab03ba0074077823304fa016c08a84d71ba5016e16f8dd280b301c40ec80a8800b1084003822700b2016c02480e51ab237243548db7153607640f0810b008602ac392800d000a0d9456d40058092373c6d38d590086372c0028d7313aa149c6e78dcb0a5637246d38c0117fe108409081590a0a0e7426784391ba2092c38087050d261a643c687730c5a13742ad450585da0fec1fa84ff0b660c52224c01d015510b60fe827c800f001c17780bb00b2016c02380450086))) (q (q (ReplayFast.packedGroup 6 0x304e1e183bb182617246014f61981605f45eb4f39981605fc5fb4ed397ce05cc5fb4b7d80763b4a5bac9c7171e2dd40ba8b7c9da714840dd81429d5309dc13280f50126025401d81c09bb703cc07a812100ae009202fc33100bd365e25781089b23140c0bb85589a5b12341498658983f0d441ac8c3c982f123432c4b9d8dda1c5a592c48d1e71290e0788114938f2f9c0bb8c0a905b1b343d28658903f00cc5ce804d176e02d45bc478b81422592357c08b11c514b6024832088eb15cc5e9403380662e7423a8c0b180e2fdc5bc802902fe0d646c886af0d6618a436d87750a5a0bb41778bfb17fe14bc3c5452d903e2fec2838d971dfa1e2c2968c1717ce14a42958c1b0a3a17a40908ea91825207e07980f515fe207c5eb80250a1204842ad853117cd208617682ef06d514b6296855a903f00fc5eb878d17851f9e07980f509f234b236fc17300c5161607980f51bb511d6059803288c708a44e340b38ba2307a019c0b3181e2e742318bfb16f2301c019833106860d6440f403396f200fc5eb8027006605e45fb40338dbe00ca231cb9d181e02cc013847508c611c417a850d071a0ecc3f38b791786301c20b834f1da610243948b250d6a020c6c8805f02d601240238bff17ce161419180e502cd207e40f8c0a8fcf118c23a82f507662e74607838d04ca09dc0e28bc305ea118c23887e7180d207e5378bfe80cb0cc403247e7882e102452145cd815607a2136c4a31ec105462a08164816720b40a8826504ee071423a80f304da118c07a80f1181e2e746098bd71f1206a41d982ed004a04840f28be7103e073c0598bb682a3099413b81c508ea03cc23180f501e2303c5ce882d17ae06a47c483b107660bb4012812109e21f9c5f385cd02d620840198bff0db214e402580b102a2072c05980a3176d17360908be7100a05c42e68c0a9f132f5c0d480f301ea3e241c5838d18062fec1768025024213a45f3831106ca2de40c4816f100920b65ce8c0f04ca09dc0e2847501e6118c07a811f15fe00941d98bfb071a20b404187cc9f170aa416a4f8981e603d4415882d004920861ca83610311207e07980f51042207c012474d892e0a743a64249884a092429b4ef38a9a015c7794f87811603f27c2c15503193e0e22289248b2b162c2ca84fe9e170f4423e808b01fa3c2c7bb4f818a3e147420a454f82b2153a115c2a504561c5616a86fd8dfa1c527bfc6510aef15dc23b430387c60c0c1b74f7d8942192424086e69ef706740f44f7985da0bc41d54f7788fa0e427bac5930b1213fa7b9c6030c1213fa1cec39d098904ae0c980a102553dc627684e10c293dbe1b783690a7e1c7a095c2b50b6204aa7b6c4811b153dae2408d8b1d5e13127b4c3d9093e3d9e2408f659b163d8e75784c69ec304240d9c6cf098906be0d9824f035d362e147808301f935ae2ba837e83d7325c6c581771ad5079e0f5826b03cd3d7e2cc83aa9ebb0fb43844f5b8d063d662de82c90cf13d5e2d881d49eab0b4c7a9ce490cd93d4614c86fe9e9f013c0b04f4d856e12bc3374f4b896e141237ac1d50dea0f224c0c09b13013d2629081409e8f1bbc0ea4f458282149429086688d33122434c42118bfa08421c8c37307213d0e34d84de8b1b165c2c684fe9e8317dc3704f3f855619b23cdc2470f353cf614685fd0cad3cb614f8f2c9e77119c1d84f3985a639ac32c4f3788323cd623683b084230a3410886569e5b124c7964f338a460c42798c7a70cdd3cbe0b78d989e5b1a247904f2b837e14840a24f29852612342bd86589e4f17dc10d4f25829608b2791c04f00493c862cd86fe92df25bc1e44f1f856e39443364f1d8a920c9a78dc6ff0af60e423cfc5b10cdd08463cf82109e3319bc36083c89e2f09c40e04f1584d60702789c2bb03d13c46313866c9e1f3c2c1c74f0d8512120c04580ff81a203fa37ac6f50e7d3c2e39b86c89e1314940a04f0786fe11da782c5830d32022c3d0873707213c0e0aa81e29e033ab41e34eff8a360502774c05512fd3b7e35d86d29d4300e476f87271b2d3576085804d1aba03ba36fc6df0d6636467748062976b00ac7508bb51b2128ee0068071147605123b2c04f0ec93bf6298878a9da700ac1a78ed29df700ec0a14ef98e220b5a773c5271dcd3bde00581449deb17b41004ef38a4e00fc7674ef1807a0c3a777c4370e3d3bb6293803f06293bae27984e30c293ba600280649dcf00fc1894ddf809a377a772c51906ca1d5601e87549da3060c7684ee388421c7a76fc2091dbd3b8602a8a6e9dbf144c0964edd86f215e276dc52502892aee01c8337025a2aec6aa4ed989c20e5276bc29b1d1d3b5628d81429da7102417d4ed18a82146c767c16702ca051473a81429d9b149c0a24ecb84d60712764c52702850926124872c876b011c0bb8ea0875f0ebc22f83b49d8f24dc49c8ec5887e24ca3b2c1e10ec93b0e3ae84c49d831314373875e9d7f07d410b4ebd83fa347275dc19f09fd15563b885549d73091c482406d80da068a74ece9d0aa93ade1c382f89d670b1413e4e9392a61cb26b2c537084a3592720c4930cc1364e28185549acb1cb44a9844a9a4f151438f4bdf8e121b0a5eec48f082d19c62f486709767146418847a980de024a2afc41708da0eb22aec6d708b1136e2af84db0ab91e761ea88da8f2b0dec03b478597ba) (ReplayFast.packedGroup 6 0x1bc277cd035022a07347f78ef915213fbe165864d01e207347f780df01b603548249061853609f410b8139185d3be606f9005050e3be4165829b0c9a03c480285a70dde07540c8827d209307e42dc86411f22171c824505f87ae1d5a0e6d035039941767d087129d0f3a1c36941cd839a3eda82dcfb112b13efe7d88a0e95b30f5c18c83c68efb0fa42ef4655842e08747c485f70ca915c61688e55020d09664a4904313f9073608a864d05963f8c0b480f1200a0a1c16b87131cb6305c802857b039a2a420cac571032a1df42c340c395b20f5c37080c30bee01747df89d2839b0a1c16b87110536191c82d819104fa07347c49050839b09640e6505b850e0b5c14d90598e261c443238fa103de1c1a82bc2b30211415607981f71cdd414e2468293207603ea814c0a72051413e6978f4f1b1d409e04e82b30952409c0845043813a0acc7e95011a0222c6281dce970dc140465618b69207640d48088114a02f1bb43645011a02e4014143901105ad405e7e19043202e413c828ca01048a2bb2827cfe30c36401414382d70e261c4437d829b15223e840f78a011e4a2bb2826cc3515bd412e61a8a80a093401414382d70e263a0c14d8fb4a02f16e42e585cf202d411e09c8d24a02f037c06d9016a08702642dc8f910536410c822c0df0c81410e0fc85e9043507366d88d8f039a1c1a820c3d3018140fe7d086d0a07b014c0b24fb795223edc52a46f19522295415381930de13b3e7d48ecea07740d45b48ac3022a16f41648fe320763eee52a82871f762bb281dc1971d36152c7e19014a0733a1416b5037892a3fa27c2c56b1f0940d606e8114a067394c77c5031843a40be764841a9fe316f47f846558af61952816ce530d513ed67da82711f413ed67ea81c48de307547da86f0a057052c1228d8e9d7709c413182771d7540a60528024a04f3ed4368502583f217d2811c65920433f243d24ecf832e0a6c74d81e91dae0704090806b009e3aa409781391d9e39bc277901f83ee009280ec29b1cde3a440fc84fea037125417f8fbd082940662b285e28f4312242c187a0905b0a44246882d1f611e8604386990f423f7e39b83909f0f0a4424485830cb21e8c7218f86843f17dc10f46378c6e3f7a80bc71f06d940560f2900903d1404e1bc837b03453aee7488ebb04f940463898e831f622952807c03b1a9940360508a6aa00b0a9c802500b854a3f42804c04f02cd401e74282d8a00b0a945355003816613fc01080aca0030b243c84fff83f209f27fec09d02113fee61a8b3e9ff3139427086409fef3eb410f46c580a61b127fac0a1013e259a7f9cc3513d93fc604c81149fdf028441f4fed9d063a727f5c03d062917be2f784fe9fd30bfc1d54fe780e2068a7f2c09f095a04227f1c4bb05960ca27f0c5c109fd3ede7db82309fbf18c427f4fdd89523f321c8c3d307213f6e0cd8edc9d030a947404fd99f6e0b627ebc56b0bb93f5603c8e9c9fa712a40844fd185aa1c4c7e7ce8318693f3604f8e589f9716fc76e4fc98e360b5a7e3c2c304f93f160cd85789f8715ac7d54fc18952041a7dfc29b025e3e2410f4fbd88da0eaa7ddc2a51f730b5c7dbc7131f6b3a0c7d84fb394b23ec62468d8a9f5f0bfc20d4fad84e2071a0d7c127035d3eae097818e9f530a6c09d8f0b832e0702745c5b70b7613fa51dc0f51475104632484109b230aec7454bfb86b22fea298c5311b212aee1478f0a8dbf011c36f45158a2a2aea6c9c52b1b253dde1e88f76825712ac0954f1f895e3c7a77ec1751df90ed61ac83b487e70bac1f94195823606527d3c28f1f0d3e8e2578fa29e230ac47884e9d85263a7279ec4851e7936fe1a78dbe9bb70bbc6ed4ec9807e3b22196c0570659354e01f8d529f0f122c7c34fa589160b547428f869b9f1dfc6e781be9f470adc3364fa19cb63c9c3704f9f853a182c10d4f11894e3c427cec4b3058a19da7cdc49107ca13627ccc4871b1530d62458c349f2f12842624f9582b216ec74d4f938d0a14125d4c49d090213125d3cba9174e11da76fc1091dbe030a745ce8b05c13c0e1608f029f2312ec16586769f1f0dcc24184589f1309c4130812f03813c8e0f281e900d63c8a74ec48d01f93146135825f189b16740e24c3d8b4612e261ac08501f9307e16485bd0ce9304e25686770ce60a8c2d3896f0211302e152819305a20974603c22503a1300e1cb83a508ed1d6628e84748a0f00bc283875897ff12b44be810497f7141c74e8dbe97871acc3ba84da976b347c690816f1919025e07980f5012d271e00583948f130bfc1b747278f92027c3f94027804e2de21d1c3a318a231341a38c3487470e8c61e833b18710e8e19a833318bd0be62ce80928167006c3c44027981e02cc6078bff004e0cc46e78c1e804f009c6054097823e00ec012402797fe009c005803d138e2fec5e18097176e01145da8c06812f03c468c402797fe009c1d18c0f01ea024404b872705f10e8e6918bfe804f2ffc0138c0e85f30e041d183a918060be45fd4097938e303c0d281bb00b62f5a013c0f5004e00bc0168bfb17ae0ea40dd809697ff2ffc026803297ff3e245ff8bb71826303a60fcc1f18153e361af8f609f13015401946978d2e19627b0c39f0efd271e607816b01662de44e38f6116fa00cc02b80b316f2271c0b58f6116fa00cc0278bff176e)) (q (ReplayFast.packedGroup 6 0x259c3218d968207040c12c41cd856e12bc6af8f4c82072d9c0e7810f0536040c17085c102422d9c0e6815d02be3ea434285b70ff222cc15b84af16e916de842864f0ca213fa0e6c103021e0a6c1708b670b6e1a144d581cd15dd2dd604f8db10da204222dbcb670206043c14d82e11a6a1704090819716ea006c02781e90b9616142db4b7582ce16ec3d8809b134e0adc6cb8db10da1190e72986428fef0cdc66245c18ce20a6c08182e1021e065c0f18e9b0fee170400d80190d0a172c2db8b75140934d64a489d3039b0abc1498fe5039a1b422e0c5c10d7a34d22e0c1970536193405586bd1a3200840df813b0b811fde74d8f390fee1fe44a485cb16ea16da79cc2b720f136c614981cc9a6b22cc45885b69a433fd46904cad80f2421a378c293091a1bc23d2c7a50cb50be617c81be8207040c12cd07b1631040e5b381cf02062d9c087825897ef323467680bb1a69096612c90488b0b3ce45bc425983ea0a6c02980e501ae059410b825909de150409c8c2f0b0a28ec13e4be78da2041a51dcb7b17f205fc60648559fea1da241fcc8d190e02dc6534769991a413c0bf8d388207040c338c12f0309073e097829b042e123414982711f1239fc2bd885482072d9c08181f5047e186c0e7810f12ce20fc41e81f50536038406b82171f4204e43d580251f4603d454a864d20c1073e0818b67021e07d411f829b05c2038407280d7042e086c33882590ed22fe46c78db1039e2fda3b4c13b0ed228ec6568be71a42418404e87f8995b05cc64681cf195928ee51d80a88ed32fa40b98b7a84b340fc12c410396ce040c5484643891a0a4c14d86c30f323a747a0865900f2086c2bd82710389040e08781030c86274c4ba809d015e1da2847c53d0651190e7fa8a01029601346904103821e0a6c84789d312ea027408186430ed3348464681731a5d190e3b486430389040e2468293056602742bd865902061e62847c10f1fea28040a580af1a41423608780aea11714f431e508989520adc6af8f10a10f390c74e50859cea415407a8027103e00942bd808f1d512fde5fb8d2f04fa01343b450839e9a1ebc36a8fe4a0f3065c0f18e9b0136169c83c8d96a10315040f2507f9b3a3d3c6a045b79f5216dc2dd8e8b0c9e407283ecd03195202d469b507b859e01a283cce4f1e99170616485c0a0ef0b1c7374fa98b2e3ea283ac2d70e221e9c3cf505189120e2c32c504980a6058279bc6551351087e10f86e09df3125479b46dd8dba17fa767c4bb05961b12241c2870cad0e0e4ac8655141d06be3248ae515be25d42418403070612bc22c40699d9e3be40349049050a0aac16b81af0e254126142829d055612642cc86690c160b5c3898e832092362c52a5049890e2d5a363c6c70e253b3e81a8ece9f73370c32a4ecf9f7201a45218197053a192c2cd8fa903823b5c08f8139022a0b1c73781f904263a24767809300423a2a7dcc069053a41247dc4fd1850a3f427dccef920a20b6438887a705563ee454882d901421c4437782ab1402052c2d881d68b17162c76e4b599f322d627d6c29b1f5a085a839c12f038501a60348b668b8317042df901ca0e3064c041828505ae391c38984790dd619a42bd81b0a0df3f9404f8e86a0db0274081506ba0723e62834c285054e419e81c8c34a0cb370c61a4e598952396212cc2591385418e73d8438a0bb370c7f2500d859217040f2854b1fc506be741905d050a30d4375829d201a291c3058083035d417624c8497201906be334821d0af606ba82cc60b1f5d3fc681687109df340d477c90591fe22da27d2c2851f4941660348b690cfa2d9a824c12f0b363e2410b500d850a3fec61a8f99148d3ff62cc84b89fdf16740e04ef9a00a01a45b48b67050a0a7433e82d70e9a1c4c5ab8e831f323be461e8a549f770a1461a4fb994d61e7e255879e9f6f0b1c08a4ef9986a2d226fbc2a91fc935161438e729673357c7d14b2f88ba11b41d94069a06a01a47dd41cb824e08720c0c125203d030e2de809880d3030c03482ab039606024c0cf4d1302365a4fec38d1bed215603c86f18cb23a5c74e41cd9cb63a0c2468e9d0cb201e42bd8ed6818701a406181cb03020aa415289ab01ba2bba061c0690b7a0b2474d81210c9a41540cb90010536072c0c082a9054a030c4ba885501e23f8c8148e6f0a9604e40fc858d0381030e3268a431ce901a60e680c300d20a1c37882ab05ae1c4c7418fbf05560a1c16b87111ca619543898e8301ba416a378ca9504621c4c7418fb280d3073414386f1152a0aac03446f181860a9c14d81f50de1040e72981028dcb3fd46cb4655895e3ff2061c0c31f6d065604e89aa8187045406181948393036c0e44195a00a06061438068818708c43898e5b01860734143865516d23d0410e812701be403411887170dca1c4c74187110f4e3c444fe8e9d048a052c05a81808187401414380c300d30b5c246829b034a1c4c82c8e831cb63a7461a86e10cb201a42858194818708c438b86e50d761c4c72d8e830e221e9c0e682871a8a19547a0821d024e2ce406f8b2f209a16740614b2f9e2227f40a58b2f13fa091477c4b3995de2ce4502824502963be602e81808cab0a6c09786549a8b07347e186530d1e41440858d448de30a1c82e82d6839b40d48028ef9050e07340508fb9141d07360e68ef90b4e) (ReplayFast.packedGroup 6 0x302e15282d097ef146c28b821c96b3169c04d81e6969713cc2758640961b0fd457cc2ff0f0104f609e821c935739a433749a9824604840f248af833a02aa456c4b70651219e7a682b7095e394241fc1e903ca013c68c482d82fa32822dbc2170362050a12ec15903cd03ae12c810f01d5040e3288dc081d70a5412e89a901d6169c3a482b116d503ae7d180eb04ba26a445788ad03ea00b415d82950e922dac2db81f302be1b0c7d38b591696086c0d8860509fe165408142b1856e420a12ec0eb15f23e8a081c19f1db903ae0878b67052a1d247d180eb13560a5401682bb0e923d042fb82210206219c04d8d4d0bee0a44323802d01063ec4246882d1c861d5c2bd821b079a07bc13885dd03ca060c67a81a705620972075c2950e9200b415d8fa31e9e20fc7d8882d0d9215ec35d8083005a086c13881e503d2405404d854101820f342ee40e781d6039c0124afd8dda014c0f14af983ea0a547938f4095130abc7f249ab821e20fe2d38b69134e20fc7d842b196d20ac45764867852a0aec0f48271043520fe7c48f4c8ff3193c7ff46ed83d2078c2a381668dd3125457e46e5907e2fdc05a80b91a011b667418d8a8b5f0ff423b45ab85060b5a1c1c1b11df6085a0f9c4af056e075672981068363085c292821a82a707d47e34069a02609f2016c069005a0e0c0a981b1053a19f40ea828f0106064c0f9821b03de07d437290710e0e192458e439189320e420d8c153070601a414e802d0e9a198c332857b093206c40ea41538706054a1c8c5990cd10e0e034829d005a1a2c3a686631ffa15ec2d581b10e920e0a0d8c28f0106064c7dc901703610e0e2d5802d00d20a74345866508f2198c2bd8ffd0206296415a83910da2043c1c143918206291c0428735072116ae0168069053a1a2c33284790cc615ec7fe874d0206283c54080831f723f7c364450f829208fa112c56b031901a683d8068829f0aac16b414d829e05347a141f3851e1ba40e581aa817b0ad43cf406996320a543a4829500d2043c01681031e2a3e8c10d81ef017a064c14786490e0e1a4436186d11f623cda05ecb6b1f6626ac83686c280d3040c08787f8805b02f4305829d044a00b433e8ffd02a60754147808303263ee436486ed036215ec034867d053a1bfc23c8ffd160602847fd415380d229d2016c0bd0c160894081815303aa020c147860b040601a458e8b0d1f32028401641d5820601a4519415394ea283c54a8a89050a0aac83540bd844a2be2016c2b50c92064c36186c91d06390c37787070d761bb438981d503a2047405e81b1035616bc2d5804702de143c016812d0db202c40a981f31816219c7324b599f622d6258dce6b0dc12be6081820300d22c6c53a8a33091a3ec436186ef1e32404457c80a120bd3c665198a7503260ad40508f56933712541d54225821e0892372c2ad056a2bba112cf190c160a547d186e5044a1a047fe8ff51fe6266c4c984871ff70f4c3ab4ff39f723efe81686c2844b3e8c372860b052a040c3458ffd05c20ae404a8f1503260a3c0418cfd1fea3ee436186ef03a241b44d589750c9208943834fb9851e3e647fd46e59f46182c14a8a8901063e6436486bb0dca1a047fe8ff520822a02372cf990d86394c4b38a95056e1b927d1c10314a93c660878f189f13390c3d74f4f8bee3d0278cc2950e923c627a0d03b1f613c6678c85f702063c545b38f412076416a7a0d06d0f323d02797d0170355301e36886d30d221bcc6034f198bee040c78c47a58d9a1e9278cca9320763efa78ac2b3056a26aa3a4c2bf0e91162e2da858a9b630abc82e4d5f88de118420b47f9952a259c15b87f8991f02ec6474d3b8d860ad472986548ff32a4c54a89670ff23efa69ac53b211d34861e98d1b814203023b4c7691af23cbc65547698ed205dc0be8d6896eb12ac78c4b3984e2084c0e048b38c963e4404c84bb0a86418a0cac0b51941040e12c829b02060654097868b0b363c541704855996236740b78d828ed332540b88c9a8b830c54776803d037d0656081829b032a12e615d81af8d160b820cac10f02060a6c0ca82bf0d020b820cac103035e252414d868b0b363ff4170826b057207040e289750272024c0ca801502c106be25c81ae8b6f12bc15b81f5047e186c59c41af82060a6c345859b0e9a3ff4170826b05460ae40e081c514d62bbc09c8eed013a19546928d1b0dae34ec0d78d308973280411184b90292058c7a7854110a912e60ca810281f3021407c419585361a2c2cd84b905c209ac0e081c502723494548814b1a41040e081819505763eda15ec293186906560818195057e0b2c08a4195a0f6065458c41cf852639b20cac10304d20a6c0ca812f042d065608182b9032a05245b3829b02c63d3c2a082b9057a0a8c13585c11fea1da44a48a051f7216da0cac67102060af415c82a304d62d9c14d819514d625d457786550da23a0c1498e9d039e41322e0ca9512ce17043fcc6c31ca61b922e0c2931d3a073c82545b785263a747f981cf80f231320cac103057a0b74151826916ce0a6c2e081cf1a8216dc0ca8a948b6f040c16e8d9d02060af4151826916ce0a6c0a58967095e3e845f341cf82060b7415c809b039e16dc54a41cf8136040c16e82bd05720a8c5b3907f0136052c0e745c193862524502903f0ca916de0a5907e839f)))) (q (q (q (ReplayFast.packedGroup 6 0x10fc5d44f538556129c7a9814ea26311b422f8414a25f116c20a512d88ca13626cdc4911b361362895c48f1cbd3fde14d812f1fed44a60fa821aa24f166433e8660a24b0a643458ffc9eab14fc1934edd85563d522c7c58f1db9448e2cf86070cd13bde051896e9b7b0a2c07d41639b7a0d441a28db68283058c0b084e11ded04fe09f8141001613840b3506b8e360b6207cc48b01f12d561428b549f97067c7e541ff83fe41aa890c277004e15ec13281c49e4726a4791511d850a4472831c0f320c53cc62508f31098943c687890c1069332ec1a48cd8a23f0a4432b5101851e03f24a6c4a1094625325aac28f22012cb65aa8b33087e2cb25aac443088a2d5288ecea301f93656653816f1b29446e25084a3093a2692854c09d2151446625084a31199415e04e9056a22f43142b651158ebe131a889c0150016024285dd0bb098d44462a684fe9fd70ea47f54de390d210f26e5c1a10af136f66de83391b9536ae6f18ca902fe36aa4fac9f513c210fc4f149f5888a110c4fa50b3a1660c3a887c4a10d2544361428692a1e732ec8798cd8866f32ac65183371949442e236845f08313cc6798875c9e7f128479f510989420aac34950f5823e43d2823c29b0382411c0e2510785561042882c47f08fa27c2881c27103ea4052880c293146d43fe1c2818c9e2f024c09c8f171a8543f61fc80eea19f07e486750fb86a238120a9c0f102a543e62cd8d968eaf12043ab50f7850a03f2878d0f11c1e0ce471250f582460702879c337198d43c61a283511c01053e143814ea1df148c10e50ed994e05cc6ca50eb8ac61aaa874c5170a36086286cd0d91249439e28c8312962311fc23d8b109cab39542d550e59612021448e50e385563792859c03f216543864ce843f13412ce614d8b38a1bf2d9421f8b5ca1bb0a747b98668a1b7436c46150c5823e431286dcfa7118d43661ed892ca1af13a427b85a48367128c0d98104a1ab0aa416b50d39a86024a868c60d0431433e3028d1ca19b09a468e50cb88fe11f449750c99d92105a4fec9fd1bf5431e5828fa7146943160908184a1873a0c7d350c19c3a38bc1a28ccea17f147c1864feb8a3e3faa855c9872156252a85ecea9006542ee3678106a173128c0d98106a16f0aa472b4eb38c9a07d475950b58a46183a859c29b007a3fda6ccd0b31b1e36640bf8c9aa16742cc6558175194142ce0bb81731b5942968528b14a16311fc23e8996a15f11fc23e8b06a03f3a4480f827c9f073e0c499502189da13843074de5850e40842414d039bca340c0d48d76a15b128c1548950a15709144bb50a9856609b2853c2a7046216ac4ae4f25855a3c925a1c47f08fa11ec5a150a5887e2c3a851c4f909de190283fcfa71d0a16aa78ac0f11e2935667648f491ab20eba83dc4970d46199260bc2931d06396c74e8c1700f241ea054d07f015213fa78ac0c904f908de78a89d3139609044ec40c9846e032238ac2a50e29081600682048bdf003400580aa816739ec2f78476815302cc01080a88403080413e50a19e123d243304d0599f6321c0bb8d048193032484e509f826a061284ec5f10401421e25580a1210d03fe14580fea13704a44ec40ff890e03fa32ac2b50ca942667848f491ab2354c6e050979e123d24331509585020a0c50e5093850e19624e8c54913a1424615782b715dd423e0c982890d21421e2d8904a8a1f0a3432d41ef8da21b4c34886f303de143c0e84c3d853e30f2116c1f1054a302c37e822ca0cb41947f25085853e09f27d1cf370da139b67d18e6ca10704cc0e1471584821c520c3c133030d41fe00f80190151005e00e8017015936c66d88c34a0f715ec0e145f38be60ff41005079853e168c7358e88a0e3166c73586629f730aec14b8fb8a0772c6481d8aeca0db05541608e9a93570aac4d5506b87fe17d2115c1f10455419e6588d0901763782115c2410455418e32781ff04f9260672987a713011e7e14282d68e1b1c343cf5061850a419a73ec1f1048239f282fce831ead416e7ab8e971e794136098818e9ccf3cdc733504b86e60f4c1e450418262023c0e1503f8b32198281dc241158540b615282ab15dd405e17682f11ca21dea41fc263107d404e2f4863ca02314fc27f47898ad61e220ebc5f703ad081600580ac835708140d54fff8da23f927fdce531fc13cde1498f369feb0fe41fb82009fe7026c781469f8196033c34f4fe1856e3f927efc15d03c53f1e28d81449f73065c74a87ab0da22602107c2b720b9075e093820e83a7075c12a81d29f672be423687008e2b1c541174d879cda361c7d1c20d0dc13d5e145848701a203ea108c48d01a2084274ac293091a3a0c72d8e9493030adc4c04f4f855e3f027a1c4e10c213a5674e8e950cb13b3601f8ecc9e6f3a0c72d8e6d04161b8273ec2d11cfa083a793c5170c213c661438b1b96360b4278acf15153e091c5684f15848609145524efb85760b823d2c48d05261e9474e4e6b838a070401d8eda9cd3007c00880929a8700ec10b40c38cfa030a659caed16d2189c5b045bf9a1a32cc05a8d42835b0a0c0d6419599fa065469742598b7e3f82016c02d04b139960868e7b2051394601080130121365e14e860b092e19a20d7cdc31f3103ae15b8d96805b00b415d80eb053a06ba721c30b0f01370624a83b308da10726a6c32306d9) (ReplayFast.packedGroup 6 0xd7c5c68c7118a600ac0bf804900c61acc3ba85590a0631cc2ea8c7c874309e413383a1073e0712280c3e31dd90ee61498b2480c32fc45f4402996f600a41dd914500c215346004061805201842808c0080c300a460083bb0a4e0bb4114865108e609ec2348461023e27445fc8be9008e1d6c60e4029877645140148c0d0a761b8a014cb7b0aa20ee41e18229009228ec5e1852d00c200a45e5452d87720f0c05d8bca877315ec1e683bb228a0ee442c85450bb90ee61dd914507720f0c1dd8ec904f2099c0e28079079a4514114864b0c9a0db42ee85bb147627044f389e9091a0a4c07e8f8901790ee629d8c15077230021ddc76d0a5a21641dd83cd06de1152296cbfd077614b41148b7b0eda21646068d5d0c521dc4298452d982214b41dd83c316fa14e45fe452d8eda21641dd83cd06de0eec1e68b8704520f0c4ef876d10b22dec08f8c0d182205dc290855287770eec3b6441d984a09bc13a853d0a8231644b08bee877721646068c050aaa0eec62285cf18950eee2aa8c05077614b45ca43bb8aaa301420e83bb17ea315a20ec2ef0aaa301411486510c9e047c20e852909fe14942a88a3b0e4110762a88a3b083a140c1148e9f05de1944327811f182a30242a28dbf09fe149460c4555980a10742818551045214ac3b68bfd16f62fe451d802f0aaa156431487750d6630245fd871d0dbe306408f85250ec91556295850304521552298c53117d11db61dd8c008ecb2e6c5e0441d9822175461043bb93c21b8c1dd85cb18410eee60686e3083a0eec5dc441d87861d945f48bf108391b8e1dc8c148a730e245cf441d97fa1de45c383c30dc610741c389ee883b1db428d85390ef208a41e1811f17221944327846108de10746358bd1081a20544f549e18ef230123b6c6e30a1a14e401b87790452303429785590eda1dc420486291d6e318a371c5390ef208a43718c69179e319c297876d0812318a371cc4d0a72357c3bc831704520f0c371855106ce2784204840d18ed1b8e29c8d5f0ef22e1c11483c30dc630ac20689e1102a30441e186510c9e047c5be8521175a27ae2b084fe8dc70f0c1c489eb081a320c37185c5190130ae1e18c8316fa2eba5e8c9e1080e318a5e7c5d118d92f2e5cf8b7d18211b8e1dc8c848a732f345e2877904520f0c18b846908de14e421e8bd5084a27fa29ccbcb10d22f043718539179e1cbc3ba8efc8dc714f43714bcb88422f2c327864d07722f442a1863a8ef331346158c090ef20c5c6208c47189e102c5e34c4f88de118420a82290786313a620cc41185630242838c55080e2e5a62ac46f08c2105461583c313f131063bc8c411856302418b82290786357c5e78409189f0dac4f04c4d8a4a2e42615c77914751886212862104912fc60ba8bf892c308fc0b9896097db30ac0bf8b929723193c3258d5f0c1d1de62eb8c2084530cc411487790efe451a5c3c3c308e611841d68b7d075527564ea8b83189e0d546294779970e2e445f68ee50ef12fb65c383c317222df4114847308c20eac2eb914897230f0c239846117223b241d685d307652e4613c826718992e1e5c38229172231541a1914a970f08a45c3834522992e1e8a98b828ef31de44eacc05067630223bcc2291801155e2ab877918a60ccc6314779868e0cd46274557986e30ec19d8c3e84532e1c114850190b23032114d11106620d5c1ac82290a0205dc2ab845517d9155e08f85270aa72e6c5f44501987e45142a28c75228a14a42ab877f07020f0c76481a50ee21de46f38c051f1a31ca114d11105de0c5c328847304f611a4230811f0a02154c2818b9b13a22fc41e1826f04ea08fc6138c79045227525c3d1111702149c1e183311d9221645c8827904ce45645c38f8d22a31d540e25111a2220d34604511190b245445c84859823e146c80843c390b20f0c198845522212fd62e78c5c87870f0c6008bf516f621640c1816b023e2e6c2928c0d0e4300bc60c84db18121c843b84bf597fa0f0c42c811f17e944461e18c009abb00bc75b4bf58a4e30045cdc6510c9e0bbc888452d8b9e2e6a1e1cb7b10b2060c606816b068a136c42c8bf5228a056c0ac86510c9e149c1768bd3068a14bc3b7872b0a5a108460a83c31aba2ee25facbf517f91916327864d0a9608f4322515b970e45661a98b8c90b321640c646e38c9e193431d863d0842088c37148598ac621628abc4d718c5216608f851b2022194432784ff22ae30743268859117e11a42378627087a228a42cc27504de08fc42c51578c9e193431d80e50c791b8e3718538a023194432782ef2021455629f818c97eb05ac2834bf197e22fb45f78f8d17e9454e1a08b8ca2a30d3c638514f8a06155a8a6c35918a5452e63883451719452662e8c4b06722e6a8a3d147171a314c19c8c3ea28f451c5c08343186d451e19a834f1705012e612804b17d54516328864f023e0bb429384fea2870f9404a85cf1a114506291912aa27f0aa42518692a27b027c1ec90aca2771c4c38c91399d06396c387913789ba1b8289ad135226e3332711d1391c4638a419f8e369c470d0c1aa8e22a273337c66b833b19991e0e3c18e231c060d1c7144d67840e08246b351379c060d3c7145135a26a337c19c8e14a26b0cd41a18cc28f071e0c70a83331c6d1e0e18b833b226914e629c8782a26b383419a8e22a267)) (q (ReplayFast.packedGroup 6 0x201e15485aa9003127c26147f7805207023facf631f4d1fce7e7875e8fdb047446047e590ee441c46047db805209e413381c082133a1c08447d38902128420884c7049a0adc3af87b51f9e1fd23e0c2a90f3d1e0e14387028ef31204142913e8eef0474422476d823a1f7a393c2c90e4d13be33382d489cf0a9c16b4337987a405a0b2c3d1098d004e1d6867d00260b3c25e81151f22037c06e90a2802713bc273801b002600843b683370eee02ac3bc87830fca1f040b287ed01420c6c0a28bb48fa302843ab478380360084055809f0f821e0c40586a90da23a0c7b688070f930a5c3a447c1857e1c9c3d9c2630e911e0e3a484ef003605942738013052e050c5da477980861dde08788708a031b447418f6c866f0cdc280856b10411406171885a866f139c0098749052e0a540a383370ad6063a19bc749052a0a6417183370a02220a3b6c7c7023a1f7c3b2c2990e91188608e86208eb704744004731853e166c3314615853e3c8225ac499096913e627384f90c221854397c4970d16166c7a847278b7a07a2390c59b1e151c76345874c8d9b050c10e42f385da0bcc24b84168c430f643ef45fba0961c8c3614557813a0acc76f45558ebe396c79e4553848e0b6229cc245181513f61ee84c68047008c17782ed07ce0da2269c6cd1f1d12d617882ed1ebd0eb608e88b88667124c259867f09b1008e17183ad004612d4199864b0aa512d6078872680470b8c1d6802309ae2eec01184d7177a0cca011c4d309fa008c00d8013004202b435e80ab1cca192c28143ad85c614e41d688831e5a1a2426c84b50fe620a400d80210f9202ac728809f010633c22a9c3ad110514e62498503823a220a268cdcd1ae606a467f44cf85762a1a1dac493074712c426c42e385da0bbc1d1816305c6175c89a43a385c6133c2eb83a30769133e17682ef2269133625b847687470bbc17683a307770cd41a08cbc86370a543a442e385c60c6a1dac2ef05da43ca1d1ccb7069a3322199c2f105e60ed218dc2ef05da0c6c65d8cc70666333a18dc2ef05da0c6c17782ed1c0a0ce470e43a189460abc85d411d899a04741d082ef05da133c1dd83a3079a135c3ad833518b5133e1d082ef05da155c1e684d70e620cd462e43bb85de0bc417682f30aa61e0c1dac4d3099e11da1d0c2ef05e20bb417983b5079a1e0c26a84d10aae0e8c23b411d85da0bbc08e83bb0742133428183471b6d140e1778dc687431334176833b066a36e2171c2e305de0bb41d043bb87761334281833305de3722281c11d1ba913d61a887f687770bb46dd43a186ee32dc19d8cb886ef0d1c19a8cc486370d2c19f8e0085c70d3c1d0411d85c604743978898823b133419883e88237046c08e869085c70f3426688ab088a13243af8e83039e396c37084050bf6033474e80311a5a1d84399875d0776416c246864705c6127c384837306ea0ddc27a85030f821ecc7b585870eee0024002831b06b9140e72d8d2d0af63a0c74e80791dae1f6c7b5883289eb210c26688ab088a0eec27e84f509de139c27c900305da1f6c0508d468777416c1e6850307761d7c2648554899b1c7428083ad1126416c2aa43ad91020eb428086210a72004c0108093099a1c841dd88870fa202141f384d51a291c8626984d51c6d133626687208eb7317c26b8c7a8e63455c63e47218026008444083ad0126140429c88870fa202141f38ba31a2a2e942688e7a899b004c0108881075a024c310853907761334390888c899b0bc41798ba71a22133468b45018a021c74455472f85da0bcc3c0471d8a72123416d871d111a2204176875f1d06396c74e8d2d00f215ec1f183ae8e3b188438e875f1d06396c74e838d1a591c7629c848d05b51b7e0428f0e8c4314e41da848d1156188429c83b511561b7c03c8721091a0bb4446871d075d1c8604287da8dbf1b7c29c83b511561234310ce9d1d06188236fc7db010a1b7a38ec57b1a5a1e8c38782da8dbf22041f1888c8c431d7c16d43b58c42135c26983b48c430bb47068c3b1872154a1d6c3e1075914e629c88808ab30aac16a43ad89220eb22aac7d3005a212a2a9c4d109aa39ea29cc3cd05da0bbc1b4453185263a0c72d90511d3914b61ec83d10f99140e7418e5b039e1034370450185da0bcc5ee43ad85e20bb47bc83ad0af60f0e03c86f08777101c2049052876b0bb46248c4b099e39ea1d0c2ef05da0d541a18dfe866f220c43e905b108d092620682fc8477058c19b42298c1644a20bac4171e66106201cc03905f5012e01f80291bb63bca014c029180a0eec11d835f04760924025852d07420f0c1dd8ecd0052451411485010406099c325864d04ea100417f81751402282450391050942131c7d0875e82eb05fc0ba8b7117062ddc310854b173109261dd823b06ca303211dc3bb0a4e0f0c764827904ce3d848a8404b87420f0c1dd914504522dfc11d8c2910b214f42a08365083a30cc0258ee70802092211dc3c30776149c114811f16fe08ec6128b9b06be2fac0bb89e484770eec5e28b7f00560e8429382ed0452194432780490a0630cc11d82490e621cbc20086b50eea3bb41da8063073e2fac5f68bd31b2630b2281c3bb178a0e848a282290a0514b61dd83e507ce1dfa281c54b17d60ed40bb8bc287430f0c1dd8ec907422f341dd8c27228a14a4114877f06ca) (ReplayFast.packedGroup 6 0x67c2c748298a2e1a9a410cfe1102b1b3c16d46e38dc619da405c6350c5e01823fbc4811f2d1fb60578cec8fbf128c82b47cd850e408a1b3c19703c63a3c1b381be8d8f0a1436384f88f1b12dc33947859cb639e432b4771853a19923b1c4b3092619dc37186788eb33bdc35441b7836e06e413e472ba00e362a371c5430dfe15cc10c44ff89fe15cc30085a48db701444bf46178bd6016430b46a3850e4352350c47b0989191604f837307a62ffa31bc4b11d6918b63208eb30c7516562ba806f06fd004e00990dc8303004c0c0458d8026407a2adc01320f5039e00980e68393004c0e442598026096229bc013205114a6009901c8a2b004c75d4509802618da283c0131e45025e009809688eb004c23a44ff80261d62234c0130b1911860098e8a888f004c7ba44398026165220ec0131ee510560098c2e880f004c351426f802618b210cc0130871018600984fe804b004c012405b872a13ac1bf403988fe128435040018002101c5fc802902f62f62000c06108aa0184604800108de11cc014846908c21e1401c826f00b6186c21e8b3080b7018400080290c9e19343b18be4807300a421084250c8a2f92000c013080e018401c826f024200a4328864f04ce11a4326827508de142410c852309fe085c294854b0ab610f43b886db0002272455a8aaf025a056c01a8a9d0c4e2f52000c013080e1424030826f0c9e194409080390432148c27f85290ab61dcc4a9876f0e561dc436d864b005209d413382170c2e100423784690a9610f42fb8c090c9a105420e8537084a00044f18b351666111c02d815908fe447c53d87df0f3110766128207179110563fb8c328433202c014827504ce08641378ab0807330241378407082a1fa42848039184630dc0bd8d550ee21b6c3c68bc6807300e4612841d02fa2dfa20ec50716fd00e60bd8ea10072141c60040398a12192c5c18b970a2a355410187710c5200e42008612882b1154030426f880e018460483410fd901862038551184200a413c826704ea01840c586e30f9a1054137881516e62e345cb834d1702148c2ea8755042e2dc45c98b6f038e107240ac02904f211cc133846908c209d4237835906a22f8463b8c3f0a4617543aa8217179a31cc0e38ba7083b081c0d489b2882b309c1ac8b7e84df00a413a82670bee08642a8818b04de2dcc5c68209068210747318b8284df00a413a82670bee08641ac834517c2314c20a8e6304dd1b8e20385510052062c03089e488c7193c230864b08de18443098523082d1056613820918ed09be13a826f047e309c5f9841518f110765cc802916e62dfc137827516ee08fc20ac16d08c5101e6068c2108de192c32786e31e4e118420e8519082a175c6048c19180a202c5fe8b7b080e0d54556441d80261944327841c8dc7004c328864f04ce09d4874841d902a404427f85d713aa158c371841d170520562789116901700a44058bdb17c6082c5df480b941608241068bc4900700a45ec8b9f035230423fbc02917ca081c5ea47f580920d0c6b247ed88aa30023f4c02917b11f7e3d380bc8f9b456c1ab835918c51b8e2e585d70dc630123dcc53d0c751ed6327864d21150b6e1ec82da8f3f0aa414284810f0740e407e477b802607140e0806b13091dde00982c1032e07d473a905501ea44846a18025009a3f7a3b6c2bf11590eb61388263042d0d9e009852108e90bce009809700650bc624082850e05008e05e8e4f0d51006e140913e8027008c009801b0229004e1d682f300250b8e142848107b21a4a009c1111156037c171811106ce037c00988ab09020bc47cb87670e361d6e155879e802722ac24088a5113a10fc45580131d5e2ea2009c8ab05e20a1400980fc86cf04443ad42f1803621c2176c2ab094211fc3c1401380f20bc417680130fda1dec1b3466789023e5c33384f88eb7004c45545cd8b623cc2296c4b30ce513e61428558823b0b1433c402185763a6a00dc01b0042044c4558013021e1d6c3b687ed0eee195436a87af0179008608e80210b364494345873109f20a5c78b8ecb05c1141625084fc8a071a0428242ef9af232ac0bc8dac823b044c4558481021e14b41e6811311560bbc3da811d09461f7c3dc90170fea1f32177c2ef022622ac0878f690fd10bbe087852d079a044c455850300260bba281c52d079a044c45584a3098e0cde0f9875c85df20e440184a31ec90b8e44c843f1145006e171852d0bae006c15d833700420bba171c2bb066e006c01082e305df3bec131810f0b990b8e34582ef05da0dac17185028fe70afc33a452d8a5a44941d647e583523762296c3ad0d163784089852d11551f8e15a85b101422dd2350c6a10cb11f4e13c87f68f8f36546ba43db805206fa1b3c891010a1f8a19bc337004622aa19bc5a706ce0f6c24091070b4e0cdc1b383db0fa61f1c240885f09421044263824d0fe51f1e3e687e50f8d1f4e1ed8367066e169c3e943db866e14b21b3c80b00260cdc44888150b96004c17782ed07b60d9c44243db85de0bb41ed84f59bae13d46dc481580260cdc44883d11bc2202e00988bf0b4e0cdc1e6880b0fa7043c3e9480b866e0f3400985a7111a21c445f87e588fa441a310c12919e912d625e83e8866f188425a85cf066d188600986210b4e1fb4240811d08221f9415b810f0eb518861e684b50c41))) (q (q (ReplayFast.packedGroup 6 0x47c3e34817986a2d4a409c41f1bc5060609c8180901f08e4119827c900b015c40247878d961e1a406c46515f11226244837308b1202614284810c311f963f28d00845b0a0411647ad85021eb23b1c81b0ec51f461ec87d085bf125416f41b7805206da290c6890a4109260789076806f00dc124452b8a56453a402c0291da10e8e24783a2877719f41dd47ef852e3bea139c2c904e508a614e82288b2b126489145178a2e352a28ac26b0a290e6e1cd8594829b16447ed411982320532156c2ad180d08b6120822c8f5b0a9473e4779851639b23b1c0f111651d5e85f90b28e4309a4881422b850208aa371c4a515b1145613c85148cef12dc40586768a0712dc14c82bf0a0517d60fe85f48a071a0437185028deb19f47fe43c9854e113c22883c90dea1cfc1278fc889df13bc26247158cfe1d8a2b8c64b210914a614282a909461de416b80b71cad117e24082a3850a4422103c12102461fba0e3c29f0e41006622f864b00320a7c0e38e9105f2290a0e3c1c705ba14a441541c78546081c16382c30e2a1d5c00c829f0246047c2cd81c700f222ec42080bd0f5a1aec2b8471588be214c3ab88b1005a2124432828104820b4438887a70e291d5e00c8757057e1a04129475780320a7c40d82068033004400f809100311c5605e883c8ae30f6468d401988be229c1ec80191ed215c43ab82850902442441b881b1f220a7430d882301ba1c544124019803220123abc45f114e006433e88050eae0b8e25082ab05c5201622f88651ed2209a3abcf69106d15c61038019a24a0062103c45f022900ce1458c34803343140d480190066117c32581210246047c2b8811519e633d44168817101e201440983dd0eae026c40e825f053a078c4068809040e215240ece9110360a8c40b880f100a204c40e828308fa443a22fcf2d0d1214a4862880308be342242bc4b30cf1212e15490609057048c08f8299037e06a23fec47f0f991fbe164884a8fd70a4c3ddc24505a90e7e2218ba884130a141528209163508fe2fb912a824b049431d88b5047e123427484fb0c223794895839e8c7722d409280e502221fbc08f848d041237922b8c083010a20aa092c125022222042b8863b0ffa1fac7f287ba8ffb1aa43fe463b850a40ca2b8c2a9054e04443f5423f855204443fe42098bee0872092c4f109f618ec42b88bb0556227c2538125094e0aac14281110ae21ff2092c8b50242049411f825f058608243fe884f1f46041a42bc8bb116a227c42b86271ea521de2598876910312cc7ad487d850e3a0432b48778d063e6a438c47f0905206e078881a90bf03ac5ac8f4c90b7126489347ef85520a943f74855854e3e92425c5bd03c920c623f8de4903719341658e9090231c6438782da90030f64400470d8e2216aa0d4c70d0352097c10448038242047c42a470d90621c340d482bf05720aec151884f1176215c42082890c9207c40c987070d863e9c89288888e1b06a441882bf057222d442b88bb05220aec42788410326191c15181f10e190b7e1f18fe8835306a416f88310fae000427484fb0c9618442398011003e0244401808321ae2ebc1f18701073d0b7e0d482670413049408f82168353048c09281a9053220420d4c83110360b7c104884b1a12047c0d48d829097004400f8090905b048408f8cfb190e05bc67a481b82460494408c82d04f90e7e45a839f109d082610487d68f8f35bc650816f1b1d0e7e2fe88948413009c74884f10032212c86b82090ba60e7c1f183950242047c0c4876904762042104c011003e024414a8121023e43143e38cf519f633f40b6880d103608243d247c7a18a048408f845f0f8e02ec6508c9502da326a425c2df1be520b60088019003e024401942f9852e0044091811f003e0be487a458984820b622c2ce5b1d060a3479b8d86842307c4108457387c21362294c011003e024461e8e688a43124c7cd83e50b323cea283d0b705b1117e0418804877716241dd867908b6119c37f82630af10eee12f826b0dfe117c2bc40078a12001a1bbc6350f1909ce2de832882c7182c72f413b8a7e39c204bc13b2242212c15d9055032e0a541398d430a0e0b8410d8217025e172c04b8377023e1ddc6958c1b0b0a1d245048d2b08d611c407881631286189c21e894682c7169c0e6413b90960aec82a8197052a3a443fc81630776393409d803b08c2141a1ddc2bb052a0b840b181bb043a065c3fc851d08ea171c1dd810f1a3111d60f4847503c50d9e42286ec82c7212c0cb82951dae06fc1b381630272148415d8ed1004215cc29d85288edb0f444634213855e2bca0b1c84b05760a547488197037e04e482a8e7f1cea0d9c37685371cde084c76b85210ff20b8441684752012107c2a5876d0baa0db442d8dab0d161a342ce831102c6106c42f8f8316862cf44c689810eba0b6a42fc02d12451db63b680ee90b717544f2859d0622058a416c2bb052a3b5c17085c700410d9e14a819705761fe41dd804d06cd0eee3d8804f00410dde028805703c5058e0b190f106ee0eec65b42ef805a24e20bdc2ef10b605ec416485b992a21660bf8d6e90970a5413ac2750052085a423c1e9135214da3e9c02904f21f4c0df85c70a0d211600a800b0125210e32384850dcd20e6153907e90670aa481990568bf717ec61a43cb894a0f5c18c83ca8b1f) (ReplayFast.packedGroup 6 0x17ea287c4850bfa143a3e7c2c701e2167414d81971f523b5c3fc87db011e049482a88468f9738fc74e47c59d0e03aa3e1c4d71c2917c6118814f151d08d60cb82c701e2193425d82730b7a403413e8e9b0be208d432047bf854e2a3a3dec75f0ece3cdc83547b783e23c92360d0870d8202f23d1c6131bd118b63fc862c8f3f0f341e1478787b211422ffcde70f0e17fa294c5290f3d1dee74a875e8e7f25943e88956855b0a440c982ac83df0adc3248655013a064c78f861b03dd01b6036827c8c7706a431d45b189420f441b986a9014616c44b7471585560a0c83a46dfa0be1d7a30ac12503d115ce1e885b1220d11961499108878b3fc416b43bd9e1240ba194c197058239d479c87f90fb6057c0d442eb8d160452174c30b1b810b9e33e861485cb0c1c7b7425784ae037c232425784ae0f1436f88a1093a110c43f82e911161cfc17f88b7077a119417282e70cfa3e441978e0285d30f1438a886f07a215cc3ec425788ca1c541e284810ef613143ae82570652037c43142578ef60a141e2848105d60ba412b8ec08ef7127c1e2475b8d861d743cc8e9d20a2131a39fc2930c8e0f1424082eb05d21c24361875d0f323a7426386e10cb201e41e685f70af63be2232c4650ffd1c56232871484af095c3814661896e097c13286791efe111a2bbc4b707ea125c32586610dfe181c12f8265088e15dc33c473b8a460c321dec3bd117911963ec83c509020f642324715821e1ffa1dec715078a128424082eb05d23df43af84c70da21eac08783bd0ffd1c561e2848105d60ba47be875f0e2a0b6c3e24715878a0bac1748f7d0e261d6a385c497015219821e2c3c5115110ae14c86810cc90ca625282eb05ce3ac421542c5858a18c419443bb8b6a0eea0cdc19b03323c1a36fc8a1087e225a352c5b906ed1a8e2de906c878b044c1e2886e88cb0bac17382e908ca027c25682570e150ef67a683bd01d508fe72d823f0dc114b6344874c882f00641858416878b0f1443f87d902220f5c29687fe8abb0c9c4bf84e100160c4220ec683064e3c7420e45378d121362296c2a908c91426187830d00163b62232c09f0ab9116630d8428883b16e429643e1801a0c421e4ce831fa90f161e281110ffd0f0e17f85090bee406c898857b07861c021e2c3e708b211941e283330f450f1622c82e705d214dc199867f079a0f84351809f0f9612b41e487bd0592208c20e85a7053e0f143db90c30e751a8e154855c8ae70b941748fbb09161b7a2aec2e705d21a9229bc2a908ca1f84256853708ca116404f8fe50da21b4c7418ead0ae6223c3448f9b1ffa16642908467053a40dc03c885101fe226a29bc46505ce0ba41e684ad0fc2027c4be8fe488cb116434486a3095e0b9c1748465079a0f842ae87ca88cb1c5423284af056e19247f286d1090e14da232c4590e7e30f438a849309b2119415b811315f220bc43087779caa3f9239fc6a311151c5622c849309b2119c35184af0c920bac17487cb1ffa166414e90370f7e1f3c7ab848717bd1a8e22c86a3095e192417582e91e5a1edc2458bdf1f4d1a8e04f84af0c9203ac368848b0a6d15ce17382e907a60f1a2aec09f078e1cfc36b80ea88b31a8c22c855d090a191c17582e902261f143bb887b09661c5425687090d860af442e84910ae51c5608987c50e2a1dde17582e9056e12bc4218ffe8abb1ddc247855d0ef60f9c26c84b30f47044c43d477b82261c56341887a8abb0adc257864705d60ba408987c5091a15747f246a3895a1c5222cc48d05d60ba432384ad08b21c6c351470b9e021c2a3bbc11310c11c5608987dd10ea0a147e643c9895a028c17382e9079a0f1c39f86d70d5104ce0998567031d093e05082a707b2127c1e4869305b6093c7a3875c8dbb181400f467787a224ba31dc19704c207ec0e08e8f00760062228c4fb08a21f8a2afc4690ab73abc019453785d20bac3734509892a1b843d18cad0abd14165618b570bfa2d9a281c4c70942128c4d744fb856a0f642d8841088d311f4282446185064422106ccb102e63672096c20d0dba04b2008c0110a05111e0088676800f004400344398022202a20ec0110e29101e008877685f300443bd426f80224042009c011002502ce00880b284b300442ad40e78022039a0e4c0110391086600882588413004429b4207802214220d4c01108d104960088460824700442234121802210e208fc0110839045e0088116815300442034061802209ba012c0110431007e008806080330094008c819002220740d484fb103100463eb8019015206a416788190022047c00f829b0c76024441681150106037441a8825048a0822054c1a90fae006409287d70032047c091812110321da440185d1038206a4167868f1036081c00c81a9059e02a20d4c1a905f221b20d4c8190022007c0d4882701221f0c041882c85bf0b7c2368af89093126481f480390062062212c4251ba5210614091089033431440c483d89621c7a1f9c3bd19cd07ae0f583f31b4205bc67043f382fa05c464e40c7818e0fca41dcff104611fc61238fa489f7091c42744f7854e13c6240881105ad13a624783e709b102a627d84e909ee13c40548011003e045404881250fe21f0c4398827107602747d8808319e21b0c3418e530caa21e241bc47f05b520ae72987de90470b2442b481d8242)) (q (ReplayFast.packedGroup 6 0x172c0c64865959621940e048ad813e02844b648aba1da36a2454cd9d1bde05c46c148a79dc210f2452c04f0319228e0cb82971e562b2a450c10f10f517ce3688e531d06396c3ae91368743258c1d08a688b2310b42c8446f88de17cc13e41878ace061a44fc3bb0872007c2dc878c913b0d641a68cb891370dcc0518c12912b0a4c44a48998146206a44bc787164122563d591390f5d058e24b816291270f4448f40ed88ba3ef2074c0ed01d21e2a3f6c8c90fda24f2448c36d06d6175477681c3007a34a2447c49f0e0522361e889309117152429e836c8eaf0c34291875691130fd402a843c910f0aac152897a910b12640094883893e0dcc1e883c690ff0f544804451935e11444b447778eee26b243dc4bd01be045243ccac91eae2d7243acee7038521ce79b875e90df37846a080b9196121b60428b0490cb00ec69248639eae24ca430c3dd0f1d21763688e530e221ffa42bcb2900662aca42acb131556416c59145af8b5e24d2429c30706d516862d0893290a3416c49d45af9212416c49f40f381e616ba222c44515ce0e844ce484f931e0e8456e4211848208423c5c78b011a006241dc6a911e520762eb8d989037128c4a847778eee267240cc0ed01d20062097c12f1c99202e5538b1f0bfa2c3a3f6c02311f1168649d85fd120916462d08591003d1e2e3c580188fb317540e247d780b611da3dfccd71a9e02d468a478b882a1e52382c0e30e091e0e2cd8e8e8c7b0dfc27984eb0c791dde2fe89728e0b036400c41af84a21f740438299035e140e15c82e0835f0b8c28187dd04a230f42408937035e09443ee8c3d05c6021c398859b05322ce4170826b038a2114869801d01dd140e3ee8765010d06be5a283dd035e140a365c2af09e30a2c83242e3821e021a128c7dd0d16021a0d7c75f1d0600cc55f40f9824a057c0f340878fba03e449b8f2d0d12021c2cc83e51ffa0a7412884f10a4221dc6cd807905fe06bc38286cb16ca0b8c4d047058fb2286c52686d11d0603fa0d7ca3113062c2c58b81af1fc11bae09285de89e31f7407c8689010e0f942908f2d222625fc7118b30810f094437589370fba03e4796881d0e0a1b2c04384f120c21ddc4c847059602260c40d8b168dd724dc3ee80f91e5a207404a888104a21e2c3f644f1948a206c4ab4087968e2694529808707a641ba22fc09f0211100e201871284a3044407ccb61022a094407c893709e212041ec845e89e3094407c87dd126e215433e80c30132169c7b4824f141909463ee825101f224dc278866b8a4a0452151c3d9054517b6142878289e30a7c37a87bf050a13c2292ce89038e149414f85991d1e00ec0cb80f10f9e0b1c76d85711f2a17b4092814d829a007a22fc66b08c2117a171c8190b55094607c825105c624da128c0f90fba24dc12886eb10aa030c08a46eb8fba1bac33e88528dd72d1c3df907f14a509463ee8937053e166c24086eb038e065c747803b1a4a1c9c12846eb901624da201ce831f7503e63ee893701f22c0441d8403162e1664240829f0f0e0b6c539875d0ebe3a3c7298e8300f23f8407e898305161f3c55144038cfa30f441d41ab8dd60a0415381930356423a128c7d7168d03e649b87dd09020b6c3ae875f1d061cd424f8481010a30d401980f91eee1c141b98251154615ec3848d9708062c2a141c2831ce5117e22f8a5290172a348348b448fff0a1c79b8f8a8fc70fa42ee47e19e6e13e23efc28b01f91f761058b628fb70a1441944fd8fbe394c3ae84a308fa13f23ebcfbb0be33a0c3af82da8417082c08985f08e7f211468c46a38af62cba2f8c20b126e17c44408b15050e044436582d70e22394c3ff45f1841624dc351873f0f7e17c43888e530f4e04443c587d70fc602f44b2473f926e0a1c08887db10ee1cfc83487dc8e7f1f8453f46a38d462c5c539820b0222008c4c146a3841621dc49b8a7310162c02105c20b059e1cfa105cb61022a2c5442889370d46082c42782ab10ab3da4529420b88fe213c15582db0ebe1d9c7418e5b1d2a1c6c0e7887105360b641058ac0906b3cdc16c46a3962a214449b86a31ed22942351c287046a0a6c41a82d905ae0a9457586a3157e091c4ff485190a22d823dfc2ab0f7d214639f8937109e0a9c546469f8d3e379a427c28705ae20d641a87188e7f1cfc58a8b61126e21441ec893708fe043c42784c70ebe3a0c7d88a5090a724dc04a881d1a11214649b83d9052e043c427847f0ef6131a427c49b2236210e3428f588d371a6c26f483b9ed228c2413c47f104d208e4118164906b1c3c41b46cf85b61b3c544474788fe131c3a386989057208c234473f962a043c5b08937106a2a3423f873f07b220aa41aca8d052e1d2449b878716c920be7418fb48e7f128c39f482b898e3d9c3ae882b12ad20b61ef8f66902b20543ef478b813e1e2a413c82305b5209669d82bc90471d7c74182bc903b02140418a448f1f128c3c787de90370f4c04f87c490333fec388480b81420f4c401c0850f951ffe4d082a91fca26823ecc7d912ad1f8e7f289a48e8312ac4d5442d8c9e10b2365c2ab055226922c3c5870d3f1b2c3a0425784ae1a7a08cc2570231002612b80088e83095c3a044df84ae137a34dc2570d351f8683289648fbb20ec4c847db85520a9c4b247d99fc2294a3ebc0eb0d522a3a2fdc4ad013e) (ReplayFast.packedGroup 6 0x200439c83ca913b0a1427b469f89020b6a2b7c56f0d3d145e34285bd1b21105e24a841686930aa4456417d8a2e352c28e85da82ef3d2477f85da82df05bc64c8d8d02ee35b20b8c8050691003e007800b01dd05be0b7817102fa327a0b7cda302de338a402c805113a1a6a402c34706a60d5465e470b99a243041a08cc486930d2466743b192b20ec44b846f783221eaa352c4970c021602334c4970cd1167e2cc867d07761bd4385825f0b7219d429e85d88a8719f41dd8f910132150c38542078cfa0eec18e82068aef272c0f889d282630fd409843b1825225220d5c3af07620c2c1bd801881ef3a0c88080f708a606aa0e0c59f110906b60c985ab173a06b20c8c6f70d2206440e04447877619f42bb8805088e10e430090cc840f0eec33e870b0152164c1038122811319f43528088878b0a1415483c48bdb122c2f648ad850a22b245fc28505560b5c0f98710917b15041b541c1853e07022bbc3f50aed081e1038ebc894b12947ae44d387da134a45dc48f08310ca614d83288f770a9c3dd478585261e1245cc2071f3922de2468e44916b04a467c48b38c06048a2a2c545064d178e85f82270bc522b67ab82471d4522ae14b84b89147022c7978fa691433efc7d3489f891643da334c29f0cd2365c73546db86220034005805a8d37381c717834f19a1151636d854508aa079a289c36f0a7e0da2096c51302590c7e23f9092863b13842dc800682a70c7418f869a81cf07d4073829b02a518ce0ce801887df3e9c51541d79b86431a0e0c1c103ae19a2126c24d18690f6e33e873107763e4404c8543023d087e1e8863282a7396c10f40e78c9a0a6c0a981990272039a124c29b032e0f6c124407f863e0c741f7807e913309c4131821a91233e9c473488d9ef60062443cf1112ed15de24b8f810aed21ee1f485e090cb0bd41b443eb87d61c223a3c3dd0e8d09762dd825c905f16ec4174857855626ba0aec02902b91d6e149847d0eb5213e25b8842908f1a1431c4165893e3abc0b2413d8c1a04f2417c5610bc11abe04286ae903b127c0b2454787b2151a27dc8ad09f515ce23e85728913191c244416588fa0592402c67d113d1fb615488868f070a7c3c141af804206ba3f5cddb100914460268dd0806f144401b46178a46185a3ecc29322751f4e15287ea8e7b0b1c42344ff8a3a13fa203c29b080d18ee24084c28b030a7c2cd866884db028c13640898cfa0eec14e8089023e11743318593024610e4812457d87b22232044c29d023e199203fce9d1a5a022403f857d0b021a6a2e0c2a70b8118ce15988988b83160c3fe45ab854e16aa2b4c7d11469119623f84648a8f0f4448a451b86fa372a267c28b1ab505a65aa80fc804321ec26787ef10f6133c0b4802082bb065c0ae4021804221ec34590cb099e1a1408791190576065c49e851b098e1d744c088c88a3719dc7dc876c8403009c100912089f723f405188cc8743396c1d044f5903a22aa267c87b021e00843f687c910f511be05188f888a31aa447c420d841a36d21d0cf29105d00861d0887b00421fba224cd37017232a21d0c8a1015e2284010887b052e350443783cd0e920e82216c09f1a810e8604f845085ef028404f896885bb0ae42164213994a02d467f40938dfe198c24b8f708043008443d809302d30e8439e415d82ba05a4179827c8043039443d82970126133404b8197057611bc08782dd05ee026c272868b0b8e17442ea84810042013c39f85ef08921c940df87d3114606dc7ca909d099e0f641b68317093e131c3ae84fb1302084c40d44cf8902065c1ec8dcf072a13d426784770936131c3af8e831d2a215a267c45b08790bde43d8093012e0aec0cb82970f62133c2a3868b0b9e172c2e38acb038201e4422803b0dda04cc0b583d9090210846eb849f098e1d7c28d833106de136c6ea82f70b81146e1ca831109ea18ca27dd0b105b61d743918883132913960cb829710c91336013881f040315ec754416983fa057c31d40e982ba133a049c0e9012504c632684cc81270f640988201012636a445581691bae158481e413187b221ec049810f026112d61fd8c02888b139474c40e990f61a1408783cd090203a422842dd8d0a21ea100c09310f608041e6810f02620b7440e43a1811e1112074c82101d10b760729048840321ec049810f05ba0f641008da885bb0f640984201915605a46eb85410ada146c6ba8179194d05a60bf8ca6826312044e2878f129503a64d7878f1531024e43d908d012604c42ce904101d104c643d83a10262175c7d5818d02661a2c0b44131812604c42b4409381ca0e8443d80930d1604cc2b5818d1f5605a61c283f502d2014c21e86ab08b613b43088418812712f41f4813310f604c4188800107420fd416e82970dca348c10088450126174400e8199025e09f484e8a6f1dea44bc21e4131801604c40c790eb03090e8625a83a110f60a5c2ce904109f61f640cc8704896b039425a45f587f617d225ac87b07420a5c25a85d721fe224225ac4b5074118ce7f68e8310ad0806422818d040213b4355420185ba0a5c826818f1f56348c04981b5003a08021d0c3a10b3a41042b4c4450dc913ee8208445811a1c121d0c0e50dca15a443d810f0d162d0c34283d91baa111442784fb074115a62b590ff06d20db401e8569062917d631985f49163))))) (q (q (q (ReplayFast.packedGroup 6 0x18d40908fcb0872183418487448db320844724691919a362c4af41c189c2138c0e046339dda0872304c33f1c4911262248dd48a77117479a41e383ce078c29d85148be7116c86445c987c620bc09085c90dd517b631986ec8bcf09c42f685148b830a542e58f1303ce09c40cf854121d2007a009c29d0b320e4424c86090c0604942c785dd0ac6004a212cdeb084a37d209ec21b027a1b722d8c8d11e2223822bfc4bd07b21e7446a40a7814e029416380f1031e15fc0c6458d97163b022bfc1d9026a163227dc92f12790f6e02a83da89bb06743ca448387ea390a0ccc6810e9900c60d7819900621a5407387dd052a449449b84810e92446c241905710c21b4436c8a448907255c298899088fb3e1c49d43c59f0e14c446541998d2a066401880e706360acc240802309f6206c1d0c3d91279066634a80e70331087e7b584a1135d066601088c90fa2256a0c9c7850ebd03164658f6912b900c6062869501ce00c410f81930742268c2e0819912ad0e86153847d050a20e44ab90f921c2223a10fc0c50d2a00c40738193130500c60628031168907464d88f8712bd064e23e821e818b064c06283c50d29031601880c502c642bc0c98b05043e1a52062c0310d2a064c25181d1018a2c3a0e8cb1f160a02242d88b208333207414d83a10ebd064e01880e70d2a064c0e88995054e127c0cc41d183a2265c85882a70e85074604489950ae626ba0c9c0e7130d0316354807d852617ca018c0870d2a1bd4018807d035e120406283f5092a2c3420c85f701461aa485686d11ca60f5472d8711090616ac51f40c58d520a1425186d11ca63a0c72d87110eba16ac52d887109ba293a03ec1af0112008c3548e530e2216ac52e40318dea1a540188023164100c637a8695011200c4240849507ea2c7c35487850da100c604481af1622128c05186a90da21b4c7298e831cb61bcc3ae80e516aa03ec07e8b1f0dc213745678a2f1cb61b84696850b0c8e00c4159819300fa1a442bf81d10bce031237ac69501ce268437a89870042429c38c870f119220dc4d646f5930e120404480210dea1d1e3c388c88e870f4424f910c8deb2334723895e8ddf07543cc46a3890209b6159826c87df0fbc57b46a192b620e44ca46958462299231dc3d91ecd0f7e1ec84c684631a5431d80e712d20a5447c823115160f7c50881af094611fc351839f098e29f41e683dd07862a0a1efc8f909461d1c7b38a83079a0f7c1e18a7c84630a5411881af087e128c35086a38eba1d7c7298fa11e9e07d4536469581ce25a4331ca770a5223e231dc0e70c7625a454b86630e3a449447c8a8b150610fc54681af0112284454c828f056e4192331c4810d16128c14a84c50eba1d7c7298e8311f2047c28181af1e9e29b231dc0e70c7625a454b8663151a10fc545869304522a648448a6c8cc729dc0b18a8b08f644f447c463b81ce25a44048a768b47146c00f41d3853a3ff2073c1d301ce043c53b4231846223e2276c4ed1e85074e08781d301ce2a9a2b4c3191c39130e1ec887e87b70cbc6938fe283a7043c0e943cb8ebe44ca0e9c0e70b46198c043856907b6074c1e585c512322c7c4138b050b3a0b7a1e5c3db093a246458f83d90142209c31d8b050eba16743918eb105be2bec1dfc31907961b8c2d384570d29074e06e8663010e429424083db093a24645698b0f163e0f6405083ed0c8e209c2618b050eba1d7c2ce86ef1d621c247418e9d00f241cc4ed814b03a6169c1df869588b23f8a2b4c10f01ce15a2349c67d0e99198e08780210ad315a448c45ed826e43422e6ce9d1a5a01e435145c987c640622e2cb1508862bea2d1c0e7021e225c48c45879ed628d2239c43f1ed501a623980688a630f747b344f787c60f0a232c50b0b0d103e21f8abc849f0a741274199850a12042f687cd07161a4a08cc1990f29039e08c8a650232039c47c424f8c160e42073c11901ce093c0d7848105b61d7c74187431f7643dc541807909323a242d185f70c162a2c21f83ed081e0bd41d983711efa0f6c54c424f849e0a7433e86f50a61093e1ec88f284633da450840e782322a5c1ec88370ebe1d9c741871b023e119454c8e5b10e217dc18f857b1d0611fc07390f714da01e43e98ff71389047e7b68a108233047c08c8905049e1e1c2d38ac90cfa026208fc119120a0464167811f035e13da08fc49d054e2b1c11888310ffa1a543ec90690bee15ec1e683df157a2ae488590371561046644e8119023e008424082a707b643e425e893d1d8e173208fc943053a1bd41dd867d01323e442dc832f023e198c2e285c91bc2388c1b68892928723b438a893c8c5b132c2f6892c8a633e4404c82cb012a0a7407883bb011216e4316811f1fce198c2e486e485af24ec47685c11259046644e893b054e04640d780210a61046649d82a705ad0316062811885af0a1c16b87190e1e1c4c74187fd0af620c424090f7093e132c34984dd07aa24cc381c2df124914c624e8287090212f416b88310e061a4c38985f708863b1c49285311f5e24b2497cb5d1f322972491cf6d14b523f624e8f6691e7120414291091ed22852408c81109cd23067b48a128bff297c7b6893e85db0aac23f82ed08ca10fc1ee8287093a0b5c6f287fd0e221e9c2ff4801854e0f6434a45ff8a163d4c337861d0bfd13de6ad84f68e73) (q (ReplayFast.packedGroup 6 0x394c09e87dd036603860aa80d701c2427c00c819d1fe604120d9cf4f144d04f63af8e83009a120403e80e5027a092c0a181b2827b1d7472984a3027a0abc08341b3946e239c15e8a2c82f7179c302889882af25e44d88f11134504f636c8a2880fb013403e40eb8026256a03ec07d027a23b203ec07d01d5040e15582f080fb120403e828f094613143af8e5b0206186488f85f70eba04f448c82bb028622644c0893c820704f449d407d80fa03ae09e8013119101f609e893b027a24cc7c3817b094604f444a807d07560aec7c1800f020624f4496885f0ad603647a680eb0606055c2d3809b111905ee09e893b027a05ec25181b30552075438641b38286245a0bdc17b09461f64403417b9232050e14a8474827b04f40d984811ed2050c3ee80e502f506ce0098f6912b504f609e84a31ed6120409e84a3098a1d7c0d9829514b63e840fa81928367120409e84a3098a1d9c38d81b3100e161a0e9c14314a106ce2948a34833f0f0c49240c59e8203120c9c48102f71b3c5134143887e293a09ec0f90026261c4ad8f6b043e126c4214103897a3b1a07cc2cf075503be7b489b680a7107c0b3854106d9003e007804d897a004c34e804d1df60452026c4bd05d5003e1d58053097a004c026869d1df60aec00780e301b203bc818860d0c0a049407c8afd0bda079c2e0819f0906107c42981ec81f30aec2f780ab0b6e050c0ce8721210205ea077c0ef1b32172c1f788af03cd013625e80130d3a014c1d582bb009a0b9418d894d090203e41fa90310c1a1814092810315fa079c1d685f31025040e07180ab020606740f2410387ea038c20f81671026150422d8103079a0db42bf41038326131a07cc01305ca0c6c4a6805301f2234446488d9055e01f408340f9802612f434e805307560aec77d804d01c603bc07c8afd03ce09c42e783830dc903e625e80130d3a014c1d582bb1df6013407184810636026c2f780ab0b6e06740fc83ef0b9e172c09280f902063b24877410386de20144f240f98366087c4a0404d8026003e00785b704d207dc02640ef884a059c13885bb07dd014e1d584bd00261a7477d81f501c20b0418d801322523afc0d885b71d920bcc07285ef0206446c029860501f204f2029c7dd0bee408438f80ef06d6014c0e98daa81df175c1b4856c80a708ec1b58218809b003c07785b7009a014c72544758d0a3bea212c5b704364084005816687df40540f484e1204217bc36643ab897a004c08a431b802612f418d8114873b15fc34b82e48723248c49d42e5937e3da446f421993ea23547b589b883db16943f140138026078c06e80df021607b412e87271ac222620f6c0130216037c0f180dd1ff20b1c43481ed113217a410c81e683db16f40f6424f87de249c7dd8b28844311f449641e3897609ca009c0dd0025074e221843f072107061ec90d88027070408780130442037c16381e283830eac009c10f08ea074c0e080df0026043c25e868f010e17dc04a82c705ca0e7422186f30c1a18140858143024a0eb40f6841f049e0db406d856102cd0b960e080df021e021c24f8481058e0f3426384fb0c1a18140858143099107062fb8013021e12f434781d3012a037c043849f03820e7422186f30016042c172824f897a1a3c21287bf12490706009810f097a1a3c24083cd07d2131c12784fb060e07021cec0871c6e0e742be44bf95d23c445af4391965a24847a08a3883a712fc08782c703a6088406f81e38c7e0e4406a90cf043a042c09b81e30a9e00640ab818c83c7060c0f143ab858e0eac306860509ea042c0e4854f833a185227ac2c7026a042c264c3ad0c2912fe0e9810f08eb037c8188391893e021c2408390884b15fc04384bd0d1e109422184bf0b8a2cf48718b3a884b37f41ec8439048a24621d5c10f0902037c043849f07231bcc262875d0ebe1e9c74184f483a7043c00981d301be021c31f8605097a1a3c2e48545084907060e0820d083e22f2127c4810756131a0e9c013021e12f434780df0de637aa0e0c00b02ce0832009c0dd0025029e5848f111599004e08780df010e18fc24e80a709021bcc00984c507b216c2009c10f01be18fc05386f30902021c24e84c7002616c2053c2c71b2e433c7cf8593021609c423a4013897a093c06f863f002602546ea829d0c960fa42b580a720f9004e14e81d3072207042cc80130c0604941f185d70b1e15142a78884849f043c127862d09910e7624e83d909020e742c644c9821e037c26486f30c1640c2264c0df021e021c26484fb0e9a365c2ea8dd489f71d7c741875d0f4e120427d8f1115a6118451345b18eba1e9c49e858d9e22243a27ac4fb1e2210e21d5c75f1d061d743d385b11eda26f2127c10f01be021c14e83910932093c2cc85f70de613d41e686f508f644cc1f686eb0ebe0bd474183af075601e4889837105ea0f34043849d0b1a3dbc1a583d90db91bd61ec89328dd711ec89983ed1d4d13d608780df049e1bcc2cc829d0722180c0e081250b1e22140e984f50dd51bce04384bd21be429421f82ab09023b1c7228a4e89eb13d42eb8daa8dd71bac86f90a5090211844de462d8afa151c15583d90c591bb644889148dd71bac26444f58bba150427a46eb8ebe3a0c4de8f6d11b91b7687b89128873289c7b4890e866f0cdc262424b8b7a125425b824b0c5e) (ReplayFast.packedGroup 6 0x1d743af83c107d61e12059c0f50305026615980a307aa206a03ec00f143d01b630d8149045901a608780df00da01a403e80990a8e0f6416b88f8813301a4171807d0902127403680e7098e02643af8e830066362c5244099893a120426387670e361d7c741892d0dda03ac357816880fb050c25d864d00fa03c424b83bb0cfa150c04c8f910ec6197c2c985b9221602ca036c069018a003c1508143059612ec326807d01be0b8c06e83db04e63c547fc8d4b033a106c0e48d53060e070425e83e9093a120400784c71aea1d7c7418e5b0192093c3bc806c8193110c2b440c58186050a036c9011eda2862034c10f01be01b41ec800f00fa050c0d682a101b603e4073806d05c6127424a82cb0976193407880dd01921b145a58ff900d209f405981a31a6a00340a387690316120407780c5098d03e616584bb0c9a3e447f185cf0355036e00781ad0542050c165864d00fa072c0f1406d801e12040d684cf054203e41e681b303a2003c03e814305c6127416584bb0c9a03c406e80db01aa1b140c183f7169619040368d35111615ec0c68d9907390746007807d028606b40d982a103a106ce07c83cd001e06b4150814300fa0b2c25d864d1f223f8c0f181ab8b6a171c036c49501e2037406d80d5030606ac7fa806c81f3120417181b301f1074e597878081f3127426387670e3603e20d9c1430366003c0d682a100fa0746165864d039703c406e80c91ff209f46a5819d0ea607220d9c48102860b8c24e807d092a12ec32680f11f223f8c2dc85b50b8e173c16f811f064e31842608e1d1c6a1d7c21386e706e211dc4cd83f70612007a0d6c14300fa06662cc854281f303e448c4183892a11dc1bd84168287043c0a1815981be021a0a1c14302b2060c0c9c3d907a223aa0c1cf69021e060c0ac814307a2003c481891500622434147849d07aa1c5448f88f51f0a235c12385530cce26ac3888713076e1e9c7be84231e7d060e0ac81430af905ee2c4891082b305640a1849d001e05ec50f88ed0abe29220bdc481001e23c45258a2302c7156c2634159821e12747b384810286131c3af8e830dda3e9c23089308287050c1ec810f090205640078a1f051629748848a3482b3050c1ec88fd028723b403e810f0286058c1e6815902f624641e1811f0fee21cc333417b80fa24ec2cc83d50e05056603e800f09860b7c2cc815882c7050c087848108c224620a1c10f090201f4007890902860f341ea892907860b7c2cc893e82871274263814301ba24420acc3cd120e0f0c261404d890201320a1c75d0ece1e9c38d8f110b12247208fc443124901f603e89331ed2293a07cc8f901d716ac476407d81be01f2070c5f11ead0316140875f0ece3a0c38d84e7023d01f606282e3093a44cc3af8e831eae01f2062c0c5001e0b3c043849d087e44cc3af8e831eae3dac50f40c5926e44cc3af8e83001e3d5c482407d821e003c04388ff08e6285a026c3d9108100c67888e490b11004e28a8578801f031402680130406003c01880e700fa26b47c38995093a050a062c4810026182c0268203001e00c40738231018a110c20d898d05fe1a8438e8986818b01f40098203045201340078031093a039c11884c50eba1d9c3d3871b110e03142d58693131501f6101804d00f90316101800f01ce0134009822900621274262875d0f4e221c3af8e8303321a42026c4810406003c01880c5088603841188013009a080c0078031018a110c07082310566004c24e80eb14b61bbc370404d85661274026828f1276249437786591f0e15ec16f892c81d723b451e85f710c23ebc52440e18406003c11880130062182c6cb857b01c2031407580f9039606b207cc22908421714569905903ae3d3a075c203001e00c40098229144e42243498a5c81c31c7400940c58406003c35182308027080c0078031093a1084073801321c203ac101807d801e039c4ad404d8a02410a009c203001e08c401884810026108425e8f691d8e09b2009c2b30842074c85c400f81f20314007807d002601343ee849d01c20f144ca814381d6041622189ad09ee2632075cf6b1191031603e816307ea003c00980e101d61e5c2fb80c5119103ae007801301d6050c4c340eb81c201f40b1800f002603ac25081d1133103ae1e2899481c303ac007c013097a290400984bd022a12040a182bb052a01340c987dd02f6041400784a300fa131c1e680e10d861e641c8911f052217dc32c821d043622642bd813703f204942ee818303c90386729815901c23d3c5794193802612f408a8481052a01f41fa817b020a003c25184c7079a064c14881b30f32447c32c85f70af6087410d841b0f2e04dc0fc877f024a3f5a0d9c143001e01f40ac83a0832701340c986c30721064e0a1800f00fa01340ac8f69127d05ee082800f009a128c3ae875f1ca63a0c72d817b0fba3d3c0708ad3001e013403e814302b2064c007804d00fa0a540a181590bfe447c2fb91291eda24420bdc75f1d061d74082800f009a01f400984bd022a050c0ac817b032711fc2ff417b80fa0fd43af8e5b1d061d74007804d028605642ff8699223e17dc3cb8f6d1261056615d82950f4e394c4c0885f02b205ea082c04d094601f42408105098e13141e6813d0fba110c52d88ed147a0f741e18a48827b03940c988ec820b003c02684a30eba))) (q (q (ReplayFast.packedGroup 6 0x4520a9c011035e054c0d180e18d2a038454541a3802206bc24084fd030642a20a9c011035e054c34a80e111ed054e00881af09020acc76290b881ab002449e40cd88fe208203fce83051636f408d825680130024066800f0536008403f823501cd03360d180090392039c25d82730c3616f400881af0042400411a8481093a09fc0e8864703da1674482884d106e1d743af8eb11d06396c07e81cf063e21c4040807b0bee142c06a840f157a0fb425280cd0bf210a41ba815283db00440d7849d120a208c55c41d18012072407380c3158d072600481a312e614a448241a38012086c553407d841201f40e4419f839620da075c01b010e1274240891901d62c12004c07f0022006c0048203053e19f47c880dd03e9033e49980cf10c505a658780111eae06bc067ce830795032e0198acc80ff086c021401b80420042004c1d10462086c0088021010e1274004801b00fe11fc1ec87bd098d01fe00881970462086c0108087093a11fc323892d0faa1d6c3918727013620741b988830ebe1c247418e5b07e201fa00dc01b001208ec118401b801208c410d80110042021c0b489330036232405a81cb054a037448740b5893a11fc0cf401b82d2006a004c23104360044010808702d21274146847f04062c3c48c886b10462c141ec88370ebe1d847418e5b0e6636f407e81770cb2195c067807900f62bec2e2857b0bee0c646e082f506ba0d6c06580b5000a01740f68009034507461168231043600440108087093a11fc0e8824b1002208c541424b846224b447c82a7039620720e8c22d0462086c0088021010e074411dc7bd106d07460b4849d08fe23e449982a70396067e26284c70f3e047a00dc933003607441e6819e845b086c53b82310022008410d808702d22c3c48c849d08fe208c582823b130e080c41b875d0ebe1c8c7588e8302ee2bec2e2822c847711fc854878f0f3e1712118c231047624ec24082db0ece1c6c2c480dd15e1035606a8209011e0ba211dc231127614a44d6423184362c7a116c0a1077d08a60cb8297159644842c84221835e004210fc4811029086e3e480108433021451641f9951237dc56b41f79c7e1f7a064c3a90f29001e7ac846708b6307c31885bd019204842c585db0766146400341f58e62166c2f480930c8107b6221873883af0f6433b41d58502302a0e9c6490c8e2db208cc7f10252095408c41d18552120422190b883970a2c3af8e670ecd06c60fa81b083830c5c43241ab855e0aa45694193894212040d54165930e1f844d6413d8b3619a2096c2810f35006e23f801a816702cc20b4119851e228a07cc4ad0eb103be14c84b8819313ac18e40c58d2a298a04cc1a5013101f6046811880d30a7c8384035806a04b2008c09900d21204008807d018a0324251882311d90326007894f02ca230a062c00f12ba23bc0778a2080fb02640628a48802301f424b80c501f20264007813d002203245228a1b126e05962ad881c819303e414c807d092e04f434086ff0856180415f80c9018a02640078165040e048c2dc85610cea152c11290970326128c24084c70eba394c4548f4f1369059607c829900fa125c09e86810dfe10ac30082bf018a12f41f481230b7219d429e85e0827b032404c81c0819303140348099001e253c4aa828b103a1d7c7418c3521b5031609e8165090201f424a8099001e032417f869f0ebe3a0c72d8177018a28820bbc2ff0fbe01e40bb8faf0a3a074a064c0c9013228f209ec165019201f404c88ef09ee23a2064c069013203240b287dd027a256a0e0c48111da208452e40c9873e1d7c72d8e830eba3ac43918e53090201f407c80690132003c0b2895b019207041498e9d0cb2195c03c857b0bee37046a986850b0a287a0e0c443093a23bc821809f06321a1446086e3183e115c22c4165a24a03e2064c4430946120419b8a5c81333da404c822100fa032404c80f90946125c3458f510af6120426591011d061d7c26383d9157624b204cc07d013203e489283e3078605920bbcfaf15f20fdc30841659ed224ea062c5cd0f09026604c8f69124902660648481094601f407c882d02ca194c062817707aa026426388f90a2e1d7442781551ca61f747a7843882ef1a14007890511ba04a404c88f9109e16f42a287dd02ee0c646c440c59f0e128c416892d127a125406241658192128c41681c102ca24ea0e0c0c9094620b449d80c9094620b407c807d001e0a643459125092e3d1404a890511ba132c45a416581f201f425e82990d16449424b86651ea218040918563031a13fc43d40db8fca35d2062c3d5018903260348f69119101f60648a4f0192059406480db01f24494251847b00fa23b42658a4901fe06b61ee8f6282cb003c50f905b14b5038621f828b0359036e06480691186003c4a7847b01c103267b489331ed2032400780db20b6241206dc851120d032606d84a30c76032407c9125125a059478640db9ed201a407c912508f6036a064c069001e032448284a301f2449400785311571032600780c9118906b623d80d1035906ce36f9132835b128c37c84c48357260476141a38ede14aa0b1c4a102c5060e21f8b4082d315548994163855613ba0a1c25f107d03e6034804281df128c075c3dd02c5036e24f876d1ec6436a064c00f1ed2253a062c2b70c92120420884c71036) (ReplayFast.packedGroup 6 0x193c328801e81af097c76540d5855607cc38640cf80122b0a066c171100a033434d834b1c1d03361ab90fa819732846d480bb19f902d605c8d2e814f0024519909b1549029600483b08133002484a4097801224e2047c009166d01f67e2801e80c700244ac87a1132501368368155030e0492021c009163100b6004802c8073002417740218662018a008c0091965003e254883280130134008800f0536065c110849d007203c416387f91f521f3c0928e9b03d2013c82380a50af6166c2408009004201e437890f703ae3d8a010c197053609240c081be801300840088039009a003c3e78197058e03c414d87f91f5204940f490470b36120406e8221093a025c0048547098e1d743d38f11014e2b54415890a8043004401c804d001e1f3c0cb82c701e20a6c3fc8fa9024a07a4823859b090215ec110849d001215f4263875f1cb6010c18f82850041010e0088221093a00e4026800f0f9e065c16380f105361fe47d4812503d2411c2cd8481001215f4263875d0f4e037404b891d014e208c59140398022003c02680970085006e194827b080d004600d804d0022088424e8039115601f4087808f01ae3ee420788c5020a0722047c01b158d00e604c822100fa00e4047801b05da006c553403980fa120400d808f00720a8c5544039809a004425e866b00fa006c01c8e830ebe11a455c4039803600e2047c01b120901f600d8009159100e655c8aa71f762412010c00916a624fc0d68816803702d403e8039009a00441108297093a110c240801b0042032c0668fb91d2a1eac3af8f11098e0f341e18001131a2b6c2ce808e819b2cec0bb86c303e6043c4d640cb809a004414b801b044212740658fb9019a043c0e440cd821e2322065cb4f0abe24ea010c039044210fc008804d00fa2d6c7dc810f1339006e1108481088612740088021009a002486f8b3d00362db41e18e95079a445205ac481019601f41458039002208840108443019a033c05a80d5106e1d7c3b38e831e6e1c6c0bb85590b890356008859d0442110c16f8b3a816b02d411040cf8442127424080eb0556033c2af8b4f03960f7a067c92d02a62072066c009167a2db427b801a816b24ec0a980b48037002449e801b16d9032e01c807d001200441108021087e3b1485290df16b60aac0cf407d80fa0134455801080fb032c03e80cd00220884018804d121e157c2948ae10a4a25da066c04d097a004433580ea819700e41108011053e01f402680cb019e125c2c086a5019a181c09240cf887e3b142af8529030614944ce40cb802201340b480e901d501f60e8807d009a004400489af15e62c8449e82a504823f442928b5080fb088401c8421009a002486f893d0022086c074808516a100e606780e7007201340048011044200840cb8ba90eba1e9c070807d0576035c4c080d480fb08845d4875d0f4e0384788875f1d06396c008804d097a040c79b86e10cce17dc485841b01960c2c08a879707f201f2081c22117521d743d380e11e222bc2070c22117521d743d38e530022008400480e101ae2bd47a780d481c308845d4875f1d061d9c38d8e5b05161274008804d097a040c37085f7023e30d407087970ea60fe403e811481c30024070858915c5047e004817b1239040e0048b230b122bd206bc04d035e0a5c3bd8ba8807300e402682c101ce00441108197052e043c240828b17521d7c7418e950fbe01e456580d70326232c2af859d132d035e0268acb001224fc2ce88168073047c2508103023e033c073848104422ea43af8e830fbe01e43b3871b1cb60134008819701ae128414582c102ae00e4370857b01d617dc6e08337061605941048fdf0f15055e0738b1e82a7246415581cb1275047e073822117521d9c38d875f00122c8441a8b6c81d30a7c24b8e890b2a180409280cc81cf013400884810442039c5d440cf809a0024067848101d2047c25084c50eba1d7c3b387a71d061c6c14582210fbe3d5c7888079097e004401c8f370af613e45658ace81d3033c240811f094213143af8e831eae0a2c026801101d205a415581631e62072c12385a720da27ea074c04d0022065c24084a1098a1d7c160829703263a54087899e811f03c41608197052e2b2c13e808f011a07ec10480e90031047e06780090442047c0d98ba910aa1ef45af411f809a00240088221052e06cc5d4877b16bd033e06784a1009a004424084c501cf1d7c74187df00f21e0a06ac10f02ad033e240800904421274262875f1d0621e2066c59b0b02065c8368e6a809b033408780d5023e033c066804d01cd033e06788f8823f033c53b40d583ea033e0f680cf0f0e0352067c919019a039c06a821f002206bc240859d019e054c7cb82df023d033e06781ae843f15cc496415385020ad4343401b8012194c00d87dd093a11fc4118b5081c30024070891c81ab054c06a80cd01ce1204140881082a703340878152843712042f887de83db043c06640e1801243945848481035a1f7a066c0cd01c225a20e4c47f10462652070c0cd0e8e033400489ae819b03840e481ed03ea033454b41f580122a620f6c21f0393072447c40e181c207b4331872f002107b600880e10e5e008c0e8c0d50a52054e0048b2081c3054c00880e1035d054e10f815303921a5447b905b11f5072601180d482a712f40a981a3a24a)) (q (ReplayFast.packedGroup 6 0x1b44741809f011e05ec59d867f187a28f40418f9901822cac1e6859e82f705c4492898d1a8a2bea0b8c113011d057e088808e82bb052c492415788ba44b20a5c2a9164e0a1483240f986e603e2073c315219e039a078c31122820c3a073c25d01cd013e14c8502809b191c1564033809a05c40bd804d021e00cc01c809702d603c411f826902ee02740a5904e809b055c3428163009e065c08782b9012e0a5c11f8f3902be013426682dd035213943d885a7056101360af819705720a5c18e8229011a0572019c10f02e201340d68039012e072c01181e903ae0aec0cb8fb9130206bc36190790066064a026c04d009f05dc0b1810f004608fa026c297032e05ec781804f05ba01320bdc10f047e00247dc816282e31a140abc09702ae1fbc0bb416180f2035a0abc10f052e140c0ab800902c608fc32a882504a61b4415183c918a1055e15f825282833d5c74b850e827f027c05240f78d120ed2028c0511a4d024e09f809310160aa407b905d1ead03de17880f7027e202c5ad809310ba37da049c093027f044c178409385e2024c07bc1110eed024e563880b050e39cc4824009859e025c0498009005a026414f80f70d1601a413582e081ef025c01680f702570a2c142822c81ef025c0498009005a03dc07dc23703d207240c981b303aa30d207bc093012e0b3c004802d046e02642cd80f703861e0c67e8ecd028236bc6d2838d04e103de11b884501ee071c0b087c681ef08dc2cd8ecd007606d476d86691aae36946d9840d0499026601680f701f608dc04c80c3012a022c09586211dfe04fc682412b83ea087c80581fa81f700b407d81fb046a087c08786cb041103ee016808b012a1a2c14c909701ee18841398231051e043c6d8824881ef00b40e88193052a07240f4810f0d96072a061c231052a08d2004c097059e024c00481a2802337dc0e540098932002406182e701ed00260169125001205c411b82eb033e093445680ce801305c4892802d046e16642a180df05d6021c008863f1be230c407d809905be42641688d850e2207b404781a70e0e002402e8cb481f7449411b852505b21c443d381911e2208840ab82810359024e167809701260714016812b018603ec06f801081f7449409580c30a4a02640f6831b02e20bac16987110f4e1bec07d8221045e095a0b8d1250085026604c828b045903ee07d866c8257449418d8599093203dc1738e8904aa17dc016812b04da05c40bd822d03e20a2c32486f7017904ae016828504aa0c6c16987110f4e064409580ce83230cb412b412b85a61c4c0f887ad0322049c12d81c300f20a9a07bd125005a03dc33e81991f22216c7b885e9208903de18d812b005a0b6404c8713044a08840ab80f702a5089616c87110f4e0cb20e2c2cf0346024a077c09f01420b6a049c097059e09ec01681150d160a64077876505c209ac165872f0b360714398884501263bac35585c3044a1df2165c09501160a960578ced014205da13dc097059e043c1528043063609ec1758fd1054509ee15180c3010a0b2c13d848b07a602840fb42cb88061622152c10f063600b41398231045a0a947e841e387c61e22036c2cb032e078c2de806d03c90c7e151831f02c50d76050817a8117021404581fa81ef020c07b435b9fb207b219ec02d006608b219bc37307a60e3a095c1f502f604ac0b8432d817a05da194c329066e0cb419e8cc6856b281c4fc85fd13990a9e1528589048207c488e871108a61c1a14ac31b0086122c39540c583ae0314123817a8117020c04582948433020c10c41399a8604e47d6425584aa05ec15a817084ab0aac153815681a30344243825481f7113c72240d1850a3eec07d823101a20952138c23b030240ac138419f836607240f4819f1eae075674281d485030a043dd86fd0f6d0cf619b833d19b10cde194832d06a60cec664432d86ae0d5430443298e1643041ac83431c3d09de6fc8dfb0712343a0cdc27703350c9e2498770848710cc31e8476830f42fc43a412983da04a406740f184d2090c067404f8d7a09dc132846b01e20aec0278efb10861a340f285cb116236640c381ad03963ce48894187903e2de40898ed3030d0c7e3608176863b0a5c7f7431ba06a0ba601c82e886171a3c2ed42f3864e0cb48aa4009801215da178c0090a090bbe00487f4846f002411b42ed80124242175c00920590ba6004903a85cb002480242e38012283a16dc00912cd0b5e0048a92859f00245b342a380122d2214ac00912550a46004844a851b0024226427b801229aa139c009153d09c60048ade84db0024568426980122bb212bc00915dd09560048b3e849f0024572424d80122d5a125c00912e909260048970847f00244d3423b80122c0a11ac009143908c60048ab6845b0024552422180122b1210fc0091449086e0048a56841300244ac41fb8012291a0fac009146507b60048a5483d300244e541d78012270a0e8c0091375072e0048948839300244e941b3801227620d7c009140506b60048a04833f00244fb4193801227b20c3c00911b5060e0048a0083030024540417b801229d20bbc009152105c60048b1c82d300245a6416580122daa0b1c00916d1055e0048a9482a7002452c411f856e12bc11f8be6820b021458341038b2e420a075c24d1fc903a6341863881cf049428a81e881c3) (ReplayFast.packedGroup 6 0x354411981d901a6025c13e82030226197c0de82a082ff05fc6bb41739aee32540158d7100c21ac44a9817f03fd01966bb8c95005635c402a8061004235e41b18d75030633d47b78421041e1d4435a8065017302e40b9418380c202ec03280b18d62254c10784211edd00ae0108d79192a35dc0158c95004235e41b08049816235ca015c1d51dc235ca010cc9510b201243ba802b0041012664a8d7703f2066a015cc9500563542010c74f0d6632546bb819b030635a41078021084210d40248d72830732546bb819b008e00820bfc4091aa105ce2888d1e822f12c437440b19aee075411480b102d621a46b481731add02c60bf80491aee354401580210d62254c0588d7f081607fa058c2291116087c6b881170d5a02c40c18b4b084207ea0c1c223047a08920bfc21f1ae20d940bf84d71b0505fe6bc8d6f031e05fc0c141fb843e35c40248d7704560d940fd8d788457360c18b8d7702ba08ac3968953041d07ee297820f1d2607ea115c1fb0a6a172c6be42299aee0bbc6c0421f862e0bd41b5821f06d108966cf8d688443068c3ee418588aa061210fc5d71b0502de05b80bb1915017602e81e50aad054e7d38152842b24b44768583127503ae2fb912b056902fe042809f07a602fc35b86b91ca63a0c0754175891e05d206dc0db1a0606e4268420f86620a42104c33105f507fe198828c83f70cc419041f98662136a030c34f00c107c61a8806083d30d34030405d80ba01820f2c3d700c107861e7806083bf0d2c03041dd86aa01820edc44100c1075e1a2806083ab0d0c03041cd868201820ddc33f00c106e619d806083430ce4030419d866a01820cdc35900c1061e1ab806082f70d4c030415f9fc207e2003c685000d04e614d8138829b3eec19e414984f2066a082c1051235051e7788186824f057c01c411f8a5a00e2073c26704e903261938038816712343c24077868e018203ac48d1bc901ae1fa88a680a309440438f510fb9012e1fa888901b202ca00ec54d0a4e00fc3f58ddb005211541af80510096177402b806b012e1e4c0e4801d070a032418a80770aea007c38f837f0bea01d430281b9028d01de03b847681931e4c38f80e7003e0de407980190342032428d40e78bea17ac1bd88188097153429380e700a2025c0e4803f0f2611541af84d9003a012a073c051012e0724293803f0f26376c2a68057029a3dfa03bc3f50e3d012e34185c2803b014401f845506be149c073801d012e1e4c0e485c709b10076014803f00a201ac073817b003a06ec04a401d80a2025c0e48527007e1e4c014845506be136403580e702f60c5402581550a9a015c0a481cd033a01dc2ba871f003e007419790ce803b067403b846d1ef60b24789803f003a1cf429380970f260c5420c865d1192047c0938918839b014404b81c90a4e00fc3c980291bb601ac073817b062a015c00c83f9038f35ac23b417b8a9a015c1d48397074a137404b817b0031049e115890e81cf039c0148527007e01442a68057012e049c0a6c4310e3d049e6ed879303920e9c3d4847681cf00a4293803f0fd6376c22a804b00a201ac0aa814d03be076c2d3835f0a9a015c09380970f26072426c81110226220434486150e3e0fec23b81c7065e0c54073910b119217dc0e6811f123a1eb4488411f812e241c08f8908838f00fc22a82ff0a4e1fac028806b029a077c0ed80570f2a025c00c85210c2a0cbc83181ff042a184a0a6c35f0bb901ae01f845506be1fac0a681e10bba1534738806b1dda00a401f8ddb00e105ee38f81c901e505361c2854d00ae19ea038c431086e300a035c029007e376c2a6806b00ae042c0e3817a80d70144247809680a300a401f8ddb08aa0d7c293854d00ae0144372806b062a053403881d4837306e440741d5821605ec24781cb806604520bdc4191dde05ea0e3c3f51ce105360358527007e0c540148ddb0a9a11541af80510dca015c6a9802d021607240a6817b8e4a01620a6d12b1ce102b60ee8239070901ae0148527007e376c22a835f00a21b9402b806b1aa600b43c981c900e211dc085872480e3153422a835f00a21b942188e7080d700a401f8ddb08aa0d7c025805101961b94056801d00e201cc035859d0a7501ae1af86e50a9a015c0358437180611dc17c8491052e042c08a40ad86be1b9402b80ab015a05540bd406b86be39c43724051807e376c2a680570a4e00a40e3806b003234948078051074e104c38f405187fa0ffc028814c838f012c01f854d08aa0d7c22487eb03960cc40b58057038d072e69c8cab0172375a0e4c54d00ae20f20e3c4db0ee6254c7718290816b36a405a8ca082e316fc0b88c8f19dd07161fa8e6108ed06d617b846f11910336066836f00c106b61c589fc834f008c0a941a3863201820cfc2c103ca079c0ce8dde817b02f411041998ba23e6a0c8c56b06d9048625a812082f7044408782e882e302e405b8c8882bf0a743448ffc82bb0db41948060829709dc68583871a19035e0d480d6811f04a40c14061924a05c457d828500c22cf4047815f131a12bc0a5883314fa05ec51e8f2d0b3a2cec246815d1fc201e43688e531dae1c443ff8ab082f705c41418afa82bb018459e898d041e03f2030c15f02f62c9c4c6808f124a057457d85b300c2169c59d82930bf505ee4c6892502e22bec6fb86d30d76)))) (q (q (q (ReplayFast.packedGroup 6 0x29e4157808909e22982012c09f095a00bc00283e5079a0acc0128b071e5a086408440258d521b4c75686d10e6a027c256802f000a12cc1f2868300220f341b980f911360f1c2d386350cf2097c0348493004901a61b98105091602fc0d0838e80bb0014074802f07ca0a4c02e8a711b62299a02ec005005e0f941599065160900de017800509660f943418011079a00dc2d386790ce6097c49680691e5a23e402e883b12361b44369848b05263a0c75680fd00f601e449b83770c5e035a02ec8f9006e169c00284b30d0619cc33c825f07ca24b40348011079a017449b83770c5e06a435486d11d06058444f407b8952028c1b980b880d300bc00283e50d060f3403d80690d5e238c245837321ee023c36488fb0e6e124c78d407b9076370c3764069914223b202ec1a3014603ba012c3bb004900de47c8005079a0f9407c892c805f044c002c005002200bc04b8101079a3a940198069013e02bc04c84951a622edc73b839305c612b4098805d041607440d182f31a65001608081cb002200bc1e68073070202643238097013e1004149848d1cee00b43e582e3046a12b4040807b05661aa42ab86d1000a3a0c72d807f039e1ca401b82fd0a1a196a04cc097013e004401783cd0012081c10d82d7095a0acc04c41338046095a077c37317fd02ee18a80cc807304b40178011012e04f432981330d0a00e4178861301de37742de85df0af61e9405d8cae805f025c09e8653005e00b417887a2805f04f4329802f0fba076c126413d80120b3c0279034805f00bc0048847206900be01c8653005e12dc421861305e204cc077c097015e03bc69e402fa06a00ba099c10f025b00e481a8009005f1234329831b05e2010c43e802e823b0474705412b9b8a374c0ce8dea8117022c6e44129885e3c7208eccd500c238ca061c07703be336a00ac4e1018600541ca410d98be061c637410b99b606ec71340fb8962204a069c0d31c22066c70b40d383e2018471c40d183be077470840c584ee06b40a540c389c60c241bf40c18182385471b81df19bd03060608e0d03ba330a060c07700c2335a015c02b1b7637540ef8ca88173068c1e3408f89163c12032c15d09ae019404781d503ae38ea052c61f0a6616a4050c6e11a5a3ec4232409981060422047cccd1c56066c714408b995206846dd407d83aa0674651407380220fa2034c08b012a043c1524017802e01a418d80111b5101a604b83d30545005e00b8009009e0b3a00bc097006600b404a808b002e341c7848033012e00b4022c08f0005005e0198653005a0bc41de80d30252000a008c01107ce00cc00b809707c601140278098808b00441f38033012e0f8c00b8039021e022c04a83cd008a341c17883bd000604fc05287c500e6058a022c3e307ce025c04580950072004400b83cd1e12000c09f80a519da03043e280af0d723a0c02286850b7a05f460f404582a605a2008c3e707c60a8c1f38097010a0f9c00b809707c60044031804503260a540e8406383ea0a5411d404587ce00e41f180970022030c04a824719f900461f3801707c60f3400880450072025c031823b045a0d7424581f680c700e4095809700d21aec06080ef00fa018c3898e83029a02840c0406380c60b4469080c480fb037417240698d921c5c0a68063846204b40c0404587ce0f8c00b8039012e0f340cb804501821ae474187cb029a0b3c11d813d01a101161f383e30546026c1f38039002e025c1f18045046e06547db80b8808b0f9c04b8039025630d47418713032e026c393801705821e442e78069059e010c0a78162802300e4095809701f6064c0d98c350d86394c06e8010802f0f9c1f18017008a0c6c04b808b012a33f2022c045002e0f9c04b83e3012a022c03980630b9e042c18f4063802e0f8c04a83e700c6025a039c6851a11011600b83e7012e0f8c0228685012a018e0458d08808b005c1f183e700120f3408780970116018c25682ed08be025a00bc3e70066005c1f3811d0ad6063401880451d9d005e0a883e7023a0f8c100856b1f0a0b0c00b8205026622940c6818f003210540ad810d00e6055403e81fd058a15c40db830a80fb06a403e4151823a03741f3815102ab173c18d8db482a30f9c08e856b02a200c4767818c82a30b1c3c8411d87ce0452085c155033d034e0e881af0f42064a067c6850fe5032602c90b4817302540cb8366816333940f48cc2815b25144ee89cf13ae0a4c6d8406d813e261a032ccdf19ca0734666405fa25643f445d404f8d16013a02ac8b30191012645c85b50239011e7968a34808b043c06e80430072043c018826900da033a018c039008609a40b180cf00620562017c27320b6093a015c02b03ba01dc651402b994e01846dc40218042329c0ea8dc6804306e40ee8ca4800732540248d77192a00ac6b88061004235e41b18d7500aa00bc0018cf501760114058805e808b1fa4032816b192a011468f80211af214fc0238d6920122f5c02a815103b2203c13f802b1aee35c403083631aea000c67a80bb0712042c02a8097015a1c9431540ad812e231c0728113126e396448a400380ca05ac6bb8c95005635c403080211af20d8c6ba802f02e605fc0ff874b0c521afc6df82091afe14346bd80b90a7e015464a802f1aee01843f48bd700be000c02280471a3e35a4056900902a2) (ReplayFast.packedGroup 6 0xd666d817b19a62e4c60785e5006a014601983931dd2023c06040358aa21dfc64b8509080211540f58035192500560288ee90336061c7188c73181e023c064808b07ea11dc1c980150db50326284808f18e6303c0198393018310c423b40518aa2034a00bc7dd00720142004c017001102ee22a8188810f089c186830f09c2271c0ae401f80ca021a009c01f024a004a048ce5302bd01d65708b0516822d3c1088ab880df0194014406b80d6397405d406b826e159c0c5402b805a14fc014802b138e439a015c02d0a7e00ac2b680e5004e01ac0978671032e0e12035c02d0a7e00ac2b6826f004e023c0c2813500d6025404880ed01dd01ae013802d0a7e033c1d7832b0dca24b410a84cb03c2344a016cbf70059012e2248037836a34cc69f82ef191900b606780e501b200a4025806b0f6a038c01b802c80d7033c014808f087a0fec307821d1dce00b2025c0cf01b2009c047856101c2038c1b48037087a398423880dd07f603242e5801f113215e201bc08f086620a410e8eed01de2bfa014c0b9010600a40388099006e02c429e80e5202500de047853f06c20394809806a805301c404c852307ea0574045808f01c6036421d803700522bfc01f804b01ea03e423b832306fa007c302801d028900de1fa815d013210ec07185230116009c047806f01ce18140258037060e0c8c382801f01ea3dfc28d4037811603e401b800d0fad01be1fa8099011e03940ae818f10261da421d80e3019e13b4231804b00de0c1c1ca406f81ca023c04580630172020c06788dd0a46184423180e30bee1c143f38617015a1c9403787ed02e2273403a80c081df00cc07a8e8c81832bc41208b1e80e30fd407b405f843a01fa013c08f0182009c02f815d006e01c404583f50002300c084876a80e342fc000807080bf023c2e880b9012e178a013c0c10a3e033c031857b011e009c2e8836101de15ac05c80dd087a3fac77683150d4e21a42f7821d00061b9446f88cf02822362013c0c10a3e018c2bd808f02ba353419280e101f6010c013812102120c541fa84770e4a15d41cd86e5003e00741fa8063011e0394197805f1026433c76d8104803b00740c64109811e003421881c681f7030428f806300ca023c05c80dd012e3fac77683150bde03940c780fb0ed204240b888dc821303740ae818f01f61da4047804d08f2025c18b80cf0af642ac08480ad05521f3432289f0821303ec082c76911b9030604780cd0ba2025c03180c120ce1cfc43740c1819a1744082856b0181041606685d101820da4072841f041a237202ec11d00ba33740ef8e12816f35d405b8cf68103023c02c40078102001a012c025000d03ee07d8006820327cc00340ff9c82001a023c047000d0126024800681f305d400340f797ba001a078c117000d017e02f800681d703ac00340ef8332001a074c1c9000d037e45d800681bb055c00340d781e2001a067c0f7000d031e2748006817f220400340bd90ee001a05cc3a3000d02c631b8006814f148400340a38666001a04dd143000d02668958006812f3e6c00340939e5a001a047c4b1000d022e247800681131a2400340838d06001a03ec4b3000d01ce346800680cb044c00340638222001a027c3e5000d013626c8006808b135c003404389aa001a01cc493000d00ce24880068063001c26b8072805f0194003402d811600bc03e8db68007000c01687c6805f022c03e8061194900b60b6817919350086255828705aa3b744d58f1907721b1c38886250c3e189c2d4850b0e12137c20280c6802f008465481bb1b9100266538dd5033600847aa8dd6800f025c0048043006600b40188039000e00bc7c280168073013411f4017802e3564022402f8012013c02181e501ca15141108dc68013013411f8009006600bc1768fe50da23a0c041402f8062001c0048653009a010c15d803300721a142de80cf1f263d2c2ef8ff91696119c2d282e104c6050c017870103c901360878030808700c4087823f020202bc04f8d4100c6002408080af013e00c43428177095a010c0449057009a34ba031c02d00620ae4031868502ee12b482b86d50f5e02f4044828903de058a044c033034d018e08080af0859013e0278030806700cc01840438266092a018c02d0086045406e803100c6037c1ed4063822a018c18d82d90e263a0c0968fbb0546078c06f80870346369a031c043022a03740048063063604b416c87131d06396c7dd8e9d1a5a1b8415180790af617dc6e08ecd182d020e7d881ec80c70c6c031811501ba0d6c0044063825a029c031909900050206249853680ff2734503905b13f1007600e818e80f737ac6e28061196101de50f80ff149d017602e811c80e701cc03b87c303e238ea03bc19b00c23862039c0b119bd00ae28c802a80d31684049877680bb077403b8cc0806f00dc02e8c6503362e1202ec1dd02f62e3a01bc10d1711009679684ca800f0f34002809700e644940038033013e0092003c03302ca086c04f80830f8900160028881000e025c08083cd022a00cc3d9802f91020024393809b004b39dc0f64007800a220403985bd020240d4342850304c6050c0034005805e00940438011034600dc04f8005083a04040578d32804b001401b83e5095a009402e87db1505017601b884b004b0014074802f07ca01740128a7114ce)) (q (ReplayFast.packedGroup 6 0x2f400485a111ba3ae42d782ab00410026000800500ca022404980631232002405385991092049c88982df1ee21c7c00588dd119224cc1a489048017001400881908013001403280111232024c4768001125a002408f800b1aa6004c1b684350312241408c88dc8027024c0028089000200440518009023e025400583051aa6001c23380dd0072018c2b083610832000c3008123001a2a6c01b8014801b048c009400b800a004404480dd01ed002600280650022001c48c849b014624b4012893d1266227c32484d2800b001400080090ba6005c00580050012013c00c85d30efe3b940008f5503460182005c0050012013c00c8bb3001a018c00580ab1dca00047aa81a3042634ca00ac1c3002900660048001000a3d542eb812a80130004002804f005e15740184005800a0004004400580023ba2001c0350f710006047800301ca00ac0028033009e02f404b806300e600040148ee7007e009c01e8399011a439c079802f0032015c05d87690059009e01f802b00060014027808f012e01cc0148ee7004e070a01fc02b00060014027808f012e01cc0148ee70066033c013803f1d561c14005804114de0e5422a818f20421da402f404180060014019804f00c6009c015808f012e01cc014803f1d561c142f78ee70dca036c476403f807a444c87383131db200ba00acd0311d90016015800301ca00fc00a800500e60114014400580060394015803f002a018c05c805311920254265809b000a02640218040802b1dfc113873b1de20c3c18690bf002a002c270804b01fe08543ab81030b42059c0b788dc809742fc00a8089028e085201fc003005600fc0258045010d012e0018001010600ac072808f0116133402880b1088a0f84121403f807e014c265804a80a70fd4015800301ca037c04783f50116052405c877f0a4603e43aa800d037e099413386610102090c0e2404b807e02e41e68063012a026c04c80410e9a010c05f8005036a26b44018994808700ac00183f501ca023c02580e70085012e1fa8003005603e4005800d011e3ad402d80e717620162020c02b00060fd4072808f08c601040218eb517620202021c0f9001a022c80984eb0a9214f41bf8059174e2e840e68baa808300ac2238d490f1900fe001802b061a1384187800b072a000c0158227005d00ae001803f006200aa01fc0030056175c03d402b80e2000c06780cd00ca018c015861300d2017201dc293013e121432382b71fc2219c83286d10b5a16a47418e5b0236195c2fc80a080433c6449d400380c600440678065007e15ac0148003070202f4072803b119200b402589190fda243c3ea8933127624f40e98485050e12bc3a080210782141a01dc063005a00ec02090ab048e09145788aa1050637dc3218a26808302d428880ca8077261c0d58b2100da21ac58f8ad303e612b478f88670dde1b0c052402d91ba276c4a587c101221c42001c01100ca00fc2b58063019e009c072800313de00b446e8055015900b62b58011010601bc2ef4003802200fc2b5802d06d20c9407280530006020c1064003802200fc2b5802d06d20c9407280530076009c020820d0b96000c0f38fc71daa349476b4041802200fc2b5802d06d20c940728053007615842b28063004e0194166820d0b96000c85e8fc71daa036414d8019082a1fe42d1403b80c6004401685ef06d20c9418b8065007e00a42b58565004e03940298041008600ec0014043808624b4062804b92320914487404382e242ac02186451609010e12282a9050a419457040418bde010401d88dd02e227bc32290aa8083033c02080950086184c6b1813880870874067807e805b00fc2b0856501c2004403280290ad6018c0138361062a3bb4016800b007a0394029804b019e00342f780030c2603ac021807511b2234446988df0422233a03ac171016e359c4e64043811e020c02188dd099a090a025c56b0ac21594008808f087a39841fd801300062a6c02588dc807f018c00880cf004e023c032815d019a039421880c100ea030c183803f031e204c3b4803f001a03243098d630c1e085c279826506fe17ac021806f0bb10326319894b11ba03244f740758022057421880cd019e023c2918527060a08740c7806900ea204c0b7894b11ba03264e681ab09e1030e008806500520c52060c01102ba10c46a680cd011e0c0c180870501c203ba037c5a713b6252c4f788dd050a17ea02ac7ed20c1013602a8100806b0fdc2f480de802b005401a804d037607547184015802a00d40268e2103ba042a030c1c309a223b2026c015006a332c66981b9021500d600a8035008a38b40ea8e3c806b01146754015802a00d40618cd300c238c201ac045002a33ac0308e3c802b00546f68035018200540268c0f1eaa29bc00590e701e20e4c03740358182013c0648034818300540268035181e014470b80c10193034470440c18bae386a028c55d011e035c006800b072a016c270830d00b20262026cc7f188614641374035802a32fc67085190a7e00d44e38310806b00cc29f85191726303c7aa8a6f0656023c0058c91062603c41c98cd3009a172c1f94015981e005465f8b9319b605ec669803519d20144040c5230e760c44006800b0aba016c040403599b605ec6698b93181e00d46f880c10a923c741ca800b01ad030601983930251) (ReplayFast.packedGroup 4 0x6c05380790039007e1548856803b0074083894b12e622b44ce401d850a1b447298e830e2201dc168801d048e3e6455e401d9f3227e200dc0150016001400c801102ba0da40448561009a159404980630026002404a83150bde05c400e82a9003500764a5824712e5006e00980150126132c7e086d11ca63a0c388880700ed006600a800b003200140098009050a0044003806301d2006c03387691296282415490651fc227bc368812705fe3a0c4e68f5713f1006e0028011002a024c0098009000203347b7813b22261b9200cc093011200e4002801121423b24289804c801700140088015000e024c044856b00160334074818b1aa6049c3a6806a802f13cc0548d1d04c2096200ac285002a004c7ee8008802b018c0098009135e129c15587fb135a0054246814f1ea606943e68de50e224184311861d0a161e9c2b7866e802b26b445b895a8027000400f4009801200142b58011019a007400540098012005400988bf002d004e0098017127a02fc228401780c62322009c0631192004c041893c8027001400880dd0da2004c4968017003224d404580b2803301f40638932802f12a436b83ed0911005603289188027019448c80bd127a018c46480132112243c01188f901aa006c4764009801224ea009c0091276001427b80651232))) (q (q (ReplayFast.packedGroup 3 0x22005c001017e02f403180130012002c4ca906912d1002e0318065130d000e36886d30e6a3ab4245801300120214254800500220f4c1b9833703820f1a000c00100c600140328013001200444c38b21056e000c58f8293091a001c15e80fd160a01e47d9803b161d001e0328063130e004c00486c31ca601b47e94003800a0194009800900c6261c0088007008e01b41478fd320ca1b445828e83101a3e645874001803200140098009002a024c008800708ce0224031800102ba0da42b2856100160bfc04a8003002e003405786e4801700540448005003200440ae8561009a018c00f80130012024c00580070936) (ReplayFast.packedGroup 2 0x1c00280010022028c05f80bd00ca002453c8b07013a000c82b4007800202fc05e806500260024005800d10da29dc74e82b3000d00361438013001612a4002800100fa020c06380bf017a00240068b411506409c82b8a490da2394c74187111eae2ae414d8fc313de14e457081b100910036154801320ca)) (q (ReplayFast.packedGroup 1 0x405e80bf0146001c001896b132e41a44c4400380060aa40038001000a004405180bf017a004c004828500164194542400b850a003a001c0130952) (ReplayFast.packedGroup 0 0x63000a019400980090022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25376 : (runProg 6 (evenMask 217) (s25376,get4 s25376 0) p25376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6527 := (m.poolC false [27, 58] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  intro h14 h24 h39 h60 h64 h72 h75 h76 h80 h88 h103 h108 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u12 := (R u76 Z565 76)
  have u74 := (R u80 (R u76 (R u75 Z592 75) 76) 80)
  have u68 := (R u80 (R u76 (R u75 Z596 75) 76) 80)
  have u92 := (R u80 (R u76 (R u75 Z597 75) 76) 80)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s25376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4248,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1304,(R (R Z5409 u60 60) u124 124),Z1304,Z1304⟩,⟨Z2136,(R (R Z6460 u24 24) u88 88),Z2136,Z2136⟩,⟨Z2978,(R Z7734 u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4580 u60 60) u124 124),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R u29 Z1501 29),Z5554,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z6664,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,Z3294⟩,⟨⟨Z724,(R Z4828 u72 72),Z724,Z724⟩,⟨Z1750,Z5719,Z1750,Z1750⟩,⟨Z2522,(R (R Z6974 u24 24) u88 88),Z2522,Z2522⟩,Z3581⟩,⟨⟨(R Z1010 u24 24),Z5261,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1924,(R Z5992 u68 68),Z1924,Z1924⟩,⟨Z2751,(R (R Z7510 u24 24) u88 88),Z2751,Z2751⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4316,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1359 u74 74) u92 92),Z5441,(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨Z2189,(R (R (R Z6492 u24 24) u64 64) u88 88),Z2189,Z2189⟩,⟨Z3015,Z7771,Z3015,Z3015⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z4683 u60 60) u124 124),(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R Z1552 u78 78),(R (R Z5595 u60 60) u124 124),(R Z1552 u78 78),(R Z1552 u78 78)⟩,⟨(R u45 Z2385 45),(R (R (R (R Z6818 u24 24) u68 68) u88 88) u92 92),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3331⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4861 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1789,(R (R Z5751 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u113 Z2555 113),(R (R Z7095 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3633⟩,⟨⟨(R u93 Z1088 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1963,Z6066,Z1963,Z1963⟩,⟨Z2779,Z7618,Z2779,Z2779⟩,Z3877⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),(R (R Z4410 u60 60) u124 124),(R (R Z87 u68 68) u74 74),(R (R Z87 u68 68) u74 74)⟩,⟨Z1414,Z5472,Z1414,Z1414⟩,⟨Z2244,Z6548,Z2244,Z2244⟩,(R Z3049 u124 124)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4732,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u93 Z1590 93),Z5642,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u64 64),(R Z6845 u68 68),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3417⟩,⟨⟨Z931,Z5193,Z931,Z931⟩,⟨Z1826,(R (R Z5799 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u113 Z2605 113),(R (R (R Z7117 u24 24) u64 64) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3704⟩,⟨⟨(R Z1143 u88 88),Z5330,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1993 39),(R Z6184 u74 74),(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2831,(R (R Z7648 u24 24) u88 88),Z2831,Z2831⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨Z164,Z4527,Z164,Z164⟩,⟨(R u93 Z1485 93),Z5510,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2316 109),(R Z6603 u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3205⟩,⟨⟨(R u76 (R u75 Z546 75) 76),(R Z4798 u72 72),(R u76 (R u75 Z546 75) 76),(R u76 (R u75 Z546 75) 76)⟩,⟨(R (R Z1654 u88 88) u92 92),(R (R Z5677 u60 60) u124 124),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u113 Z2506 113),(R Z6869 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3498⟩,⟨⟨Z983,Z5224,Z983,Z983⟩,⟨Z1847,(R (R Z5854 u60 60) u124 124),Z1847,Z1847⟩,⟨(R u120 Z2660 120),(R (R (R Z7234 u24 24) u74 74) u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩,Z3761⟩,⟨⟨Z1193,Z5375,Z1193,Z1193⟩,⟨Z2067,(R Z6376 u108 108),Z2067,Z2067⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R (R Z7666 u24 24) u64 64) u88 88),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩,(R Z4047 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4258,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1322,(R (R Z5416 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2151,(R (R (R Z6468 u24 24) u88 88) u108 108),Z2151,Z2151⟩,⟨Z2990,Z7743,Z2990,Z2990⟩⟩,⟨⟨(R u14 Z265 14),(R (R Z4610 u60 60) u124 124),(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u29 Z1505 29),Z5567,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2337 45),(R (R Z6720 u68 68) u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u120 Z3304 120)⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4837 u72 72),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1755,Z5724,Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R (R (R Z6981 u24 24) u64 64) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3591⟩,⟨⟨(R (R Z1038 u68 68) u88 88),Z5266,(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1937,(R (R Z6002 u68 68) u108 108),Z1937,Z1937⟩,⟨(R u120 Z2762 120),(R Z7538 u64 64),(R u120 Z2762 120),(R u120 Z2762 120)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4332,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1369,Z5453,Z1369,Z1369⟩,⟨Z2210,(R Z6512 u92 92),Z2210,Z2210⟩,⟨Z3019,(R (R Z7781 u64 64) u108 108),Z3019,Z3019⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4699 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u29 Z1556 29),Z5606,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2395 45),(R (R (R (R Z6822 u24 24) u68 68) u88 88) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3339⟩,⟨⟨Z894,(R Z4867 u72 72),Z894,Z894⟩,⟨(R Z1813 u103 103),Z5759,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2575,(R Z7100 u108 108),Z2575,Z2575⟩,Z3641⟩,⟨⟨Z1114,Z5305,Z1114,Z1114⟩,⟨Z1969,(R Z6076 u108 108),Z1969,Z1969⟩,⟨(R u39 Z2801 39),(R (R (R Z7635 u24 24) u88 88) u92 92),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4450,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5478 u60 60) u124 124),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R (R Z2266 u12 12) u60 60),(R Z6566 u64 64),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u75 (R u65 Z446 65) 75),(R (R (R Z4781 u60 60) u72 72) u124 124),(R u75 (R u65 Z446 65) 75),(R u75 (R u65 Z446 65) 75)⟩,⟨(R u93 Z1594 93),(R (R Z5651 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6850 u68 68),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3455⟩,⟨⟨Z936,Z5203,Z936,Z936⟩,⟨Z1830,(R (R Z5808 u60 60) u124 124),Z1830,Z1830⟩,⟨(R u113 Z2615 113),(R Z7138 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3725⟩,⟨⟨(R Z1147 u88 88),Z5342,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z2001 39),(R Z6200 u74 74),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u120 Z2869 120),(R (R (R Z7653 u24 24) u88 88) u108 108),(R u120 Z2869 120),(R u120 Z2869 120)⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4536,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1489 93),Z5522,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2320 109),Z6612,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3209⟩,⟨⟨(R u75 Z554 75),(R Z4803 u72 72),(R u75 Z554 75),(R u75 Z554 75)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5691,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6875 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3527⟩,⟨⟨Z988,(R (R Z5232 u60 60) u124 124),Z988,Z988⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5867 u60 60) u124 124),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2670,(R (R Z7489 u24 24) u88 88),Z2670,Z2670⟩,Z3765⟩,⟨⟨(R Z1198 u88 88),Z5381,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z6404 u24 24) u88 88),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2921 113),(R (R (R Z7670 u24 24) u88 88) u108 108),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4274,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1330,(R (R Z5428 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2170,(R (R Z6476 u24 24) u88 88),Z2170,Z2170⟩,⟨(R Z2994 u124 124),(R Z7749 u108 108),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4620,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u29 Z1509 29),(R (R Z5578 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2357 109),(R Z6743 u68 68),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3317⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4848 u72 72),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨Z1761,Z5736,Z1761,Z1761⟩,⟨(R u49 Z2530 49),(R Z7009 u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3614⟩,⟨⟨Z1042,Z5279,Z1042,Z1042⟩,⟨Z1948,(R Z6008 u68 68),Z1948,Z1948⟩,⟨Z2770,(R (R Z7568 u24 24) u88 88),Z2770,Z2770⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4358 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1384 u11 11),Z5458,(R Z1384 u11 11),(R Z1384 u11 11)⟩,⟨(R u75 Z2230 75),(R Z6527 u92 92),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3038,(R Z7798 u108 108),Z3038,Z3038⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4706,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u29 Z1566 29),(R (R Z5614 u60 60) u124 124),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2409 109),(R (R (R (R Z6828 u24 24) u64 64) u68 68) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3355⟩,⟨⟨Z921,(R Z4875 u72 72),Z921,Z921⟩,⟨Z1818,(R (R Z5776 u60 60) u124 124),Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R (R Z7108 u24 24) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3651⟩,⟨⟨(R Z1119 u24 24),Z5312,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1974,(R Z6098 u64 64),Z1974,Z1974⟩,⟨(R u39 Z2807 39),(R (R (R Z7639 u24 24) u88 88) u92 92),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4467,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1472 29),(R (R Z5496 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2299 45),(R Z6574 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u14 Z478 14),(R Z4787 u72 72),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5658,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u80 Z2471 80),(R Z6857 u68 68),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3462⟩,⟨⟨Z959,Z5211,Z959,Z959⟩,⟨Z1834,(R (R Z5815 u60 60) u124 124),Z1834,Z1834⟩,⟨Z2628,(R (R (R Z7203 u24 24) u74 74) u88 88),Z2628,Z2628⟩,Z3732⟩,⟨⟨(R Z1169 u24 24),Z5353,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨(R u39 Z2032 39),(R Z6220 u74 74),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u120 Z2877 120),(R (R Z7658 u24 24) u88 88),(R u120 Z2877 120),(R u120 Z2877 120)⟩,(R Z4024 u72 72)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4544 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1493 93),Z5533,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2324 109),(R Z6632 u108 108),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3242⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4812 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5705 u60 60) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2514 113),(R Z6900 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3538⟩,⟨⟨Z993,Z5242,Z993,Z993⟩,⟨Z1871,(R (R Z5964 u68 68) u74 74),Z1871,Z1871⟩,⟨(R u49 Z2688 49),(R (R Z7502 u24 24) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3794⟩,⟨⟨(R u29 Z1255 29),Z5388,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u45 Z2096 45),Z6420,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u113 Z2934 113),(R (R Z7680 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4210⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4302 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1355 u92 92),Z5433,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2185 u74 74) u108 108),(R (R Z6484 u24 24) u88 88),(R (R Z2185 u74 74) u108 108),(R (R Z2185 u74 74) u108 108)⟩,⟨(R Z2998 u124 124),(R Z7758 u64 64),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),(R (R Z4664 u60 60) u124 124),(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1530 93),(R (R Z5585 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2363 109),(R Z6803 u68 68),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3324⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4856 u60 60) u72 72) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u39 Z1770 39),(R (R Z5744 u60 60) u124 124),(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u113 Z2551 113),(R Z7040 u74 74),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3618⟩,⟨⟨(R u93 Z1076 93),Z5284,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1957,(R Z6024 u68 68),Z1957,Z1957⟩,⟨(R u120 Z2774 120),(R (R Z7572 u24 24) u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4368,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u75 Z1403 75),Z5466,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u75 Z2234 75),Z6538,(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3044,(R Z7818 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z360,(R (R Z4724 u60 60) u124 124),Z360,Z360⟩,⟨(R u93 Z1580 93),(R (R Z5622 u60 60) u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2421 109),(R Z6840 u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3393⟩,⟨⟨Z926,(R (R (R Z4895 u60 60) u72 72) u124 124),Z926,Z926⟩,⟨Z1822,Z5782,Z1822,Z1822⟩,⟨(R u49 Z2591 49),(R (R Z7112 u24 24) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3680⟩,⟨⟨Z1139,Z5317,Z1139,Z1139⟩,⟨(R u39 Z1983 39),(R (R Z6124 u24 24) u88 88),(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R u120 Z2818 120),(R (R Z7644 u24 24) u88 88),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨Z147,(R (R Z4504 u60 60) u124 124),Z147,Z147⟩,⟨(R u29 Z1477 29),Z5502,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6596,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u76 (R u75 Z542 75) 76),(R Z4792 u72 72),(R u76 (R u75 Z542 75) 76),(R u76 (R u75 Z542 75) 76)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),Z5667,(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R Z2482 u108 108),(R (R Z6863 u68 68) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3488⟩,⟨⟨Z969,Z5217,Z969,Z969⟩,⟨Z1838,Z5845,Z1838,Z1838⟩,⟨(R Z2651 u56 56),(R (R (R Z7229 u24 24) u74 74) u88 88),(R Z2651 u56 56),(R Z2651 u56 56)⟩,Z3741⟩,⟨⟨Z1186,Z5368,Z1186,Z1186⟩,⟨(R u39 Z2039 39),(R (R Z6356 u24 24) u88 88),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R u120 Z2887 120),(R (R Z7662 u24 24) u88 88),(R u120 Z2887 120),(R u120 Z2887 120)⟩,(R (R (R Z4039 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨Z247,Z4550,Z247,Z247⟩,⟨(R u93 Z1497 93),Z5540,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2329,(R Z6648 u108 108),Z2329,Z2329⟩,Z3261⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R (R Z4823 u60 60) u72 72) u124 124),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨Z1735,Z5712,Z1735,Z1735⟩,⟨(R u113 Z2518 113),(R Z6958 u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3566⟩,⟨⟨Z1003,Z5256,Z1003,Z1003⟩,⟨(R u109 Z1905 109),(R (R (R Z5982 u24 24) u68 68) u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2731,(R (R Z7506 u24 24) u88 88),Z2731,Z2731⟩,Z3811⟩,⟨⟨(R u93 Z1287 93),(R (R Z5400 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2116 109),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2952,(R Z7692 u92 92),Z2952,Z2952⟩,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4252,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1307,Z5410,Z1307,Z1307⟩,⟨Z2145,(R (R Z6462 u24 24) u88 88),Z2145,Z2145⟩,⟨Z2979,(R Z7740 u64 64),Z2979,Z2979⟩⟩,⟨⟨(R u14 Z261 14),Z4584,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R u29 Z1502 29),(R (R Z5556 u60 60) u124 124),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2334 45),Z6680,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u120 Z3298 120)⟩,⟨⟨(R (R (R Z745 u11 11) u13 13) u16 16),(R Z4829 u72 72),(R (R (R Z745 u11 11) u13 13) u16 16),(R (R (R Z745 u11 11) u13 13) u16 16)⟩,⟨Z1751,Z5720,Z1751,Z1751⟩,⟨(R u49 Z2523 49),(R (R (R Z6975 u24 24) u88 88) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3582⟩,⟨⟨Z1019,Z5262,Z1019,Z1019⟩,⟨Z1930,(R Z5996 u68 68),Z1930,Z1930⟩,⟨Z2754,(R (R (R Z7511 u24 24) u64 64) u88 88),Z2754,Z2754⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4318,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1360,Z5442,Z1360,Z1360⟩,⟨Z2192,(R Z6496 u92 92),Z2192,Z2192⟩,⟨Z3016,(R Z7775 u64 64),Z3016,Z3016⟩⟩,⟨⟨(R u39 Z320 39),(R (R Z4684 u60 60) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1553,Z5602,Z1553,Z1553⟩,⟨(R u45 Z2386 45),(R (R (R Z6819 u24 24) u68 68) u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4863 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1799,Z5752,Z1799,Z1799⟩,⟨(R u113 Z2556 113),Z7097,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3635⟩,⟨⟨Z1091,Z5301,Z1091,Z1091⟩,⟨Z1966,Z6070,Z1966,Z1966⟩,⟨Z2780,Z7620,Z2780,Z2780⟩,Z3878⟩⟩,⟨⟨⟨Z88,(R (R Z4412 u60 60) u124 124),Z88,Z88⟩,⟨Z1415,Z5474,Z1415,Z1415⟩,⟨Z2247,Z6552,Z2247,Z2247⟩,(R Z3050 u124 124)⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4769 u72 72),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u93 Z1591 93),(R (R Z5644 u60 60) u124 124),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2457 u16 16),(R (R Z6847 u64 64) u68 68),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3451⟩,⟨⟨Z932,Z5196,Z932,Z932⟩,⟨Z1827,Z5800,Z1827,Z1827⟩,⟨(R u113 Z2612 113),(R Z7120 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3708⟩,⟨⟨(R Z1144 u88 88),Z5335,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1996 39),(R (R (R Z6186 u24 24) u74 74) u88 88),(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2839 u103 103),(R (R Z7650 u24 24) u88 88),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(R Z4006 u72 72)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4531,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u93 Z1486 93),Z5516,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2317 109),(R Z6604 u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3206⟩,⟨⟨(R u76 (R u75 Z547 75) 76),(R Z4799 u72 72),(R u76 (R u75 Z547 75) 76),(R u76 (R u75 Z547 75) 76)⟩,⟨Z1659,Z5679,Z1659,Z1659⟩,⟨(R u113 Z2507 113),(R Z6871 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3505⟩,⟨⟨Z984,Z5225,Z984,Z984⟩,⟨Z1850,(R (R Z5860 u60 60) u124 124),Z1850,Z1850⟩,⟨(R u120 Z2661 120),(R (R (R Z7236 u24 24) u74 74) u88 88),(R u120 Z2661 120),(R u120 Z2661 120)⟩,Z3762⟩,⟨⟨(R Z1195 u88 88),Z5376,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u120 Z2068 120),Z6392,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R (R (R Z7667 u24 24) u88 88) u108 108),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩,(R Z4048 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4260,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1323,Z5417,Z1323,Z1323⟩,⟨Z2152,(R (R Z6470 u24 24) u88 88),Z2152,Z2152⟩,⟨Z2991,Z7745,Z2991,Z2991⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4611 u60 60) u124 124),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R (R Z5569 u60 60) u124 124),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R Z6734 u68 68),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(R u120 Z3305 120)⟩,⟨⟨(R u80 (R u75 Z755 75) 80),(R Z4838 u72 72),(R u80 (R u75 Z755 75) 80),(R u80 (R u75 Z755 75) 80)⟩,⟨Z1756,Z5732,Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R Z6982 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3595⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z5267,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1940,(R (R Z6003 u68 68) u108 108),Z1940,Z1940⟩,⟨(R u120 Z2763 120),Z7552,(R u120 Z2763 120),(R u120 Z2763 120)⟩,Z3848⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4334,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1381 u11 11),Z5454,(R Z1381 u11 11),(R Z1381 u11 11)⟩,⟨(R Z2211 u11 11),(R Z6516 u92 92),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R Z3020 u60 60),(R Z7786 u64 64),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4700 u60 60) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u29 Z1557 29),Z5607,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R (R Z6823 u24 24) u68 68) u88 88),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,Z3341⟩,⟨⟨Z906,(R Z4871 u72 72),Z906,Z906⟩,⟨(R Z1814 u103 103),(R (R Z5771 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2576 49),Z7101,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3642⟩,⟨⟨(R Z1116 u24 24),Z5306,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1971,Z6078,Z1971,Z1971⟩,⟨Z2802,(R (R (R (R Z7636 u24 24) u88 88) u92 92) u108 108),Z2802,Z2802⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4452,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1438 u12 12) u60 60),Z5480,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z6568 u64 64),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R u14 Z465 14),(R Z4782 u72 72),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R u93 Z1595 93),Z5652,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6851 u68 68),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3456⟩,⟨⟨Z941,(R (R Z5205 u60 60) u124 124),Z941,Z941⟩,⟨Z1831,Z5809,Z1831,Z1831⟩,⟨(R u113 Z2616 113),Z7139,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3726⟩,⟨⟨Z1148,Z5347,Z1148,Z1148⟩,⟨(R u39 Z2002 39),(R Z6204 u74 74),(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R u120 Z2871 120),(R (R Z7654 u24 24) u88 88),(R u120 Z2871 120),(R u120 Z2871 120)⟩,(R Z4015 u72 72)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4541 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1490 93),Z5527,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2321 109),Z6620,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3211⟩,⟨⟨(R u75 Z555 75),(R Z4804 u72 72),(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5695 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2511 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3528⟩,⟨⟨Z989,Z5233,Z989,Z989⟩,⟨(R (R Z1868 u68 68) u108 108),Z5868,(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R u120 Z2673 120),Z7496,(R u120 Z2673 120),(R u120 Z2673 120)⟩,Z3769⟩,⟨⟨(R Z1199 u88 88),Z5383,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2083,(R Z6408 u92 92),Z2083,Z2083⟩,⟨(R u113 Z2927 113),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4278,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1342,Z5429,Z1342,Z1342⟩,⟨Z2179,(R (R Z6478 u24 24) u88 88),Z2179,Z2179⟩,⟨(R Z2995 u124 124),(R Z7751 u108 108),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4656,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5579,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u109 Z2358 109),(R (R Z6759 u68 68) u74 74),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3318⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4849 u72 72),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1762,Z5737,Z1762,Z1762⟩,⟨(R u49 Z2531 49),Z7011,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3615⟩,⟨⟨(R u29 Z1044 29),Z5280,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1951,(R Z6012 u68 68),Z1951,Z1951⟩,⟨(R u120 Z2771 120),(R (R Z7569 u24 24) u88 88),(R u120 Z2771 120),(R u120 Z2771 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4360 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u75 Z1400 75),Z5459,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨(R u75 Z2231 75),(R Z6528 u92 92),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3041,(R Z7800 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R Z352 u103 103),Z4708,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u29 Z1567 29),Z5615,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2411 109),(R (R Z6831 u68 68) u92 92),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3357⟩,⟨⟨Z922,(R (R (R Z4886 u60 60) u72 72) u124 124),Z922,Z922⟩,⟨Z1819,Z5777,Z1819,Z1819⟩,⟨(R u49 Z2586 49),(R (R Z7109 u24 24) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3656⟩,⟨⟨(R Z1121 u24 24),Z5314,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1975,Z6118,Z1975,Z1975⟩,⟨(R Z2809 u56 56),(R (R (R Z7640 u24 24) u88 88) u92 92),(R Z2809 u56 56),(R Z2809 u56 56)⟩,Z3922⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z4494,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u29 Z1473 29),Z5498,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2300 45),(R Z6576 u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3158⟩,⟨⟨(R Z483 u12 12),(R Z4788 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R (R Z1628 u24 24) u64 64),(R (R Z5660 u60 60) u124 124),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u80 Z2476 80),(R Z6858 u68 68),(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3464⟩,⟨⟨Z960,Z5212,Z960,Z960⟩,⟨Z1835,Z5816,Z1835,Z1835⟩,⟨Z2644,(R (R (R Z7215 u24 24) u74 74) u88 88),Z2644,Z2644⟩,Z3733⟩,⟨⟨(R Z1171 u24 24),Z5358,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R u39 Z2034 39),(R Z6224 u74 74),(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u120 Z2878 120),(R (R (R Z7659 u24 24) u64 64) u88 88),(R u120 Z2878 120),(R u120 Z2878 120)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4546,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1494 93),Z5536,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2325 109),(R Z6636 u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3258⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4815 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5706 u60 60) u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2515 113),(R (R (R Z6905 u24 24) u74 74) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3540⟩,⟨⟨Z997,(R (R Z5244 u60 60) u124 124),Z997,Z997⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z5976 u68 68),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u113 Z2708 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3797⟩,⟨⟨(R u29 Z1267 29),Z5389,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2107,(R Z6424 u108 108),Z2107,Z2107⟩,⟨(R u113 Z2939 113),(R (R (R Z7681 u24 24) u64 64) u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1356 u74 74) u92 92),Z5437,(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R (R Z2186 u74 74) u108 108),(R (R Z6486 u24 24) u88 88),(R (R Z2186 u74 74) u108 108),(R (R Z2186 u74 74) u108 108)⟩,⟨Z2999,(R Z7762 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z300,Z4671,Z300,Z300⟩,⟨(R u93 Z1531 93),Z5586,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2382,(R (R (R Z6806 u24 24) u68 68) u88 88),Z2382,Z2382⟩,Z3325⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4857 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u39 Z1772 39),Z5745,(R u39 Z1772 39),(R u39 Z1772 39)⟩,⟨(R u113 Z2552 113),(R (R (R Z7041 u24 24) u74 74) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3619⟩,⟨⟨(R u93 Z1077 93),Z5293,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1960,(R (R Z6028 u64 64) u68 68),Z1960,Z1960⟩,⟨(R u120 Z2775 120),(R (R Z7574 u24 24) u88 88),(R u120 Z2775 120),(R u120 Z2775 120)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4378,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1404,Z5468,Z1404,Z1404⟩,⟨(R u75 Z2235 75),Z6540,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R Z3046 u124 124),(R (R Z7822 u64 64) u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z366,(R (R Z4726 u60 60) u124 124),Z366,Z366⟩,⟨(R u93 Z1581 93),Z5624,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2424 109),(R (R Z6841 u68 68) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3395⟩,⟨⟨Z927,(R (R (R Z4901 u60 60) u72 72) u124 124),Z927,Z927⟩,⟨Z1823,(R (R Z5786 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2602 113),(R (R Z7113 u24 24) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3682⟩,⟨⟨Z1140,Z5322,Z1140,Z1140⟩,⟨(R u39 Z1984 39),(R Z6166 u64 64),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u120 Z2820 120),(R (R (R Z7645 u24 24) u88 88) u108 108),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨Z148,Z4516,Z148,Z148⟩,⟨(R u29 Z1481 29),(R (R Z5506 u60 60) u124 124),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2313 109),(R Z6598 u64 64),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3183⟩,⟨⟨(R u76 (R u75 Z543 75) 76),(R Z4794 u72 72),(R u76 (R u75 Z543 75) 76),(R u76 (R u75 Z543 75) 76)⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R Z5669 u60 60) u124 124),(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2490 49),(R (R Z6864 u68 68) u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3489⟩,⟨⟨Z971,(R (R Z5219 u60 60) u124 124),Z971,Z971⟩,⟨Z1839,(R (R Z5850 u60 60) u124 124),Z1839,Z1839⟩,⟨(R Z2652 u60 60),(R (R (R Z7230 u24 24) u74 74) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3756⟩,⟨⟨Z1187,(R (R Z5370 u60 60) u124 124),Z1187,Z1187⟩,⟨Z2041,(R Z6360 u92 92),Z2041,Z2041⟩,⟨(R u120 (R Z2888 u88 88) 120),(R (R Z7663 u24 24) u88 88),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩,(R (R (R Z4040 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u14 Z249 14),Z4551,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨(R u93 Z1498 93),Z5545,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2330 45),(R (R Z6650 u64 64) u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3263⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),(R Z4824 u72 72),(R (R u14 (R Z694 u13 13) 14) u16 16),(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨Z1736,(R (R Z5714 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u113 Z2519 113),(R (R Z6959 u24 24) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3572⟩,⟨⟨Z1004,Z5257,Z1004,Z1004⟩,⟨(R u109 Z1906 109),(R (R (R Z5984 u24 24) u68 68) u88 88),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2734,(R (R Z7507 u24 24) u88 88),Z2734,Z2734⟩,Z3813⟩,⟨⟨(R u93 Z1292 93),Z5401,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2121 109),(R (R Z6454 u24 24) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2963,(R Z7707 u92 92),Z2963,Z2963⟩,(R (R Z4241 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4254,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1315,Z5411,Z1315,Z1315⟩,⟨Z2146,(R (R Z6464 u24 24) u88 88),Z2146,Z2146⟩,⟨Z2982,(R Z7741 u108 108),Z2982,Z2982⟩⟩,⟨⟨(R u14 Z262 14),Z4588,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5557,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2335 45),Z6692,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u120 Z3299 120)⟩,⟨⟨(R (R (R Z746 u11 11) u13 13) u16 16),(R (R (R Z4835 u60 60) u72 72) u124 124),(R (R (R Z746 u11 11) u13 13) u16 16),(R (R (R Z746 u11 11) u13 13) u16 16)⟩,⟨Z1752,(R (R Z5722 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u49 Z2524 49),(R (R Z6976 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3585⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z5263,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨Z1931,(R Z5998 u68 68),Z1931,Z1931⟩,⟨(R Z2755 u56 56),(R Z7520 u92 92),(R Z2755 u56 56),(R Z2755 u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1362,Z5449,Z1362,Z1362⟩,⟨Z2197,(R Z6500 u92 92),Z2197,Z2197⟩,⟨Z3017,(R Z7776 u108 108),Z3017,Z3017⟩⟩,⟨⟨Z340,Z4692,Z340,Z340⟩,⟨(R u29 Z1554 29),Z5603,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R (R Z6820 u24 24) u68 68) u88 88),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,Z3335⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4865 u60 60) u72 72) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1800,Z5754,Z1800,Z1800⟩,⟨(R u113 Z2557 113),Z7098,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3637⟩,⟨⟨Z1095,Z5302,Z1095,Z1095⟩,⟨Z1967,Z6072,Z1967,Z1967⟩,⟨Z2785,(R (R (R Z7633 u24 24) u88 88) u92 92),Z2785,Z2785⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4416,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1418,Z5475,Z1418,Z1418⟩,⟨Z2253,Z6556,Z2253,Z2253⟩,Z3051⟩,⟨⟨(R u1 Z414 1),(R Z4771 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1592 93),Z5646,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6848 u68 68),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3452⟩,⟨⟨Z933,Z5197,Z933,Z933⟩,⟨Z1828,(R (R Z5804 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2613 113),(R (R Z7127 u64 64) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3716⟩,⟨⟨(R Z1145 u88 88),(R (R Z5337 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1998 39),(R (R Z6192 u74 74) u92 92),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u120 Z2867 120),(R (R (R Z7651 u24 24) u64 64) u88 88),(R u120 Z2867 120),(R u120 Z2867 120)⟩,(R Z4007 u72 72)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4534,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u93 Z1487 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2318 109),Z6606,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3207⟩,⟨⟨(R u76 (R u75 Z548 75) 76),(R Z4801 u72 72),(R u76 (R u75 Z548 75) 76),(R u76 (R u75 Z548 75) 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5688,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2508 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3512⟩,⟨⟨Z985,Z5229,Z985,Z985⟩,⟨Z1856,(R (R Z5861 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u120 Z2666 120),(R (R (R (R Z7237 u24 24) u64 64) u74 74) u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩,Z3763⟩,⟨⟨(R Z1196 u88 88),(R (R Z5379 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u120 Z2070 120),Z6396,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u49 Z2895 49),(R (R (R Z7668 u24 24) u88 88) u108 108),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4262,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1327,Z5425,Z1327,Z1327⟩,⟨Z2156,(R (R Z6472 u24 24) u88 88),Z2156,Z2156⟩,⟨Z2992,(R Z7747 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z283,(R (R Z4612 u60 60) u124 124),Z283,Z283⟩,⟨(R u29 Z1507 29),(R (R Z5574 u60 60) u124 124),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R (R Z6736 u24 24) u68 68) u88 88),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u120 Z3310 120)⟩,⟨⟨(R u80 Z759 80),(R Z4840 u72 72),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1759,Z5733,Z1759,Z1759⟩,⟨(R u49 Z2528 49),(R Z6984 u92 92),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3596⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R Z5274 u60 60) u124 124),(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1943,(R (R Z6004 u68 68) u108 108),Z1943,Z1943⟩,⟨(R u120 Z2764 120),Z7554,(R u120 Z2764 120),(R u120 Z2764 120)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4336,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1382,Z5455,Z1382,Z1382⟩,⟨(R Z2215 u11 11),(R Z6520 u92 92),(R Z2215 u11 11),(R Z2215 u11 11)⟩,⟨(R Z3023 u60 60),(R Z7790 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4702,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1564 29),Z5610,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R (R Z6825 u24 24) u68 68) u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,Z3351⟩,⟨⟨Z907,(R (R (R Z4873 u60 60) u72 72) u124 124),Z907,Z907⟩,⟨Z1815,Z5772,Z1815,Z1815⟩,⟨(R u49 Z2577 49),Z7103,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3647⟩,⟨⟨(R Z1117 u24 24),(R (R Z5310 u60 60) u124 124),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1972,Z6080,Z1972,Z1972⟩,⟨(R u39 Z2804 39),(R (R (R Z7637 u24 24) u88 88) u92 92),(R u39 Z2804 39),(R u39 Z2804 39)⟩,Z3884⟩⟩,⟨⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z4457 u60 60) u124 124),(R u75 (R u65 Z125 65) 75),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u29 Z1468 29),Z5488,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6570,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u14 Z466 14),(R Z4783 u72 72),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1604,Z5654,Z1604,Z1604⟩,⟨Z2469,(R (R Z6855 u64 64) u68 68),Z2469,Z2469⟩,Z3458⟩,⟨⟨Z953,Z5207,Z953,Z953⟩,⟨Z1832,Z5810,Z1832,Z1832⟩,⟨(R u113 Z2617 113),Z7141,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3729⟩,⟨⟨Z1161,(R (R Z5349 u60 60) u124 124),Z1161,Z1161⟩,⟨Z2030,(R (R Z6208 u74 74) u108 108),Z2030,Z2030⟩,⟨(R u120 Z2872 120),(R (R Z7655 u24 24) u88 88),(R u120 Z2872 120),(R u120 Z2872 120)⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4542 u60 60) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1491 93),(R (R Z5529 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2322 109),(R Z6628 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u75 Z558 75),(R (R (R Z4810 u60 60) u72 72) u124 124),(R u75 Z558 75),(R u75 Z558 75)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5699 u60 60) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2512 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3531⟩,⟨⟨Z991,Z5234,Z991,Z991⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5872 u60 60) u124 124),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2678 u124 124),Z7498,(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z3773⟩,⟨⟨Z1200,Z5385,Z1200,Z1200⟩,⟨(R u45 Z2084 45),Z6412,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2928 113),(R (R Z7673 u24 24) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4288,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1351,Z5430,Z1351,Z1351⟩,⟨(R Z2183 u108 108),(R (R Z6480 u24 24) u88 88),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2996 u124 124),(R (R Z7753 u64 64) u108 108),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),(R (R Z4662 u60 60) u124 124),(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1527 93),Z5580,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3320⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),(R Z4850 u72 72),(R u80 (R (R Z827 u72 72) u78 78) 80),(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨Z1763,(R (R Z5740 u60 60) u124 124),Z1763,Z1763⟩,⟨(R u49 Z2532 49),(R Z7015 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3616⟩,⟨⟨Z1065,(R (R Z5282 u60 60) u124 124),Z1065,Z1065⟩,⟨Z1953,(R Z6016 u68 68),Z1953,Z1953⟩,⟨(R u120 Z2772 120),(R (R Z7570 u24 24) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4362,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1401,(R (R Z5461 u60 60) u124 124),Z1401,Z1401⟩,⟨Z2232,Z6534,Z2232,Z2232⟩,⟨Z3042,(R Z7801 u108 108),Z3042,Z3042⟩⟩,⟨⟨Z354,(R (R Z4722 u60 60) u124 124),Z354,Z354⟩,⟨(R u29 Z1568 29),Z5616,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2412 109),(R (R Z6837 u68 68) u92 92),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3359⟩,⟨⟨Z923,(R Z4888 u72 72),Z923,Z923⟩,⟨Z1820,Z5778,Z1820,Z1820⟩,⟨(R u49 Z2587 49),(R (R Z7110 u24 24) u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3672⟩,⟨⟨Z1127,Z5315,Z1127,Z1127⟩,⟨Z1976,Z6120,Z1976,Z1976⟩,⟨(R u120 Z2815 120),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u92 92),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z4496,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u29 Z1474 29),(R (R Z5500 u60 60) u124 124),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2303 45),Z6580,(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u76 (R u75 Z539 75) 76),(R Z4789 u72 72),(R u76 (R u75 Z539 75) 76),(R u76 (R u75 Z539 75) 76)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5661,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u80 Z2477 80),(R Z6860 u68 68),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3465⟩,⟨⟨Z967,Z5213,Z967,Z967⟩,⟨Z1836,Z5841,Z1836,Z1836⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z7219 u74 74),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩,Z3735⟩,⟨⟨(R Z1172 u24 24),(R (R Z5360 u60 60) u124 124),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u39 Z2035 39),(R Z6228 u74 74),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u120 Z2880 120),(R (R (R Z7660 u24 24) u88 88) u108 108),(R u120 Z2880 120),(R u120 Z2880 120)⟩,(R (R (R Z4037 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4547,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1495 93),Z5537,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2326 109),(R Z6640 u108 108),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3259⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4817 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1712,Z5707,Z1712,Z1712⟩,⟨(R u113 Z2516 113),(R (R Z6947 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3543⟩,⟨⟨Z998,Z5253,Z998,Z998⟩,⟨(R u45 (R u39 Z1885 39) 45),(R Z5978 u68 68),(R u45 (R u39 Z1885 39) 45),(R u45 (R u39 Z1885 39) 45)⟩,⟨(R u113 Z2713 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3799⟩,⟨⟨(R u93 Z1281 93),Z5397,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2110 109),Z6432,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2942,(R (R (R Z7687 u24 24) u64 64) u88 88),Z2942,Z2942⟩,Z4220⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4310,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1357 u74 74) u92 92),Z5438,(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R Z2187 u74 74),(R (R Z6488 u24 24) u88 88),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z3011,(R Z7769 u108 108),Z3011,Z3011⟩⟩,⟨⟨Z308,Z4672,Z308,Z308⟩,⟨(R u93 Z1533 93),Z5588,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),(R Z6813 u68 68),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3326⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4858 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u39 Z1782 39),Z5746,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨(R u113 Z2553 113),(R Z7044 u74 74),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3620⟩,⟨⟨(R u93 Z1082 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1961,(R (R Z6054 u24 24) u88 88),Z1961,Z1961⟩,⟨(R u120 Z2776 120),(R (R (R Z7577 u24 24) u64 64) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4402,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u75 Z1406 75),(R (R Z5470 u60 60) u124 124),(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R Z2236 u108 108),(R Z6542 u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3047 u124 124),(R (R Z7826 u64 64) u108 108),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4727 u60 60) u124 124),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u93 Z1582 93),(R (R Z5635 u60 60) u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2435,(R Z6842 u68 68),Z2435,Z2435⟩,Z3399⟩,⟨⟨Z929,(R (R (R Z4902 u60 60) u72 72) u124 124),Z929,Z929⟩,⟨Z1824,(R (R Z5787 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2603 113),(R (R Z7115 u24 24) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3684⟩,⟨⟨Z1141,(R (R Z5324 u60 60) u124 124),Z1141,Z1141⟩,⟨(R u39 Z1987 39),(R Z6168 u64 64),(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u120 Z2822 120),(R (R Z7646 u24 24) u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(R Z3995 u72 72)⟩⟩,⟨⟨⟨Z160,Z4519,Z160,Z160⟩,⟨(R u29 (R Z1483 u13 13) 29),(R (R Z5507 u60 60) u124 124),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u109 Z2314 109),(R Z6600 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3195⟩,⟨⟨(R u76 (R u75 Z544 75) 76),(R (R (R Z4796 u60 60) u72 72) u124 124),(R u76 (R u75 Z544 75) 76),(R u76 (R u75 Z544 75) 76)⟩,⟨(R u80 Z1642 80),Z5671,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u49 Z2492 49),(R (R Z6866 u68 68) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3493⟩,⟨⟨Z979,Z5220,Z979,Z979⟩,⟨Z1840,(R (R Z5851 u60 60) u124 124),Z1840,Z1840⟩,⟨(R (R Z2653 u56 56) u60 60),(R (R (R Z7232 u24 24) u74 74) u88 88),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩,Z3758⟩,⟨⟨Z1191,Z5371,Z1191,Z1191⟩,⟨Z2045,Z6366,Z2045,Z2045⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7664 u24 24) u88 88),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩,(R Z4043 u72 72)⟩⟩,⟨⟨⟨(R u14 Z255 14),Z4564,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨(R u93 Z1499 93),(R (R Z5548 u60 60) u124 124),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2331 45),(R (R Z6652 u64 64) u108 108),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u120 Z3292 120)⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),(R Z4825 u72 72),(R (R u14 (R Z695 u13 13) 14) u16 16),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨Z1737,Z5715,Z1737,Z1737⟩,⟨(R u113 Z2520 113),(R (R (R Z6971 u24 24) u88 88) u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3575⟩,⟨⟨Z1005,Z5258,Z1005,Z1005⟩,⟨(R u109 Z1917 109),(R (R Z5986 u68 68) u92 92),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2742,(R (R Z7508 u24 24) u88 88),Z2742,Z2742⟩,Z3817⟩,⟨⟨(R u93 Z1293 93),Z5403,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2122 109),(R (R Z6456 u24 24) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2965,(R (R (R Z7717 u64 64) u92 92) u108 108),Z2965,Z2965⟩,(R (R Z4242 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4256,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1321,(R (R Z5415 u60 60) u124 124),Z1321,Z1321⟩,⟨Z2150,(R (R (R Z6466 u24 24) u88 88) u108 108),Z2150,Z2150⟩,⟨Z2989,Z7742,Z2989,Z2989⟩⟩,⟨⟨Z263,Z4596,Z263,Z263⟩,⟨(R u29 Z1504 29),Z5558,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (R (R Z6719 u24 24) u68 68) u88 88),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,Z3300⟩,⟨⟨(R (R (R Z747 u11 11) u13 13) u16 16),(R Z4836 u72 72),(R (R (R Z747 u11 11) u13 13) u16 16),(R (R (R Z747 u11 11) u13 13) u16 16)⟩,⟨Z1753,Z5723,Z1753,Z1753⟩,⟨(R u49 Z2525 49),(R (R Z6979 u24 24) u88 88),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3589⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5265 u60 60) u124 124),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1936,(R Z6000 u68 68),Z1936,Z1936⟩,⟨(R Z2757 u56 56),(R (R Z7521 u64 64) u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩,Z3845⟩⟩,⟨⟨⟨Z35,Z4326,Z35,Z35⟩,⟨Z1367,(R (R Z5451 u60 60) u124 124),Z1367,Z1367⟩,⟨Z2203,(R (R Z6508 u92 92) u108 108),Z2203,Z2203⟩,⟨Z3018,(R Z7777 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z343,(R (R Z4698 u60 60) u124 124),Z343,Z343⟩,⟨(R u29 Z1555 29),(R (R Z5605 u60 60) u124 124),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2394 45),(R (R (R Z6821 u24 24) u68 68) u88 88),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3337⟩,⟨⟨Z883,(R Z4866 u72 72),Z883,Z883⟩,⟨(R Z1812 u103 103),(R (R Z5758 u60 60) u124 124),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2558 113),Z7099,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3639⟩,⟨⟨Z1102,(R (R Z5304 u60 60) u124 124),Z1102,Z1102⟩,⟨Z1968,(R Z6074 u108 108),Z1968,Z1968⟩,⟨Z2787,(R (R (R Z7634 u24 24) u88 88) u92 92),Z2787,Z2787⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4432,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1424,Z5476,Z1424,Z1424⟩,⟨(R Z2263 u60 60),Z6560,(R Z2263 u60 60),(R Z2263 u60 60)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u1 Z415 1),(R Z4775 u72 72),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u93 Z1593 93),(R (R Z5650 u60 60) u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6849 u68 68) u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3454⟩,⟨⟨Z934,Z5202,Z934,Z934⟩,⟨Z1829,Z5806,Z1829,Z1829⟩,⟨(R u113 Z2614 113),(R Z7130 u108 108),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3722⟩,⟨⟨Z1146,Z5340,Z1146,Z1146⟩,⟨(R u39 Z1999 39),(R Z6196 u74 74),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u120 Z2868 120),(R (R Z7652 u24 24) u88 88),(R u120 Z2868 120),(R u120 Z2868 120)⟩,(R Z4008 u72 72)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4535,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R u93 Z1488 93),Z5521,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2319 109),Z6608,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3208⟩,⟨⟨(R u75 Z550 75),(R Z4802 u72 72),(R u75 Z550 75),(R u75 Z550 75)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5690 u60 60) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6874 u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3525⟩,⟨⟨Z986,Z5230,Z986,Z986⟩,⟨(R Z1865 u108 108),(R (R Z5866 u60 60) u124 124),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u120 Z2667 120),(R (R Z7291 u64 64) u74 74),(R u120 Z2667 120),(R u120 Z2667 120)⟩,Z3764⟩,⟨⟨(R Z1197 u88 88),Z5380,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u120 Z2073 120),(R (R Z6402 u24 24) u88 88),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u49 Z2902 49),(R (R (R Z7669 u24 24) u88 88) u108 108),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z4194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4270,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1329,Z5426,Z1329,Z1329⟩,⟨Z2157,(R (R Z6474 u24 24) u88 88),Z2157,Z2157⟩,⟨(R Z2993 u124 124),(R Z7748 u108 108),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z292,Z4619,Z292,Z292⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5576,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u109 Z2356 109),(R (R Z6737 u68 68) u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3313 u124 124)⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R (R (R Z4846 u60 60) u72 72) u124 124),(R u80 (R u76 Z809 76) 80),(R u80 (R u76 Z809 76) 80)⟩,⟨Z1760,(R (R Z5735 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u49 Z2529 49),(R Z6987 u92 92),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3613⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z5276,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1946,(R Z6006 u68 68),Z1946,Z1946⟩,⟨Z2768,(R (R (R Z7567 u24 24) u88 88) u92 92),Z2768,Z2768⟩,Z3853⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4343,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1383 u11 11),Z5457,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2229,(R Z6524 u92 92),Z2229,Z2229⟩,⟨Z3037,(R Z7797 u108 108),Z3037,Z3037⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4704,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u29 Z1565 29),Z5611,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2398 45),(R (R (R Z6826 u24 24) u68 68) u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3352⟩,⟨⟨Z920,(R Z4874 u72 72),Z920,Z920⟩,⟨(R Z1817 u103 103),Z5774,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2578 49),(R (R (R Z7107 u24 24) u88 88) u92 92),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3649⟩,⟨⟨(R Z1118 u24 24),(R (R Z5311 u60 60) u124 124),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1973,Z6092,Z1973,Z1973⟩,⟨Z2805,(R (R (R Z7638 u24 24) u88 88) u92 92),Z2805,Z2805⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4458 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u29 Z1470 29),(R (R Z5491 u60 60) u124 124),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2297 45),Z6572,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u14 Z476 14),(R Z4786 u72 72),(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1606,Z5656,Z1606,Z1606⟩,⟨(R u80 Z2470 80),(R (R Z6856 u68 68) u108 108),(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3460⟩,⟨⟨Z954,Z5209,Z954,Z954⟩,⟨Z1833,(R (R Z5814 u60 60) u124 124),Z1833,Z1833⟩,⟨Z2626,(R Z7151 u64 64),Z2626,Z2626⟩,Z3730⟩,⟨⟨Z1167,Z5352,Z1167,Z1167⟩,⟨(R u39 Z2031 39),(R Z6212 u74 74),(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u120 Z2874 120),(R (R Z7656 u24 24) u88 88),(R u120 Z2874 120),(R u120 Z2874 120)⟩,(R Z4023 u72 72)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4543 u60 60) u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1492 93),Z5532,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2323 109),(R Z6630 u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u75 Z564 75),(R Z4811 u72 72),(R u75 Z564 75),(R u75 Z564 75)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5701,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2513 113),(R Z6890 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3536⟩,⟨⟨Z992,Z5236,Z992,Z992⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5956 u68 68),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R u49 Z2682 49),(R (R (R Z7501 u24 24) u88 88) u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3793⟩,⟨⟨Z1254,(R (R Z5387 u60 60) u124 124),Z1254,Z1254⟩,⟨(R u45 Z2095 45),Z6416,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u113 Z2933 113),(R (R (R Z7677 u24 24) u64 64) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4294,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1354 u74 74) u92 92),Z5432,(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R (R Z2184 u74 74) u108 108),(R (R Z6482 u24 24) u88 88),(R (R Z2184 u74 74) u108 108),(R (R Z2184 u74 74) u108 108)⟩,⟨Z2997,Z7754,Z2997,Z2997⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4663 u60 60) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1528 93),(R (R Z5584 u60 60) u124 124),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2361 109),(R Z6801 u68 68),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4852 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1765,Z5742,Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R (R Z7021 u64 64) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3617⟩,⟨⟨(R u93 Z1070 93),Z5283,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1956,(R Z6020 u68 68),Z1956,Z1956⟩,⟨(R u120 Z2773 120),(R (R (R Z7571 u24 24) u88 88) u108 108),(R u120 Z2773 120),(R u120 Z2773 120)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4366,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u75 Z1402 75),Z5462,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u75 Z2233 75),Z6536,(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3043,(R (R Z7802 u64 64) u108 108),Z3043,Z3043⟩⟩,⟨⟨Z357,(R (R Z4723 u60 60) u124 124),Z357,Z357⟩,⟨(R u29 Z1569 29),Z5620,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2420 109),(R Z6839 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3392⟩,⟨⟨Z924,(R (R (R Z4891 u60 60) u72 72) u124 124),Z924,Z924⟩,⟨Z1821,(R (R Z5780 u60 60) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2589 49),(R (R (R Z7111 u24 24) u88 88) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3675⟩,⟨⟨Z1128,Z5316,Z1128,Z1128⟩,⟨(R u39 Z1980 39),(R (R Z6122 u24 24) u88 88),(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R u120 Z2817 120),(R (R Z7643 u24 24) u88 88),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4502 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1476 29),Z5501,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2306 45),Z6588,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u76 (R u75 Z541 75) 76),(R Z4790 u72 72),(R u76 (R u75 Z541 75) 76),(R u76 (R u75 Z541 75) 76)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5662,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u80 Z2481 80),(R (R Z6862 u64 64) u68 68),(R u80 Z2481 80),(R u80 Z2481 80)⟩,Z3467⟩,⟨⟨Z968,Z5216,Z968,Z968⟩,⟨Z1837,(R (R Z5844 u60 60) u124 124),Z1837,Z1837⟩,⟨(R (R Z2650 u56 56) u60 60),(R (R (R (R Z7227 u24 24) u74 74) u88 88) u92 92),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩,Z3738⟩,⟨⟨(R Z1173 u24 24),Z5364,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R u39 Z2037 39),(R (R Z6354 u24 24) u88 88),(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u120 Z2883 120),(R (R Z7661 u24 24) u88 88),(R u120 Z2883 120),(R u120 Z2883 120)⟩,(R (R (R Z4038 u60 60) u72 72) u124 124)⟩⟩,⟨⟨⟨Z244,Z4548,Z244,Z244⟩,⟨(R u93 Z1496 93),(R (R Z5539 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2328 109),(R Z6644 u108 108),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3260⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),(R Z4819 u72 72),(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨Z1734,Z5708,Z1734,Z1734⟩,⟨(R u113 Z2517 113),Z6956,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3564⟩,⟨⟨Z999,(R (R Z5255 u60 60) u124 124),Z999,Z999⟩,⟨(R u45 (R u39 Z1886 39) 45),(R Z5980 u68 68),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u113 Z2719 113),(R (R (R Z7505 u24 24) u88 88) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3810⟩,⟨⟨(R u93 Z1286 93),Z5398,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2115 109),(R (R (R Z6450 u24 24) u88 88) u92 92),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2946,(R Z7689 u92 92),Z2946,Z2946⟩,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4314,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1358 u74 74),(R (R Z5440 u60 60) u124 124),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2188 u74 74) u108 108),(R (R (R Z6490 u24 24) u64 64) u88 88),(R (R Z2188 u74 74) u108 108),(R (R Z2188 u74 74) u108 108)⟩,⟨Z3012,Z7770,Z3012,Z3012⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4682 u60 60) u124 124),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨(R u93 Z1535 93),Z5593,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),(R Z6815 u68 68),(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4859 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u39 Z1783 39),(R (R Z5750 u60 60) u124 124),(R u39 Z1783 39),(R u39 Z1783 39)⟩,⟨(R u113 Z2554 113),(R (R Z7083 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3632⟩,⟨⟨(R u93 Z1083 93),Z5296,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1962,(R (R Z6056 u24 24) u88 88),Z1962,Z1962⟩,⟨Z2777,(R Z7605 u108 108),Z2777,Z2777⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4404,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1408 u92 92),Z5471,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2243,(R Z6544 u108 108),Z2243,Z2243⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z375 u16 16),(R (R Z4728 u60 60) u124 124),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5640 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2446,(R Z6843 u68 68),Z2446,Z2446⟩,Z3413⟩,⟨⟨Z930,(R Z4903 u72 72),Z930,Z930⟩,⟨Z1825,Z5797,Z1825,Z1825⟩,⟨(R u113 Z2604 113),(R (R Z7116 u24 24) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3688⟩,⟨⟨(R Z1142 u88 88),Z5325,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1989 39),(R Z6180 u74 74),(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨Z2828,(R (R Z7647 u24 24) u88 88),Z2828,Z2828⟩,(R Z3999 u72 72)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4520,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u93 Z1484 93),Z5508,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2315 109),(R Z6602 u108 108),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3202⟩,⟨⟨(R u76 (R u75 Z545 75) 76),(R Z4797 u72 72),(R u76 (R u75 Z545 75) 76),(R u76 (R u75 Z545 75) 76)⟩,⟨(R u80 Z1648 80),Z5675,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2505 49),(R (R (R Z6868 u64 64) u68 68) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3495⟩,⟨⟨Z980,Z5221,Z980,Z980⟩,⟨Z1845,Z5852,Z1845,Z1845⟩,⟨(R (R Z2654 u56 56) u60 60),(R (R (R Z7233 u24 24) u74 74) u88 88),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩,Z3759⟩,⟨⟨Z1192,Z5373,Z1192,Z1192⟩,⟨Z2048,Z6368,Z2048,Z2048⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z7665 u24 24) u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u14 Z256 14),(R (R Z4579 u60 60) u124 124),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1500,Z5553,Z1500,Z1500⟩,⟨(R u45 Z2332 45),Z6656,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3293⟩,⟨⟨(R u14 (R Z696 u13 13) 14),(R Z4827 u72 72),(R u14 (R Z696 u13 13) 14),(R u14 (R Z696 u13 13) 14)⟩,⟨Z1749,Z5716,Z1749,Z1749⟩,⟨(R u113 Z2521 113),(R (R Z6973 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3578⟩,⟨⟨Z1009,Z5259,Z1009,Z1009⟩,⟨(R Z1920 u103 103),(R (R Z5988 u68 68) u92 92),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2743,(R (R Z7509 u24 24) u88 88),Z2743,Z2743⟩,Z3818⟩,⟨⟨(R u93 Z1299 93),(R (R Z5405 u60 60) u124 124),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2128 109),(R (R Z6458 u24 24) u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R Z2970 u60 60),Z7733,(R Z2970 u60 60),(R Z2970 u60 60)⟩,(R (R Z4243 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25376 ok25376)
