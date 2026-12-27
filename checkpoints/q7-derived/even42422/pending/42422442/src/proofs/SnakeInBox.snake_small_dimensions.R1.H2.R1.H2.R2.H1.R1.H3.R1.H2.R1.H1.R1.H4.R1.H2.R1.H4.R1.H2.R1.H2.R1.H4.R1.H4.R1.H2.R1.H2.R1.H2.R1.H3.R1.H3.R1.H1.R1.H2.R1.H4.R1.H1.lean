import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s28536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 684626312694005776) (lf 57349) (lf 57349)) (node (lf 10551960982613777399822) (lf 139647641436176) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1630403) (lf 9371900858127027437632) (lf 1630403) (lf 1630403)) (node (lf 16040927463) (lf 15838838796) (lf 16040927463) (lf 16040927463))) (node (node (lf 22541666230281) (lf 13087506460) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053936882281627786) (lf 10469310492) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 182524299526212) (lf 1071941933398343700) (lf 182524299526212) (lf 182524299526212)) (node (lf 17114783927) (lf 101165136543766) (lf 17114783927) (lf 17114783927))) (node (node (lf 44531361898509) (lf 864785697394393132) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322458773) (lf 8264961087021922041886) (lf 134702322458773) (lf 134702322458773)) (node (lf 12617996332616565440534) (lf 936845489918836784) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3178761) (lf 107764488110136) (lf 3178761) (lf 3178761))) (node (node (lf 47832447000599) (lf 1008913531800387648) (lf 47832447000599) (lf 47832447000599)) (node (lf 1548443) (lf 9371756731943835041836) (lf 1548443) (lf 1548443)) (node (lf 17114587351) (lf 1153003977105915912) (lf 17114587351) (lf 17114587351)) (node (lf 3457353) (lf 9076590809066900946982) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335443) (lf 963849490866397200) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 7379400274593406222360) (lf 1351717) (lf 1351717)) (node (lf 14430052551) (lf 1130500272620437512) (lf 14430052551) (lf 14430052551)) (node (lf 15906726091) (lf 101164599672846) (lf 15906726091) (lf 15906726091))) (node (node (lf 7379382255801213173892) (lf 1144021518205829148) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 130304007577741) (lf 123155772080156) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040648847) (lf 16845766704) (lf 16040648847) (lf 16040648847)) (node (lf 17248985321) (lf 6494001593950499291158) (lf 17248985321) (lf 17248985321))) (node (node (lf 97316510998665) (lf 12885450816) (lf 97316510998665) (lf 97316510998665)) (node (lf 101717107859607) (lf 11543085096) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101255881) (lf 936856485035114564) (lf 15101255881) (lf 15101255881)) (node (lf 3375389) (lf 15839313990) (lf 3375389) (lf 3375389))) (node (node (lf 118209782145171) (lf 1008923970718318659) (lf 118209782145171) (lf 118209782145171)) (node (lf 4094074925) (lf 109963377180726) (lf 4094074925) (lf 4094074925)) (node (lf 1153045214564942032) (lf 8560027915313891016712) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440987) (lf 7305793455477668479024) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221568645) (lf 774708756306296856) (lf 13221568645) (lf 13221568645)) (node (lf 10847144904496058220550) (lf 98966247473176) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729259970569) (lf 698140415009931276) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449747505) (lf 91269397528596) (lf 7449747505) (lf 7449747505))) (node (node (lf 1946263557) (lf 900806791725080606) (lf 1946263557) (lf 1946263557)) (node (lf 4362477609) (lf 8265042150715703230492) (lf 4362477609) (lf 4362477609)) (node (lf 15101206729) (lf 16375832692) (lf 15101206729) (lf 15101206729)) (node (lf 3113020) (lf 1062977065475440662) (lf 3113020) (lf 3113020))) (node (node (lf 12013723795) (lf 878301994975412276) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558569) (lf 900818886352863272) (lf 35737953558569) (lf 35737953558569)) (node (lf 778315) (lf 1107994367903711259) (lf 778315) (lf 778315)) (node (lf 3227943) (lf 17181818990) (lf 3227943) (lf 3227943))) (node (node (lf 10330428896601853558792) (lf 85771570872336) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 4228309023) (lf 123159664394326) (lf 4228309023) (lf 4228309023)) (node (lf 1925315) (lf 7305739390291907379208) (lf 1925315) (lf 1925315)) (node (lf 3342697) (lf 7674728341350577111096) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2617434119) (lf 954846689523949592) (lf 2617434119) (lf 2617434119)) (node (lf 31338833174537) (lf 8265006119719660945432) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 882790748645785614) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443547829) (lf 9002839851673342902292) (lf 16443547829) (lf 16443547829))) (node (node (lf 17043571204107) (lf 107214597963816) (lf 17043571204107) (lf 17043571204107)) (node (lf 8929043885775664726162) (lf 8264916051025648255006) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1531287650685304852) (lf 1130537657895387172) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 17248821441) (lf 101166210285606) (lf 17248821441) (lf 17248821441))) (node (node (lf 99516339658901) (lf 878307492667850806) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288703129) (lf 963880277192015912) (lf 106115288703129) (lf 106115288703129)) (node (lf 9224371956932425629850) (lf 81372987424776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375425) (lf 1062950678135504932) (lf 3375425) (lf 3375425))) (node (node (lf 1286299) (lf 864770297587630096) (lf 1286299) (lf 1286299)) (node (lf 1441187618913452080) (lf 9371909858729212428340) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 16443613413) (lf 1153035862943596552) (lf 16443613413) (lf 16443613413)) (node (lf 3375485) (lf 140753327652932) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1106053) (lf 711647910458277904) (lf 1106053) (lf 1106053)) (node (lf 999903581552459926) (lf 9371756716550672252944) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 6778691653) (lf 9371900862525073948744) (lf 6778691653) (lf 6778691653)) (node (lf 16040911047) (lf 6493992581253686394892) (lf 16040911047) (lf 16040911047))) (node (node (lf 79790579942186610048679940) (lf 864780749122306076) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11068262641749675245580) (lf 900805692213231644) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 182524299477004) (lf 747682760361295894) (lf 182524299477004) (lf 182524299477004)) (node (lf 140204310323383) (lf 127553416003606) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 26939175837705) (lf 954857684640227372) (lf 26939175837705) (lf 26939175837705)) (node (lf 9002839869819446395028) (lf 7896071241543333707806) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134423) (lf 140749300785200) (lf 14430134423) (lf 14430134423)) (node (lf 3326217) (lf 15839199288) (lf 3326217) (lf 3326217))) (node (node (lf 47832447049751) (lf 954873077803057219) (lf 47832447049751) (lf 47832447049751)) (node (lf 1564827) (lf 8265006130714777223212) (lf 1564827) (lf 1564827)) (node (lf 17114587295) (lf 101164197019656) (lf 17114587295) (lf 17114587295)) (node (lf 3457357) (lf 9002839861568947552294) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 1144003925214478352) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044026257412) (lf 7379409281792660979736) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430036103) (lf 1130511267736879112) (lf 14430036103) (lf 14430036103)) (node (lf 130307833233580) (lf 6789140487533087719438) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 900803498022609028) (lf 774706001822973982) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707655931444491223180) (lf 8264952078723155656732) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1071978771065159822) (lf 13154607172) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 2007225) (lf 1153018271696814102) (lf 2007225) (lf 2007225))) (node (node (lf 792713258540826760) (lf 13422362691) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 105015642742935) (lf 954857684640038952) (lf 105015642742935) (lf 105015642742935)) (node (lf 1761433) (lf 138004548583492) (lf 1761433) (lf 1761433)) (node (lf 3490077) (lf 127557308317776) (lf 3490077) (lf 3490077))) (node (node (lf 118209782145159) (lf 1144037459110920259) (lf 118209782145159) (lf 118209782145159)) (node (lf 499757) (lf 139650191573046) (lf 499757) (lf 499757)) (node (lf 843811) (lf 6789149491433807593480) (lf 843811) (lf 843811)) (node (lf 3375457) (lf 8560181059691454447664) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11074183301) (lf 810737553325326360) (lf 11074183301) (lf 11074183301)) (node (lf 100066766635142) (lf 116558433779736) (lf 100066766635142) (lf 100066766635142)) (node (lf 114912455614661) (lf 792718755963994124) (lf 114912455614661) (lf 114912455614661)) (node (lf 202317119488048) (lf 114359142055956) (lf 202317119488048) (lf 202317119488048))) (node (node (lf 95118293049483) (lf 963857187447791646) (lf 95118293049483) (lf 95118293049483)) (node (lf 105564995944592) (lf 9371900838335818137628) (lf 105564995944592) (lf 105564995944592)) (node (lf 123159329702032) (lf 2097307) (lf 123159329702032) (lf 123159329702032)) (node (lf 1720444884026638398) (lf 96768029491236) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 15944596496403) (lf 900818886352986164) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953542169) (lf 864791188308672552) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810643) (lf 1130531063778312272) (lf 1810643) (lf 1810643)) (node (lf 3457325) (lf 6494001601647080685604) (lf 3457325) (lf 3457325))) (node (node (lf 1261038683667202056) (lf 7822122127965194256400) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953575583) (lf 8264961099116549947444) (lf 12953575583) (lf 12953575583)) (node (lf 1597603) (lf 1153022668803866632) (lf 1597603) (lf 1597603)) (node (lf 3457393) (lf 8560226100085774745656) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10134560903) (lf 1144003925751349272) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 9371846792941266337816) (lf 26940786647049) (lf 26940786647049)) (node (lf 15638077641) (lf 1130534357884059662) (lf 15638077641) (lf 15638077641)) (node (lf 69826975260759) (lf 8560172037099036901396) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1215988393138315270) (lf 109955995164712) (lf 1215988393138315270) (lf 1215988393138315270)) (node (lf 64325255864341) (lf 105563719991326) (lf 64325255864341) (lf 64325255864341)) (node (lf 117112149942421) (lf 828753601303609382) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195139) (lf 127554489745446) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626117) (lf 954863182198366262) (lf 99516339626117) (lf 99516339626117)) (node (lf 864792845495992472) (lf 1008923970718318632) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 123160135106716) (lf 7305577260705321746440) (lf 123160135106716) (lf 123160135106716)) (node (lf 3522881) (lf 9076680879959936892964) (lf 3522881) (lf 3522881))) (node (node (lf 1286173) (lf 94567664025616) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 9371810780636921724982) (lf 141300197695665) (lf 141300197695665)) (node (lf 16443547813) (lf 1099008060578234376) (lf 16443547813) (lf 16443547813)) (node (lf 3473789) (lf 1062977068696666182) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1597573) (lf 774698305241579536) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 7379562399781945344016) (lf 303139) (lf 303139)) (node (lf 954873085387358340) (lf 698134917183275016) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15503777959) (lf 8560027917512914272268) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869320014209030) (lf 900827138327379996) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 97318390292621) (lf 94568469331996) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966988999) (lf 936833944711200790) (lf 14966988999) (lf 14966988999)) (node (lf 16577896681) (lf 135249997512726) (lf 16577896681) (lf 16577896681))) (node (node (lf 10035389090457605750792) (lf 1144008871808360492) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339772698647) (lf 7896107270340352737310) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430036119) (lf 936849887965347896) (lf 14430036119) (lf 14430036119)) (node (lf 3490065) (lf 108864805060676) (lf 3490065) (lf 3490065))) (node (node (lf 87421443301523) (lf 1144024269602144328) (lf 87421443301523) (lf 87421443301523)) (node (lf 2056371) (lf 9371909854331165917228) (lf 2056371) (lf 2056371)) (node (lf 23623114846) (lf 127552476479496) (lf 23623114846) (lf 23623114846)) (node (lf 3391829) (lf 1153049059096592422) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409392645) (lf 702645109250031640) (lf 1409392645) (lf 1409392645)) (node (lf 1026919682631049378) (lf 810731499300388888) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 44535120453701) (lf 1130517864806744072) (lf 44535120453701) (lf 44535120453701)) (node (lf 1957999) (lf 1062939681542668302) (lf 1957999) (lf 1957999))) (node (node (lf 13624254603) (lf 810737553727979550) (lf 13624254603) (lf 13624254603)) (node (lf 1450033) (lf 8264961085922410414108) (lf 1450033) (lf 1450033)) (node (lf 6510223433) (lf 16845946950) (lf 6510223433) (lf 6510223433)) (node (lf 1908921) (lf 8781478923887937257494) (lf 1908921) (lf 1908921))) (node (node (lf 936845489248256136) (lf 14362632278) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 9076653869361651925142) (lf 12885426216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1745097) (lf 936857584546742342) (lf 1745097) (lf 1745097)) (node (lf 3440927) (lf 17181573200) (lf 3440927) (lf 3440927))) (node (node (lf 7896026202252887867526) (lf 6641512492847125954576) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953559197) (lf 123158187999296) (lf 12953559197) (lf 12953559197)) (node (lf 1990885) (lf 6789194527430081380360) (lf 1990885) (lf 1990885)) (node (lf 3490145) (lf 9076734929752535203888) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1105927) (lf 819738699561877528) (lf 1105927) (lf 1105927)) (node (lf 1035927981061849222) (lf 6715425574329711493144) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027399367) (lf 936833944040112140) (lf 14027399367) (lf 14027399367)) (node (lf 16577880243) (lf 135249863294996) (lf 16577880243) (lf 16577880243))) (node (node (lf 95118293049477) (lf 1144001175226966046) (lf 95118293049477) (lf 95118293049477)) (node (lf 12886352016) (lf 819741997224230942) (lf 12886352016) (lf 12886352016)) (node (lf 16309215443) (lf 828752501791981604) (lf 16309215443) (lf 16309215443)) (node (lf 9445881521099734106334) (lf 114360215797796) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 46732801187861) (lf 963869282075697204) (lf 46732801187861) (lf 46732801187861)) (node (lf 11511025036863824265240) (lf 1008906378532012072) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1827027) (lf 138005085782132) (lf 1827027) (lf 1827027)) (node (lf 3424567) (lf 1062940782530707492) (lf 3424567) (lf 3424567))) (node (node (lf 10268893321) (lf 7084261372214724771856) (lf 10268893321) (lf 10268893321)) (node (lf 17114325151) (lf 7896071253637961613364) (lf 17114325151) (lf 17114325151)) (node (lf 7047258149) (lf 1062957273326321672) (lf 7047258149) (lf 7047258149)) (node (lf 3211639) (lf 7674737355146901635140) (lf 3211639) (lf 3211639)))) (node (node (node (lf 11208351879) (lf 878288799225069596) (lf 11208351879) (lf 11208351879)) (node (lf 57727112224777) (lf 86871887822876) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 738675560972320788) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13798732086116386390102) (lf 1062963871201493012) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 9731956871) (lf 117658683621416) (lf 9731956871) (lf 9731956871)) (node (lf 93091568025198314593337364) (lf 123155906297886) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443416725) (lf 1044926383417786406) (lf 16443416725) (lf 16443416725)) (node (lf 3293443) (lf 101166881374256) (lf 3293443) (lf 3293443))) (node (node (lf 7822122132367603810436) (lf 1144014371850010678) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 499739) (lf 100067101294636) (lf 499739) (lf 499739)) (node (lf 6510338079) (lf 9002677715489687502856) (lf 6510338079) (lf 6510338079)) (node (lf 3162439) (lf 1153049058962374692) (lf 3162439) (lf 3162439))) (node (node (lf 846763051944411276) (lf 9371720687753653223440) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151792) (lf 8265105215404137693238) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986815079) (lf 81373255860236) (lf 7986815079) (lf 7986815079)) (node (lf 3383707) (lf 1153049061915164752) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597575) (lf 900799095143686160) (lf 1597575) (lf 1597575)) (node (lf 1351843) (lf 9371900831738748370960) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 738675560167014408) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 6789077437138304417806) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84122371432581) (lf 963856087936163868) (lf 84122371432581) (lf 84122371432581)) (node (lf 97318390243469) (lf 100066027552796) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040681671) (lf 16845668388) (lf 16040681671) (lf 16040681671)) (node (lf 17249001657) (lf 6789140491931134230550) (lf 17249001657) (lf 17249001657))) (node (node (lf 114908697059469) (lf 12215148598) (lf 114908697059469) (lf 114908697059469)) (node (lf 93694038668630720082395158) (lf 9371900839435329765406) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9076798001593970114710) (lf 1071957876786708536) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162391) (lf 135253084520516) (lf 3162391) (lf 3162391))) (node (node (lf 118208171548823) (lf 1008922871206674499) (lf 118208171548823) (lf 118208171548823)) (node (lf 4362575925) (lf 117659824472116) (lf 4362575925) (lf 4362575925)) (node (lf 17248821471) (lf 17180983304) (lf 17248821471) (lf 17248821471)) (node (lf 3424599) (lf 1062950678940811312) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 878288798956634136) (lf 4630814725) (lf 4630814725)) (node (lf 30239321546759) (lf 1008889885857480728) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535120453641) (lf 1071941932593037320) (lf 44535120453641) (lf 44535120453641)) (node (lf 17114718439) (lf 82473304375316) (lf 17114718439) (lf 17114718439))) (node (node (lf 24740957921293) (lf 819741998096760862) (lf 24740957921293) (lf 24740957921293)) (node (lf 35737416605713) (lf 8265006121918684200988) (lf 35737416605713) (lf 35737416605713)) (node (lf 663569) (lf 16846225512) (lf 663569) (lf 663569)) (node (lf 2056427) (lf 1062957274265845782) (lf 2056427) (lf 2056427))) (node (node (lf 82814444134824463330082835) (lf 15033983072) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1515577) (lf 15033172008) (lf 1515577) (lf 1515577)) (node (lf 1843353) (lf 138004548599878) (lf 1843353) (lf 1843353)) (node (lf 3195173) (lf 16376496244) (lf 3195173) (lf 3195173))) (node (node (lf 13745439023113) (lf 9371630615761105649680) (lf 13745439023113) (lf 13745439023113)) (node (lf 1564735) (lf 139651399532616) (lf 1564735) (lf 1564735)) (node (lf 1990887) (lf 8560081958509419560968) (lf 1990887) (lf 1990887)) (node (lf 3342691) (lf 1099008063262588976) (lf 3342691) (lf 3342691)))) (node (node (node (lf 4764803079) (lf 878307490654584856) (lf 4764803079) (lf 4764803079)) (node (lf 57727112241189) (lf 7084369463003828371480) (lf 57727112241189) (lf 57727112241189)) (node (lf 13490512009) (lf 698140415144149006) (lf 13490512009) (lf 13490512009)) (node (lf 7852564565) (lf 6789149498030877360148) (lf 7852564565) (lf 7852564565))) (node (node (lf 774704907479523466) (lf 1335336) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12148170899) (lf 1008893184392364062) (lf 12148170899) (lf 12148170899)) (node (lf 1744981) (lf 1130512369127571492) (lf 1744981) (lf 1744981)) (node (lf 9408965512754617893054) (lf 134151425392676) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 117108257235091) (lf 1144013272338382900) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639157) (lf 963875879145439272) (lf 12416639157) (lf 12416639157)) (node (lf 1728715) (lf 76974940848136) (lf 1728715) (lf 1728715)) (node (lf 3277113) (lf 1062946280088928292) (lf 3277113) (lf 3277113))) (node (node (lf 828746454143238280) (lf 774698303698042896) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11806208975238779568176) (lf 7896107282434980642868) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15906709733) (lf 1062958372837965832) (lf 15906709733) (lf 15906709733)) (node (lf 3342711) (lf 1062963874422718532) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13356032135) (lf 774708756574732316) (lf 13356032135) (lf 13356032135)) (node (lf 57728185999369) (lf 7379409283991684235292) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663115) (lf 882790749048438804) (lf 1663115) (lf 1663115)) (node (lf 17114783987) (lf 1153055654958497812) (lf 17114783987) (lf 17114783987))) (node (node (lf 711647915559436422) (lf 139648916504616) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103916265447589) (lf 8264952079822667284510) (lf 103916265447589) (lf 103916265447589)) (node (lf 9003002017000365523092) (lf 828759098861748272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3449251) (lf 127555160834096) (lf 3449251) (lf 3449251))) (node (node (lf 7822230220957885309060) (lf 954868679756505152) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11584834534455200006170) (lf 117659287601196) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1843423) (lf 7231799291609604079624) (lf 1843423) (lf 1843423)) (node (lf 3293511) (lf 6789194543922755797030) (lf 3293511) (lf 3293511))) (node (node (lf 8117414155484147122316) (lf 109960827043856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 8265042170506912530496) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 90169349013516) (lf 7449927719) (lf 7449927719)) (node (lf 3506559) (lf 1071986469256413288) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 155655) (lf 734172510832263184) (lf 155655) (lf 155655)) (node (lf 86441664369572064459407374) (lf 7084360451406527102992) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 8265105220901695832128) (lf 1663171) (lf 1663171)) (node (lf 16577798375) (lf 135249326424076) (lf 16577798375) (lf 16577798375))) (node (node (lf 40133852274697) (lf 810737553593761820) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 810733698323644444) (lf 1417261) (lf 1417261)) (node (lf 1495239061718728716) (lf 1130537656821645332) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 16577781943) (lf 107762206408726) (lf 16577781943) (lf 16577781943))) (node (node (lf 26939175854089) (lf 864785690951942188) (lf 26939175854089) (lf 26939175854089)) (node (lf 6936804533563976614036) (lf 9371765731446508404766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248672278) (lf 1044931880975925296) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211529) (lf 108863999754296) (lf 3211529) (lf 3211529))) (node (node (lf 30238650327059) (lf 1144019866924613667) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056381) (lf 7084369473998944649260) (lf 2056381) (lf 2056381)) (node (lf 14967038111) (lf 90169080578056) (lf 14967038111) (lf 14967038111)) (node (lf 3375437) (lf 1153018272770555942) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 963877532305375248) (lf 1597587) (lf 1597587)) (node (lf 29140078370853) (lf 8264843990133075312664) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503794375) (lf 828747552714588168) (lf 15503794375) (lf 15503794375)) (node (lf 16040943787) (lf 114358739402766) (lf 16040943787) (lf 16040943787))) (node (node (lf 900799099506311300) (lf 89620801191966) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 139648446742556) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978771065159878) (lf 12349300792) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 2105589) (lf 6789149499130388987926) (lf 2105589) (lf 2105589))) (node (node (lf 114908697043081) (lf 13087801408) (lf 114908697043081) (lf 114908697043081)) (node (lf 135802102669479) (lf 810742494416699432) (lf 135802102669479) (lf 135802102669479)) (node (lf 1843415) (lf 1130517868833275972) (lf 1843415) (lf 1843415)) (node (lf 3391773) (lf 134153707094086) (lf 3391773) (lf 3391773))) (node (node (lf 100615985488007) (lf 1144031964036055126) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074909) (lf 116560447045686) (lf 4094074909) (lf 4094074909)) (node (lf 843877) (lf 1062939681140015112) (lf 843877) (lf 843877)) (node (lf 3473755) (lf 8560172052492199690288) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 878296495538143256) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120682653817520134) (lf 100065759117336) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729796874249) (lf 10403020812) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047094321) (lf 101165002326036) (lf 7047094321) (lf 7047094321))) (node (node (lf 3020136461) (lf 900827138461597726) (lf 3020136461) (lf 3020136461)) (node (lf 3288670225) (lf 9371846795140289593372) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 16846323828) (lf 14027399313) (lf 14027399313)) (node (lf 25502318652) (lf 1153049058022850582) (lf 25502318652) (lf 25502318652))) (node (node (lf 14161207443) (lf 864790095440904244) (lf 14161207443) (lf 14161207443)) (node (lf 35737953558553) (lf 954862082686615592) (lf 35737953558553) (lf 35737953558553)) (node (lf 680011) (lf 1130538759688732742) (lf 680011) (lf 680011)) (node (lf 3309863) (lf 135256305746036) (lf 3309863) (lf 3309863))) (node (node (lf 1261021641035644936) (lf 6641530507245635469328) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8523341879) (lf 139652339056726) (lf 8523341879) (lf 8523341879)) (node (lf 1925283) (lf 7674674271766769500168) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 8560172056890246201400) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4764917767) (lf 963877532842246168) (lf 4764917767) (lf 4764917767)) (node (lf 57728185999399) (lf 9371810764144247308312) (lf 57728185999399) (lf 57728185999399)) (node (lf 15638012101) (lf 891797947900542990) (lf 15638012101) (lf 15638012101)) (node (lf 16443416757) (lf 1153022669609173012) (lf 16443416757) (lf 16443416757))) (node (node (lf 9961376916589078724614) (lf 105564055535656) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 1531287650685190164) (lf 1130538757407031332) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 141304291655872) (lf 107763280150566) (lf 141304291655872) (lf 141304291655872))) (node (node (lf 117108525703317) (lf 900819985864613942) (lf 117108525703317) (lf 117108525703317)) (node (lf 12953526453) (lf 1008916274136809512) (lf 12953526453) (lf 12953526453)) (node (lf 15101305045) (lf 6051198663690790535176) (lf 15101305045) (lf 15101305045)) (node (lf 3408193) (lf 1153022670682914852) (lf 3408193) (lf 3408193))) (node (node (lf 1302683) (lf 900799095143464976) (lf 1302683) (lf 1302683)) (node (lf 106115691389105) (lf 9371954894725486215220) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906676933) (lf 1062977064535916552) (lf 15906676933) (lf 15906676933)) (node (lf 3391869) (lf 8560226107782356140102) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1138821) (lf 878288798419763216) (lf 1138821) (lf 1138821)) (node (lf 999903581552459918) (lf 7084369458605781860368) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 5704818693) (lf 8265105225299742343240) (lf 5704818693) (lf 5704818693)) (node (lf 16040911015) (lf 6789140486433576091660) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760533807327459983364) (lf 864776894858919964) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068316686594672508940) (lf 954848888546983964) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 14027415751) (lf 792718756635082774) (lf 14027415751) (lf 14027415751)) (node (lf 140204310192311) (lf 15838920726) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 44531361882121) (lf 963864889196724268) (lf 44531361882121) (lf 44531361882121)) (node (lf 9002857884217955877012) (lf 8265006123018195828766) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14967038151) (lf 882806692436803640) (lf 14967038151) (lf 14967038151)) (node (lf 3162383) (lf 134152767569976) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546408279848181778) (lf 963880277192015939) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 2056383) (lf 9371810775139363586092) (lf 2056383) (lf 2056383)) (node (lf 1843297) (lf 107761266884616) (lf 1843297) (lf 1843297)) (node (lf 3490125) (lf 1153022670817132582) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409359877) (lf 1143993478645571600) (lf 1409359877) (lf 1409359877)) (node (lf 99517413499013) (lf 8264852997332330070040) (lf 99517413499013) (lf 99517413499013)) (node (lf 15503777927) (lf 891797947497889800) (lf 15503777927) (lf 15503777927)) (node (lf 15906717868) (lf 7231862345302922264590) (lf 15906717868) (lf 15906717868))) (node (node (lf 1138699) (lf 878296495940796446) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486540) (lf 7084369465202851627036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071978771065127054) (lf 16845930564) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2105577) (lf 7305739397988488773654) (lf 2105577) (lf 2105577))) (node (node (lf 936828446616682632) (lf 13423370312) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 135801968320663) (lf 1008900880973791272) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101239497) (lf 1071964473856475204) (lf 15101239497) (lf 15101239497)) (node (lf 3522845) (lf 15839395920) (lf 3522845) (lf 3522845))) (node (node (lf 6715326495144419672198) (lf 5756068777307456864272) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 499741) (lf 109964048269376) (lf 499741) (lf 499741)) (node (lf 106994141370981130044981282) (lf 8560036922513145774088) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408225) (lf 1153030368069730352) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221666949) (lf 810731500307120152) (lf 13221666949) (lf 13221666949)) (node (lf 126456052375714) (lf 117657945423896) (lf 126456052375714) (lf 126456052375714)) (node (lf 13490512069) (lf 828747552983023628) (lf 13490512069) (lf 13490512069)) (node (lf 7986913395) (lf 127553281785876) (lf 7986913395) (lf 7986913395))) (node (node (lf 86321394720901) (lf 963877533244899358) (lf 86321394720901) (lf 86321394720901)) (node (lf 12886352044) (lf 8265105201110486532124) (lf 12886352044) (lf 12886352044)) (node (lf 5839167571) (lf 2097403) (lf 5839167571) (lf 5839167571)) (node (lf 14093884494345342271550) (lf 101166076067876) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 29139004497941) (lf 954862087988478004) (lf 29139004497941) (lf 29139004497941)) (node (lf 31339638497305) (lf 900819985864507432) (lf 31339638497305) (lf 31339638497305)) (node (lf 1810635) (lf 1071971070926241872) (lf 1810635) (lf 1810635)) (node (lf 3522861) (lf 6789149506826970382372) (lf 3522861) (lf 3522861))) (node (node (lf 84122774184073) (lf 9371648630159615164432) (lf 84122774184073) (lf 84122774184073)) (node (lf 17114341567) (lf 9371765743541136310324) (lf 17114341567) (lf 17114341567)) (node (lf 8929278100447367282850) (lf 7305793433487435923464) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3482023) (lf 1062963873617412152) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 1143997876692082712) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128485) (lf 8265096191712208519192) (lf 57727649128485) (lf 57727649128485)) (node (lf 14027399305) (lf 9932333076) (lf 14027399305) (lf 14027399305)) (node (lf 69826975162455) (lf 7674737328758622568468) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 87420906365067) (lf 109964249595944) (lf 87420906365067) (lf 87420906365067)) (node (lf 64324987297813) (lf 109961766567966) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832804037) (lf 882796796832153638) (lf 14832804037) (lf 14832804037)) (node (lf 3219847) (lf 15839051814) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670533) (lf 963870386754863158) (lf 117108525670533) (lf 117108525670533)) (node (lf 516157) (lf 1144031961552699432) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 7674512142180183867400) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 8560181053094384680996) (lf 3547567) (lf 3547567))) (node (node (lf 10478020865789331144716) (lf 6641602564839673528336) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 869299194305118384) (lf 7896107283534492270646) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15369543845) (lf 140753327161352) (lf 15369543845) (lf 15369543845)) (node (lf 3506557) (lf 1153049061244076102) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138823) (lf 10939924496) (lf 1138823) (lf 1138823)) (node (lf 319523) (lf 7822284257551779889168) (lf 319523) (lf 319523)) (node (lf 1026930679425286276) (lf 1130484879457419272) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1908841) (lf 1153011673955860492) (lf 1908841) (lf 1908841))) (node (node (lf 79791760605869320014209028) (lf 954852741669879836) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 130304007577771) (lf 8264916049926136627228) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040730823) (lf 1071941933532561430) (lf 16040730823) (lf 16040730823)) (node (lf 2023669) (lf 17181098006) (lf 2023669) (lf 2023669))) (node (node (lf 10035389090457605734408) (lf 12080021539) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 65424767508519) (lf 8265042151815214858270) (lf 65424767508519) (lf 65424767508519)) (node (lf 16577650839) (lf 1044936279022436408) (lf 16577650839) (lf 16577650839)) (node (lf 3522833) (lf 114362363281476) (lf 3522833) (lf 3522833))) (node (node (lf 100615582834835) (lf 963886879429279828) (lf 100615582834835) (lf 100615582834835)) (node (lf 1400987) (lf 100067638165556) (lf 1400987) (lf 1400987)) (node (lf 193520556818512) (lf 15838806024) (lf 193520556818512) (lf 193520556818512)) (node (lf 3424597) (lf 140753327407142) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483134469) (lf 878287699444989976) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 819738698689347608) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729259987013) (lf 1044920334828765192) (lf 57729259987013) (lf 57729259987013)) (node (lf 8523735147) (lf 9076536752677232869390) (lf 8523735147) (lf 8523735147))) (node (node (lf 11476787339) (lf 810734798842003486) (lf 11476787339) (lf 11476787339)) (node (lf 35737416605737) (lf 7379562406379015110684) (lf 35737416605737) (lf 35737416605737)) (node (lf 663625) (lf 13959913552) (lf 663625) (lf 663625)) (node (lf 1153056760913526968) (lf 1153022669743390742) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 936845489248239752) (lf 14362894422) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 9076626847213796245654) (lf 13422362664) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1745049) (lf 1130517868967493702) (lf 1745049) (lf 1745049)) (node (lf 3490079) (lf 15839592552) (lf 3490079) (lf 3490079))) (node (node (lf 7896026205551489900678) (lf 6715299469142098378768) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685058221) (lf 139650862661696) (lf 12685058221) (lf 12685058221)) (node (lf 1876163) (lf 7231916385199915925512) (lf 1876163) (lf 1876163)) (node (lf 3514795) (lf 1062977067220271152) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 878301993096364056) (lf 1006706695) (lf 1006706695)) (node (lf 26940786663461) (lf 7084360455804573614104) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035271) (lf 1044920335097200652) (lf 128107132035271) (lf 128107132035271)) (node (lf 9224480056519836713138) (lf 17181081620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6346382602072256233604) (lf 1144021518340046878) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995944592) (lf 864777994169024542) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430134419) (lf 1130504672546062372) (lf 14430134419) (lf 14430134419)) (node (lf 9445881521099734106302) (lf 127554355527716) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 83418980840614172431630340) (lf 1008905283517022260) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11511056563710617518104) (lf 1144014369366392872) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1827019) (lf 17181925612) (lf 1827019) (lf 1827019)) (node (lf 3506487) (lf 1153012775078117412) (lf 3506487) (lf 3506487))) (node (node (lf 12416393367) (lf 7379409277394614468624) (lf 12416393367) (lf 12416393367)) (node (lf 1144019871287656606) (lf 8265006135112823734324) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 7852564549) (lf 1153029265873731592) (lf 7852564549) (lf 7852564549)) (node (lf 3252619) (lf 8560181070686570725444) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 89620666974236) (lf 13355835527) (lf 13355835527)) (node (lf 31339370061833) (lf 6641539521041959993372) (lf 31339370061833) (lf 31339370061833)) (node (lf 876619) (lf 1130493676355878932) (lf 876619) (lf 876619)) (node (lf 13798732086116386258998) (lf 1062977065341222932) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 10671497359) (lf 117660831105064) (lf 10671497359) (lf 10671497359)) (node (lf 101716973740197) (lf 139648580960286) (lf 101716973740197) (lf 101716973740197)) (node (lf 134705007206597) (lf 138004548337702) (lf 134705007206597) (lf 134705007206597)) (node (lf 3318163) (lf 107763951239216) (lf 3318163) (lf 3318163))) (node (node (lf 7822230220957885309074) (lf 1144014369366499382) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 516147) (lf 105564659515436) (lf 516147) (lf 516147)) (node (lf 8523604055) (lf 1153002877594271752) (lf 8523604055) (lf 8523604055)) (node (lf 3211591) (lf 1099008062457282596) (lf 3211591) (lf 3211591))) (node (node (lf 990878240020267148) (lf 98965710602256) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1153027620231119024) (lf 9371909859828724056118) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7047274567) (lf 6493920523659648335884) (lf 7047274567) (lf 7047274567)) (node (lf 3408255) (lf 1071986467645800528) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204363) (lf 900827137522073616) (lf 1204363) (lf 1204363)) (node (lf 1368227) (lf 702645107438092312) (lf 1368227) (lf 1368227)) (node (lf 12027736542807803314182) (lf 1130493675550572552) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108541542600) (lf 90169483231246) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 110510650499205) (lf 963877533110681628) (lf 110510650499205) (lf 110510650499205)) (node (lf 130304007577765) (lf 105563585773596) (lf 130304007577765) (lf 130304007577765)) (node (lf 13624729743) (lf 11141341222) (lf 13624729743) (lf 13624729743)) (node (lf 2023657) (lf 7231862349700968775702) (lf 2023657) (lf 2023657))) (node (node (lf 97316511015049) (lf 13087719478) (lf 97316511015049) (lf 97316511015049)) (node (lf 93696104730989123407855638) (lf 8265105202209998159902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101255893) (lf 1130537659237564472) (lf 15101255893) (lf 15101255893)) (node (lf 3277079) (lf 17181474884) (lf 3277079) (lf 3277079))) (node (node (lf 118209782161559) (lf 1008922877850550356) (lf 118209782161559) (lf 118209782161559)) (node (lf 4362575917) (lf 123157382692916) (lf 4362575917) (lf 4362575917)) (node (lf 15101305041) (lf 6125057697579801018376) (lf 15101305041) (lf 15101305041)) (node (lf 3490135) (lf 8781478938181588418608) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 89620398538776) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 1143997876691861528) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729259986953) (lf 140747891343368) (lf 57729259986953) (lf 57729259986953)) (node (lf 139654017663206) (lf 7674521155976508391444) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1946296333) (lf 878301993499017246) (lf 1946296333) (lf 1946296333)) (node (lf 4362477613) (lf 9371810766343270563868) (lf 4362477613) (lf 4362477613)) (node (lf 6510223433) (lf 1933467) (lf 6510223433) (lf 6510223433)) (node (lf 3113076) (lf 8560226081394077073430) (lf 3113076) (lf 3113076))) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (node (lf 35737953558581) (lf 17046683688) (lf 35737953558581) (lf 35737953558581)) (node (lf 1646745) (lf 1071965573368102982) (lf 1646745) (lf 1646745)) (node (lf 3309861) (lf 16510713974) (lf 3309861) (lf 3309861))) (node (node (lf 31337759301653) (lf 5829873768000938803216) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362592311) (lf 117661971955796) (lf 4362592311) (lf 4362592311)) (node (lf 1892547) (lf 1062946278209880072) (lf 1892547) (lf 1892547)) (node (lf 3178857) (lf 140753327489072) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1543626759) (lf 900809545872900120) (lf 1543626759) (lf 1543626759)) (node (lf 31339370061863) (lf 8264961083723387158552) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 10403037198) (lf 128106595147913) (lf 128106595147913)) (node (lf 7852433461) (lf 9002758786880050085908) (lf 7852433461) (lf 7852433461))) (node (node (lf 774704907278172292) (lf 1597480) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16308936883) (lf 1144001175226744862) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 1044925283906158628) (lf 64327135043605) (lf 64327135043605)) (node (lf 17249067233) (lf 135250937036836) (lf 17249067233) (lf 17249067233))) (node (node (lf 99516339626131) (lf 1144013269854871604) (lf 99516339626131) (lf 99516339626131)) (node (lf 106115288719513) (lf 1008911876090232872) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728667) (lf 6493884492663606050824) (lf 1728667) (lf 1728667)) (node (lf 3326265) (lf 1153018272636338212) (lf 3326265) (lf 3326265))) (node (node (lf 237595) (lf 9664004112) (lf 237595) (lf 237595)) (node (lf 1441187619047702584) (lf 9371846808334429126708) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443580645) (lf 1153030365385375752) (lf 16443580645) (lf 16443580645)) (node (lf 3449251) (lf 1153035866970128452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1122313) (lf 878296495806578716) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 7895918118056491204636) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 891797948303196180) (lf 15772246155) (lf 15772246155)) (node (lf 16577880279) (lf 90170020102166) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 139651063988264) (lf 1187857) (lf 1187857)) (node (lf 101716973625493) (lf 9371756724247253647390) (lf 101716973625493) (lf 101716973625493)) (node (lf 1761367) (lf 1130504673351368752) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 15839133744) (lf 3482023) (lf 3482023))) (node (node (lf 1237015) (lf 954870336271843392) (lf 1237015) (lf 1237015)) (node (lf 1564861) (lf 123156845821996) (lf 1564861) (lf 1564861)) (node (lf 17114603743) (lf 7305586267904576503816) (lf 17114603743) (lf 17114603743)) (node (lf 3342663) (lf 7674638259462424887334) (lf 3342663) (lf 3342663))) (node (node (lf 1302559) (lf 116557896908816) (lf 1302559) (lf 1302559)) (node (lf 614467) (lf 9371846814931498893376) (lf 614467) (lf 614467)) (node (lf 7986798663) (lf 96766418878476) (lf 7986798663) (lf 7986798663)) (node (lf 3539327) (lf 1099008067020685416) (lf 3539327) (lf 3539327)))))) (node (node (node (node (node (lf 286727) (lf 702640711203520528) (lf 286727) (lf 286727)) (node (lf 855771350710796430) (lf 7379508356586416799760) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1728707) (lf 9371909865326282195008) (lf 1728707) (lf 1728707)) (node (lf 15638257863) (lf 17181016076) (lf 15638257863) (lf 15638257863))) (node (node (lf 40134926016521) (lf 810733699330375708) (lf 40134926016521) (lf 40134926016521)) (node (lf 26941055082509) (lf 819740897712603164) (lf 26941055082509) (lf 26941055082509)) (node (lf 182524299526156) (lf 10403102742) (lf 182524299526156) (lf 182524299526156)) (node (lf 16577650871) (lf 108861718052886) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361898505) (lf 900814488306475052) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424759972) (lf 7379562407478526738462) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12618104419007622332438) (lf 1130531061630828592) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3260681) (lf 114361557975096) (lf 3260681) (lf 3260681))) (node (node (lf 47830836371475) (lf 1144019866924638272) (lf 47830836371475) (lf 47830836371475)) (node (lf 1564851) (lf 8264961094718503436332) (lf 1564851) (lf 1564851)) (node (lf 2089183) (lf 91268592222216) (lf 2089183) (lf 2089183)) (node (lf 3391821) (lf 8560118003799113007142) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7158066364012550996100) (lf 1008885487811190800) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 88255274378863047984037892) (lf 86871619387416) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13490512007) (lf 1130504670667014152) (lf 13490512007) (lf 13490512007)) (node (lf 15906717924) (lf 135249460641806) (lf 15906717924) (lf 15906717924))) (node (node (lf 900803497552822404) (lf 86865915215902) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 6936768500368374268044) (lf 7084360458003596869660) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 999913480043151502) (lf 16845832248) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2007273) (lf 6789194535126662774806) (lf 2007273) (lf 2007273))) (node (node (lf 114910844559501) (lf 13422362659) (lf 114910844559501) (lf 114910844559501)) (node (lf 135802102669463) (lf 864785690750451752) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101255833) (lf 1044942876092203076) (lf 15101255833) (lf 15101255833)) (node (lf 3440925) (lf 135253218738246) (lf 3440925) (lf 3440925))) (node (node (lf 118208171532423) (lf 1144031961552699459) (lf 118208171532423) (lf 118208171532423)) (node (lf 499765) (lf 117659958689846) (lf 499765) (lf 499765)) (node (lf 942183) (lf 1153011673687425032) (lf 942183) (lf 942183)) (node (lf 3490139) (lf 1062957276010676272) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 10200834072) (lf 11074117765) (lf 11074117765)) (node (lf 10847144912192639614982) (lf 105563317338136) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12101424440460528091144) (lf 738675560435449868) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 202317522337840) (lf 107762072190996) (lf 202317522337840) (lf 202317522337840))) (node (node (lf 86321394720907) (lf 954852741804097566) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362477585) (lf 7896161312436369653788) (lf 4362477585) (lf 4362477585)) (node (lf 15101206673) (lf 16510050422) (lf 15101206673) (lf 15101206673)) (node (lf 2089087) (lf 140753327276054) (lf 2089087) (lf 2089087))) (node (node (lf 7748434236364146507923) (lf 864790088998453300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 1008905279020367912) (lf 31339772715033) (lf 31339772715033)) (node (lf 1558297153620230170) (lf 140750776483867) (lf 1558297153620230170) (lf 1558297153620230170)) (node (lf 3326247) (lf 17181868148) (lf 3326247) (lf 3326247))) (node (node (lf 1261038683667218452) (lf 7084252365015470014480) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 8523341855) (lf 139653010145376) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 8560117987306438590472) (lf 1990851) (lf 1990851)) (node (lf 3375473) (lf 1062957276547547192) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4765048839) (lf 1008889885857701912) (lf 4765048839) (lf 4765048839)) (node (lf 57727112241161) (lf 7822320290746845429784) (lf 57727112241161) (lf 57727112241161)) (node (lf 13490495625) (lf 936833944174329870) (lf 13490495625) (lf 13490495625)) (node (lf 1103514964915290292) (lf 7305793440084505690132) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 9961376916589078724614) (lf 107215269134376) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 31339638464533) (lf 98966650126366) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916741) (lf 140748495478820) (lf 14295916741) (lf 14295916741)) (node (lf 3162371) (lf 108862791794726) (lf 3162371) (lf 3162371))) (node (node (lf 99516071190661) (lf 900827140072210486) (lf 99516071190661) (lf 99516071190661)) (node (lf 12416622745) (lf 1144024264971190312) (lf 12416622745) (lf 12416622745)) (node (lf 15101304989) (lf 6789068426640514777096) (lf 15101304989) (lf 15101304989)) (node (lf 3440961) (lf 7305793448880598712356) (lf 3440961) (lf 3440961))) (node (node (lf 1269907) (lf 954842291477217296) (lf 1269907) (lf 1269907)) (node (lf 141300197744817) (lf 7896071254737473241142) (lf 141300197744817) (lf 141300197744817)) (node (lf 15906676901) (lf 1153049057083326472) (lf 15906676901) (lf 15906676901)) (node (lf 3416479) (lf 1062963874556936262) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1204357) (lf 89619861667856) (lf 1204357) (lf 1204357)) (node (lf 8191210140077751713934) (lf 7822239221555506102288) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 97926681115941660810297348) (lf 9371909869724328706120) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577781959) (lf 7231862344203410636812) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760605864921497911300) (lf 878307490923020316) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068316686594672459788) (lf 963856087935942684) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 16040730827) (lf 882790749182656534) (lf 16040730827) (lf 16040730827)) (node (lf 9372058511608756486326) (lf 130851950936086) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 44533509398541) (lf 1008900880973979692) (lf 44533509398541) (lf 44533509398541)) (node (lf 9002857885867424645268) (lf 9371810767442782191646) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14967038103) (lf 891813891691561016) (lf 14967038103) (lf 14967038103)) (node (lf 3244303) (lf 135252279214136) (lf 3244303) (lf 3244303))) (node (node (lf 84023517546404981246148614) (lf 1008916274136809539) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1466539) (lf 9371900847131911159852) (lf 1466539) (lf 1466539)) (node (lf 193520556818512) (lf 108860778528776) (lf 193520556818512) (lf 193520556818512)) (node (lf 3539277) (lf 1062963872409452582) (lf 3539277) (lf 3539277)))) (node (node (node (lf 2483101701) (lf 1144021517400522768) (lf 2483101701) (lf 2483101701)) (node (lf 125906229502117) (lf 9371657641756916432920) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466154191170060422) (lf 1130512367248523272) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 130307833233580) (lf 7305649321597894688782) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 1006739467) (lf 10940039198) (lf 1006739467) (lf 1006739467)) (node (lf 8707709974640019669132) (lf 7822239228152575868956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071978770662473870) (lf 13288128539) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17248886969) (lf 7674674279463350894614) (lf 17248886969) (lf 17248886969))) (node (node (lf 7674638247921714299016) (lf 14228414548) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 7010591510958326464662) (lf 12080021544) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843413) (lf 1098986071620747332) (lf 1843413) (lf 1843413)) (node (lf 3359007) (lf 134154378182736) (lf 3359007) (lf 3359007))) (node (node (lf 7895918115861830975622) (lf 684626310882066448) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559221) (lf 116561118134336) (lf 12953559221) (lf 12953559221)) (node (lf 1892581) (lf 1062940780651659272) (lf 1892581) (lf 1892581)) (node (lf 3440993) (lf 1062963873080541232) (lf 3440993) (lf 3440993)))) (node (node (node (lf 13221798021) (lf 878300893584719896) (lf 13221798021) (lf 13221798021)) (node (lf 126455045701766) (lf 123155503644696) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595147973) (lf 882790748511567884) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443662547) (lf 15838904340) (lf 16443662547) (lf 16443662547))) (node (node (lf 95117487743109) (lf 1008893184392585246) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879678096) (lf 9371909845535072895004) (lf 11879678096) (lf 11879678096)) (node (lf 14430150867) (lf 747687708499165220) (lf 14430150867) (lf 14430150867)) (node (lf 141304358953199) (lf 107763145932836) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 46731190542357) (lf 954862082686738484) (lf 46731190542357) (lf 46731190542357)) (node (lf 35737953443865) (lf 954863182198259752) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056413) (lf 138004548878440) (lf 2056413) (lf 2056413)) (node (lf 3424565) (lf 7231871364596804927524) (lf 3424565) (lf 3424565))) (node (node (lf 101715094462613) (lf 86871082516496) (lf 101715094462613) (lf 101715094462613)) (node (lf 12819292319) (lf 7379562419573154644020) (lf 12819292319) (lf 12819292319)) (node (lf 7852597349) (lf 7674728314962298044424) (lf 7852597349) (lf 7852597349)) (node (lf 3195253) (lf 1062977067757142072) (lf 3195253) (lf 3195253)))) (node (node (node (lf 13355786375) (lf 1144021517937393688) (lf 13355786375) (lf 13355786375)) (node (lf 31338833158153) (lf 8265105198911463276568) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 10403086356) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826975031351) (lf 8560181044298291658772) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 9731956875) (lf 116559171977256) (lf 9731956875) (lf 9731956875)) (node (lf 93089501971846011145191444) (lf 116558836432926) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443416773) (lf 891803996086911014) (lf 16443416773) (lf 16443416773)) (node (lf 3227907) (lf 135251071254566) (lf 3227907) (lf 3227907))) (node (node (lf 117110136348821) (lf 963877534855512118) (lf 117110136348821) (lf 117110136348821)) (node (lf 499763) (lf 1144037459110920232) (lf 499763) (lf 499763)) (node (lf 6510338135) (lf 8559955857719852957704) (lf 6510338135) (lf 6510338135)) (node (lf 3195205) (lf 1062977066414964772) (lf 3195205) (lf 3195205))) (node (node (lf 1279055281468424212) (lf 6715389541134645952528) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 9445602264933595545776) (lf 8265042165009354391606) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 78074720927756) (lf 1892455) (lf 1892455)) (node (lf 3539325) (lf 140753327669318) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204359) (lf 810737552788455440) (lf 1204359) (lf 1204359)) (node (lf 352291) (lf 9371810759746200797200) (lf 352291) (lf 352291)) (node (lf 8412670170696942895236) (lf 10402988040) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274537) (lf 82472901722126) (lf 7047274537) (lf 7047274537))) (node (node (lf 84122371432583) (lf 954848888547205148) (lf 84122371432583) (lf 84122371432583)) (node (lf 95119232770189) (lf 9371720694350722990108) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027382927) (lf 1107970730551590934) (lf 14027382927) (lf 14027382927)) (node (lf 17249001705) (lf 6125057705276382412822) (lf 17249001705) (lf 17249001705))) (node (node (lf 79724190736521) (lf 12080930868) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508503) (lf 9371846796239801221150) (lf 65424767508503) (lf 65424767508503)) (node (lf 118211661586583) (lf 1130531062167699512) (lf 118211661586583) (lf 118211661586583)) (node (lf 3391763) (lf 127556503011396) (lf 3391763) (lf 3391763))) (node (node (lf 87421443301511) (lf 963886874261880899) (lf 87421443301511) (lf 87421443301511)) (node (lf 2056363) (lf 105565196386356) (lf 2056363) (lf 2056363)) (node (lf 23623114832) (lf 134149546344456) (lf 23623114832) (lf 23623114832)) (node (lf 3359063) (lf 7674674293757002055728) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483200005) (lf 734173610880778264) (lf 2483200005) (lf 2483200005)) (node (lf 1026919682161262724) (lf 864774695634141208) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 40136939708425) (lf 1130531058946473992) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523735143) (lf 1153011674090078222) (lf 8523735143) (lf 8523735143))) (node (node (lf 7453250302387237781643) (lf 878300893987373086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055115281) (lf 7822284264148849655836) (lf 26941055115281) (lf 26941055115281)) (node (lf 794705) (lf 16846028880) (lf 794705) (lf 794705)) (node (lf 2089211) (lf 7674728322658879438870) (lf 2089211) (lf 2089211))) (node (node (lf 1204243) (lf 15033720928) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 14227767336) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1843401) (lf 1044943975603830854) (lf 1843401) (lf 1843401)) (node (lf 3522847) (lf 135255500439656) (lf 3522847) (lf 3522847))) (node (node (lf 7896026205551422750854) (lf 7084234350616960499728) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685058205) (lf 117661166649416) (lf 12685058205) (lf 12685058205)) (node (lf 1876131) (lf 7305703361494888349704) (lf 1876131) (lf 1876131)) (node (lf 3539297) (lf 1153049059767681072) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1543577607) (lf 864780748853870616) (lf 1543577607) (lf 1543577607)) (node (lf 31338833174565) (lf 7379508360984463310872) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455614601) (lf 1071941932861472780) (lf 114912455614601) (lf 114912455614601)) (node (lf 2007157) (lf 8560027921910960783380) (lf 2007157) (lf 2007157))) (node (node (lf 702640716170477700) (lf 94568939094056) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3691421747) (lf 900806791724859422) (lf 3691421747) (lf 3691421747)) (node (lf 16309182611) (lf 882795697320525860) (lf 16309182611) (lf 16309182611)) (node (lf 9445881521099733975230) (lf 15839035428) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 86321931657363) (lf 1008905279020490804) (lf 86321931657363) (lf 86321931657363)) (node (lf 106115288719541) (lf 900825483422728232) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 1099009161364930670) (lf 2056415) (lf 2056415)) (node (lf 3178809) (lf 6789194542823244169252) (lf 3178809) (lf 3178809))) (node (node (lf 10268876937) (lf 7822131135164449013776) (lf 10268876937) (lf 10268876937)) (node (lf 1581121) (lf 9371810779537410097204) (lf 1581121) (lf 1581121)) (node (lf 7852564517) (lf 7674737322161552801800) (lf 7852564517) (lf 7852564517)) (node (lf 3277175) (lf 1153030369411907652) (lf 3277175) (lf 3277175)))) (node (node (node (lf 11208417415) (lf 85766403588124) (lf 11208417415) (lf 11208417415)) (node (lf 57728186064937) (lf 6715326497336932417564) (lf 57728186064937) (lf 57728186064937)) (node (lf 614411) (lf 792718756500865044) (lf 614411) (lf 614411)) (node (lf 13798700558169410289718) (lf 9003056024455457079316) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10671480971) (lf 123156241842216) (lf 10671480971) (lf 10671480971)) (node (lf 101716973740181) (lf 7084360459103108497438) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510330671253) (lf 1071947981182058534) (lf 121510330671253) (lf 121510330671253)) (node (lf 3326211) (lf 108863462883376) (lf 3326211) (lf 3326211))) (node (node (lf 7822230218758660702340) (lf 900827140743299136) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 516139) (lf 109962706092076) (lf 516139) (lf 516139)) (node (lf 6376054815) (lf 82472499068936) (lf 6376054815) (lf 6376054815)) (node (lf 3227975) (lf 140753327390756) (lf 3227975) (lf 3227975))) (node (node (lf 990895282651873428) (lf 100065222246416) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1153027620096901296) (lf 9371954895824997842998) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 7047274535) (lf 82472767504396) (lf 7047274535) (lf 7047274535)) (node (lf 3441023) (lf 1099008065410072656) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335435) (lf 954852740864573456) (lf 1335435) (lf 1335435)) (node (lf 1400995) (lf 85772107743256) (lf 1400995) (lf 1400995)) (node (lf 98531217821732469624815622) (lf 747682759421771784) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960523) (lf 91268994875406) (lf 7449960523) (lf 7449960523))) (node (node (lf 110511187435657) (lf 1008892084880957468) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915728511117) (lf 116558702215196) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040681615) (lf 16845684774) (lf 16040681615) (lf 16040681615)) (node (lf 16577798329) (lf 7305649325995941199894) (lf 16577798329) (lf 16577798329))) (node (node (lf 114908697059465) (lf 12885426211) (lf 114908697059465) (lf 114908697059465)) (node (lf 101717107957927) (lf 9371909846634584522782) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430150857) (lf 891820488761327684) (lf 14430150857) (lf 14430150857)) (node (lf 3326231) (lf 114362497499206) (lf 3326231) (lf 3326231))) (node (node (lf 100615985488019) (lf 1144030864524427348) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575901) (lf 139650057355316) (lf 4362575901) (lf 4362575901)) (node (lf 17248821469) (lf 6493992579054663139336) (lf 17248821469) (lf 17248821469)) (node (lf 3359067) (lf 9076626843361478115376) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000343173) (lf 83567380332568) (lf 10000343173) (lf 10000343173)) (node (lf 10846928731713944436742) (lf 94568200896536) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 57729796874309) (lf 698136016963354636) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944145) (lf 1153003977911222292) (lf 7449944145) (lf 7449944145))) (node (node (lf 3020038157) (lf 864777994370547742) (lf 3020038157) (lf 3020038157)) (node (lf 3288702993) (lf 7822320292945868685340) (lf 3288702993) (lf 3288702993)) (node (lf 5436416017) (lf 2056428) (lf 5436416017) (lf 5436416017)) (node (lf 25502318652) (lf 1062963871335710742) (lf 25502318652) (lf 25502318652))) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813353) (lf 819754091852234792) (lf 31339772813353) (lf 31339772813353)) (node (lf 1008923978503880856) (lf 1098987171132375110) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3162407) (lf 2097388) (lf 3162407) (lf 3162407))) (node (node (lf 31337759301641) (lf 702640709391581200) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362592287) (lf 123159530176596) (lf 4362592287) (lf 4362592287)) (node (lf 1892515) (lf 1153018270757289992) (lf 1892515) (lf 1892515)) (node (lf 3211625) (lf 1153056756349190192) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2617368583) (lf 900803493190197272) (lf 2617368583) (lf 2617368583)) (node (lf 26940786663433) (lf 9371765728147973521432) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027399365) (lf 738675560569667598) (lf 14027399365) (lf 14027399365)) (node (lf 13724904574675183108148) (lf 1062946279015186452) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 774704907479523460) (lf 98966985670696) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12282388627) (lf 94568603549726) (lf 12282388627) (lf 12282388627)) (node (lf 1531287650685304900) (lf 138004548321316) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 17249067201) (lf 17181212708) (lf 17249067201) (lf 17249067201))) (node (node (lf 117108525670547) (lf 864791194952532022) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953526455) (lf 1144019866924613672) (lf 12953526455) (lf 12953526455)) (node (lf 2056395) (lf 78074452492296) (lf 2056395) (lf 2056395)) (node (lf 3359035) (lf 7231952429390097743908) (lf 3359035) (lf 3359035))) (node (node (lf 253979) (lf 810727101253877776) (lf 253979) (lf 253979)) (node (lf 1441187619047702576) (lf 8265096207105371308084) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15638241477) (lf 8560226073697495678984) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 1062977068562448452) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13745036271623) (lf 10940022812) (lf 13745036271623) (lf 13745036271623)) (node (lf 11611234443) (lf 8264852999531353325596) (lf 11611234443) (lf 11611234443)) (node (lf 5436432453) (lf 1130512368053829652) (lf 5436432453) (lf 5436432453)) (node (lf 16577880247) (lf 91269531746326) (lf 16577880247) (lf 16577880247))) (node (node (lf 9346855575561) (lf 11544059948) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025317) (lf 7084369466302363254814) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 882802294390292528) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 135251742343216) (lf 3514795) (lf 3514795))) (node (node (lf 30238650343447) (lf 963875879145463872) (lf 30238650343447) (lf 30238650343447)) (node (lf 1548467) (lf 139649520484396) (lf 1548467) (lf 1548467)) (node (lf 15101321375) (lf 7674521149379438624776) (lf 15101321375) (lf 15101321375)) (node (lf 3375433) (lf 8560081975002093977638) (lf 3375433) (lf 3375433))) (node (node (lf 10551960965571011592206) (lf 117657408552976) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 680003) (lf 7896161332227578953792) (lf 680003) (lf 680003)) (node (lf 7986798631) (lf 101164465455116) (lf 7986798631) (lf 7986798631)) (node (lf 98966985793588) (lf 140753327947880) (lf 98966985793588) (lf 98966985793588)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 734173610343907344) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999886538786652302) (lf 7822230214356251344912) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5704851525) (lf 9371954901322555981888) (lf 5704851525) (lf 5704851525)) (node (lf 15638257831) (lf 6125057699778824273932) (lf 15638257831) (lf 15638257831))) (node (node (lf 40134926082057) (lf 819740898585133084) (lf 40134926082057) (lf 40134926082057)) (node (lf 11068316686594672508964) (lf 864776894657396764) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 182523896823820) (lf 16845553686) (lf 182523896823820) (lf 182523896823820)) (node (lf 140204310421687) (lf 114359276273686) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 44533509398543) (lf 900827139401121836) (lf 44533509398543) (lf 44533509398543)) (node (lf 9002857885867424759956) (lf 7822284265248361283614) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134471) (lf 1071953478740197424) (lf 14430134471) (lf 14430134471)) (node (lf 3293449) (lf 127555697705016) (lf 3293449) (lf 3293449))) (node (node (lf 47830836371463) (lf 954873083104755784) (lf 47830836371463) (lf 47830836371463)) (node (lf 1564843) (lf 7896071249239915102252) (lf 1564843) (lf 1564843)) (node (lf 1826975) (lf 96766150443016) (lf 1826975) (lf 1826975)) (node (lf 3440973) (lf 1062950678269722662) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1089541) (lf 1008913528579162128) (lf 1089541) (lf 1089541)) (node (lf 88255274414891845003001860) (lf 6641539518842936737816) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503909063) (lf 882790748243132424) (lf 15503909063) (lf 15503909063)) (node (lf 130307833233580) (lf 6125057700878335901710) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 900803498022609030) (lf 107212987236382) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 8707709976289488486564) (lf 7379508363183486566428) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1071971074081079438) (lf 13153894427) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443580601) (lf 9076590800270807924758) (lf 16443580601) (lf 16443580601))) (node (node (lf 114910844559497) (lf 13423108168) (lf 114910844559497) (lf 114910844559497)) (node (lf 100617327796375) (lf 900814488306286632) (lf 100617327796375) (lf 100617327796375)) (node (lf 1761481) (lf 1130531062973005892) (lf 1761481) (lf 1761481)) (node (lf 3473693) (lf 17181491270) (lf 3473693) (lf 3473693))) (node (node (lf 118209782210711) (lf 1144031966183538774) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094009373) (lf 123157516910646) (lf 4094009373) (lf 4094009373)) (node (lf 843843) (lf 6494001586253917896712) (lf 843843) (lf 843843)) (node (lf 3318163) (lf 1153029268558086192) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 13087473688) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298439) (lf 109961363914776) (lf 127005875298439) (lf 127005875298439)) (node (lf 12101532530700077006856) (lf 747682759690207244) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 202317522141232) (lf 108861583835156) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 95117487743115) (lf 954849988058832926) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751766673) (lf 8265096193911231774748) (lf 106114751766673) (lf 106114751766673)) (node (lf 123709085524113) (lf 16846340214) (lf 123709085524113) (lf 123709085524113)) (node (lf 1720444884563509310) (lf 91270471270436) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1220629) (lf 900818892459933748) (lf 1220629) (lf 1220629)) (node (lf 35737953542185) (lf 1144013269854748712) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827037) (lf 1044949473161969744) (lf 1827037) (lf 1827037)) (node (lf 3391789) (lf 17181884534) (lf 3391789) (lf 3391789))) (node (node (lf 1261038683667218440) (lf 7379400270195359711248) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953575607) (lf 7084369478396991160372) (lf 12953575607) (lf 12953575607)) (node (lf 1990819) (lf 1062950676256456712) (lf 1990819) (lf 1990819)) (node (lf 3408241) (lf 8560181064089500958776) (lf 3408241) (lf 3408241)))) (node (node (node (lf 9597689991) (lf 1008913529116033048) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061861) (lf 7896107267041817853976) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595131529) (lf 1071941932995690510) (lf 128106595131529) (lf 128106595131529)) (node (lf 2023543) (lf 7674728321559367811092) (lf 2023543) (lf 2023543))) (node (node (lf 1215980696489771014) (lf 109962102112296) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 64325255864357) (lf 100066161770526) (lf 64325255864357) (lf 64325255864357)) (node (lf 134704470319301) (lf 792724804284579878) (lf 134704470319301) (lf 134704470319301)) (node (lf 3187075) (lf 114360350015526) (lf 3187075) (lf 3187075))) (node (node (lf 117110136316053) (lf 954863187500105782) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953526425) (lf 1008922871206674472) (lf 12953526425) (lf 12953526425)) (node (lf 14832803997) (lf 7231790284410349322248) (lf 14832803997) (lf 14832803997)) (node (lf 3506497) (lf 8560172045895129923620) (lf 3506497) (lf 3506497))) (node (node (lf 1269899) (lf 1143993478645350416) (lf 1269899) (lf 1269899)) (node (lf 141300197728433) (lf 8265006136212335362102) (lf 141300197728433) (lf 141300197728433)) (node (lf 16443547845) (lf 1071986462813962248) (lf 16443547845) (lf 16443547845)) (node (lf 3441021) (lf 1153035867104346182) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1335429) (lf 107212047712272) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 9371765723749927010320) (lf 1335331) (lf 1335331)) (node (lf 1026937276696404162) (lf 9371954905720602493000) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577781927) (lf 7305649320498383061004) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605869319544422404) (lf 900805692213452828) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 97318390292645) (lf 1008892084880736284) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027415695) (lf 891797948437413910) (lf 14027415695) (lf 14027415695)) (node (lf 17249001717) (lf 134150485868566) (lf 17249001717) (lf 17249001717))) (node (node (lf 44533509398537) (lf 1144008874291871788) (lf 44533509398537) (lf 44533509398537)) (node (lf 1499191) (lf 7822320294045380313118) (lf 1499191) (lf 1499191)) (node (lf 16577650887) (lf 1130512370469748792) (lf 16577650887) (lf 16577650887)) (node (lf 3457297) (lf 17181376568) (lf 3457297) (lf 3457297))) (node (node (lf 84023517546408279848181766) (lf 1144024264971190339) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1466523) (lf 8265105209906579554348) (lf 1466523) (lf 1466523)) (node (lf 193520556818512) (lf 114358336749576) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375445) (lf 1062977066549182502) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630585349) (lf 734172511369134104) (lf 4630585349) (lf 4630585349)) (node (lf 810742502000967812) (lf 10200875032) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1646665) (lf 936833943771676680) (lf 1646665) (lf 1646665)) (node (lf 15906668716) (lf 8560027918612425900046) (lf 15906668716) (lf 15906668716))) (node (node (lf 9597722763) (lf 13087522846) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488437388) (lf 7896026204447548293148) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1712209) (lf 13288824902) (lf 1712209) (lf 1712209)) (node (lf 2105529) (lf 1062950677195980822) (lf 2105529) (lf 2105529))) (node (node (lf 936845489248256140) (lf 14228676692) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 9076653869361651925158) (lf 12214255656) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101239449) (lf 1107993268392067099) (lf 15101239449) (lf 15101239449)) (node (lf 3408159) (lf 135253889826896) (lf 3408159) (lf 3408159))) (node (node (lf 7896026205551489900690) (lf 83572547584016) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953559213) (lf 117660629778496) (lf 12953559213) (lf 12953559213)) (node (lf 1925349) (lf 1153012773199069192) (lf 1925349) (lf 1925349)) (node (lf 3473761) (lf 9002947953457562779696) (lf 3473761) (lf 3473761)))) (node (node (node (lf 7231862348606289805445) (lf 819744752580083736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 139648178307096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 891797947766325260) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577880275) (lf 134150351650836) (lf 16577880275) (lf 16577880275))) (node (node (lf 95118293082253) (lf 1144003926154002462) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995944592) (lf 10603528222) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916691) (lf 792723704772952100) (lf 14295916691) (lf 14295916691)) (node (lf 141304358887615) (lf 108862657576996) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 46732801155093) (lf 963869287243235380) (lf 46732801155093) (lf 46732801155093)) (node (lf 11511056563710617616408) (lf 963870381587218472) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1810587) (lf 1071984265065775208) (lf 1810587) (lf 1810587)) (node (lf 3359031) (lf 8560036937906308562980) (lf 3359031) (lf 3359031))) (node (node (lf 10268893333) (lf 6715326490739862650896) (lf 10268893333) (lf 10268893333)) (node (lf 17114325175) (lf 7822284277342989189172) (lf 17114325175) (lf 17114325175)) (node (lf 7047258181) (lf 8560172030501967134728) (lf 7047258181) (lf 7047258181)) (node (lf 3309941) (lf 140753327554616) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10134610055) (lf 711654507528044572) (lf 10134610055) (lf 10134610055)) (node (lf 57728185999397) (lf 711654505716105244) (lf 57728185999397) (lf 57728185999397)) (node (lf 15638012041) (lf 16845537300) (lf 15638012041) (lf 15638012041)) (node (lf 65427854778423) (lf 8560226080294565445652) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 87420906365063) (lf 116561319460904) (lf 87420906365063) (lf 87420906365063)) (node (lf 93091568025198314593337380) (lf 117658348077086) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295802005) (lf 936839992360697894) (lf 14295802005) (lf 14295802005)) (node (lf 3260675) (lf 17181229094) (lf 3260675) (lf 3260675))) (node (node (lf 6641530511650192507012) (lf 1008906378532118582) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 499755) (lf 98967589650476) (lf 499755) (lf 499755)) (node (lf 8523620447) (lf 1062930885046861832) (lf 8523620447) (lf 8523620447)) (node (lf 3293509) (lf 9076843009546522525732) (lf 3293509) (lf 3293509))) (node (node (lf 1279055281468424204) (lf 7084324422609508073488) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 1153027620231151800) (lf 9371900852629469298742) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7449944167) (lf 6051171644292049518604) (lf 7449944167) (lf 7449944167)) (node (lf 3359103) (lf 1062977069367754832) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335431) (lf 819744752043212816) (lf 1335431) (lf 1335431)) (node (lf 417827) (lf 9371846788543219826704) (lf 417827) (lf 417827)) (node (lf 1026937276495052932) (lf 16845438984) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7047028777) (lf 6051207674188580175886) (lf 7047028777) (lf 7047028777))) (node (node (lf 110510650499207) (lf 954870333855924252) (lf 110510650499207) (lf 110510650499207)) (node (lf 103915728511141) (lf 98966515908636) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040730767) (lf 11007123492) (lf 16040730767) (lf 16040730767)) (node (lf 2105591) (lf 6493992586751244533782) (lf 2105591) (lf 2105591))) (node (node (lf 97316511015053) (lf 13087703092) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424633159703) (lf 7896161313535881281566) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804116066455) (lf 138004548485176) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277077) (lf 15839297604) (lf 3277077) (lf 3277077))) (node (node (lf 100615985504407) (lf 1008922875703066708) (lf 100615985504407) (lf 100615985504407)) (node (lf 9224227824150015983770) (lf 116560312827956) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101321425) (lf 135249057988616) (lf 15101321425) (lf 15101321425)) (node (lf 3408215) (lf 8560118009296671146032) (lf 3408215) (lf 3408215)))) (node (node (node (lf 4630683653) (lf 711652308504789016) (lf 4630683653) (lf 4630683653)) (node (lf 8412526040113556504708) (lf 900803493189976088) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874311) (lf 138004548091912) (lf 57729796874311) (lf 57729796874311)) (node (lf 17114718443) (lf 1062977064938569742) (lf 17114718443) (lf 17114718443))) (node (node (lf 1155085) (lf 819744752982736926) (lf 1155085) (lf 1155085)) (node (lf 3288703017) (lf 7896071240443822080028) (lf 3288703017) (lf 3288703017)) (node (lf 6510223377) (lf 15570526312) (lf 6510223377) (lf 6510223377)) (node (lf 2056435) (lf 8560172038198548529174) (lf 2056435) (lf 2056435))) (node (node (lf 1543675923) (lf 15033172035) (lf 1543675923) (lf 1543675923)) (node (lf 9076653868811560468630) (lf 14362001448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101141145) (lf 1130531063107223622) (lf 15101141145) (lf 15101141145)) (node (lf 3178789) (lf 17181769832) (lf 3178789) (lf 3178789))) (node (node (lf 1253401) (lf 7822104113566684741648) (lf 1253401) (lf 1253401)) (node (lf 12684992669) (lf 123158724870216) (lf 12684992669) (lf 12684992669)) (node (lf 1925351) (lf 7674638242969750470664) (lf 1925351) (lf 1925351)) (node (lf 3309923) (lf 1071986465498316848) (lf 3309923) (lf 3309923)))) (node (node (node (lf 2617319431) (lf 864774695835664408) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 8264952076524132401176) (lf 22542605918217) (lf 22542605918217)) (node (lf 15638012103) (lf 1098963530625744908) (lf 15638012103) (lf 15638012103)) (node (lf 7852679253) (lf 9002749779680795328532) (lf 7852679253) (lf 7852679253))) (node (node (lf 774698310208405636) (lf 107213926793256) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282405043) (lf 963857187447570462) (lf 12282405043) (lf 12282405043)) (node (lf 8929188018558074372242) (lf 891802896575283236) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445881521099197104318) (lf 130852890460196) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 99516071190675) (lf 1008913530995081268) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107974297) (lf 954868679756480552) (lf 101717107974297) (lf 101717107974297)) (node (lf 1826971) (lf 1130538762775740532) (lf 1826971) (lf 1826971)) (node (lf 3211577) (lf 8560081973902582349860) (lf 3211577) (lf 3211577))) (node (node (lf 12416393353) (lf 9371657637358869921808) (lf 12416393353) (lf 12416393353)) (node (lf 11806208975238779568176) (lf 7822320306140008218676) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 6778560549) (lf 8560181037701221892104) (lf 6778560549) (lf 6778560549)) (node (lf 3309943) (lf 8560226106682844512324) (lf 3309943) (lf 3309943)))) (node (node (node (lf 13355901063) (lf 107212853018652) (lf 13355901063) (lf 13355901063)) (node (lf 57727649128457) (lf 7084261378811794538524) (lf 57727649128457) (lf 57727649128457)) (node (lf 1925323) (lf 1130504671472320532) (lf 1925323) (lf 1925323)) (node (lf 13798732086115580952630) (lf 140753327259668) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10671480967) (lf 123158389325864) (lf 10671480967) (lf 10671480967)) (node (lf 99517816152213) (lf 7896017198347805163550) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470204565) (lf 140748629696550) (lf 134704470204565) (lf 134704470204565)) (node (lf 3416479) (lf 114361021104176) (lf 3416479) (lf 3416479))) (node (node (lf 7822230220957683957892) (lf 954868685058244672) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 516123) (lf 116559775957036) (lf 516123) (lf 516123)) (node (lf 8523603999) (lf 6789077433839769534472) (lf 8523603999) (lf 8523603999)) (node (lf 3260743) (lf 1153052357497307172) (lf 3260743) (lf 3260743))) (node (node (lf 990895282651873420) (lf 105562780467216) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 565315) (lf 7896107289032050409536) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 6789077436038792790028) (lf 7449927751) (lf 7449927751)) (node (lf 3473791) (lf 140753327751248) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1597579) (lf 963859940119330832) (lf 1597579) (lf 1597579)) (node (lf 1466531) (lf 7084252369413516525592) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 792718755695558664) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040960235) (lf 96766553096206) (lf 16040960235) (lf 16040960235))) (node (node (lf 684626317392527492) (lf 1144000075715338268) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130304812916909) (lf 117658213859356) (lf 130304812916909) (lf 130304812916909)) (node (lf 14966907023) (lf 11812429872) (lf 14966907023) (lf 14966907023)) (node (lf 2023609) (lf 8560027923010472411158) (lf 2023609) (lf 2023609))) (node (node (lf 114910844559503) (lf 12886237248) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015777091751) (lf 9371954882630858309662) (lf 105015777091751) (lf 105015777091751)) (node (lf 1761493) (lf 1130512371275055172) (lf 1761493) (lf 1761493)) (node (lf 3424537) (lf 127556637229126) (lf 3424537) (lf 3424537))) (node (node (lf 118208171532435) (lf 1144030862041055299) (lf 118208171532435) (lf 118208171532435)) (node (lf 532541) (lf 105565330604086) (lf 532541) (lf 532541)) (node (lf 17248821457) (lf 6789140484234552836104) (lf 17248821457) (lf 17248821457)) (node (lf 3391835) (lf 1153022671488221232) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 107212584583192) (lf 11074084997) (lf 11074084997)) (node (lf 10847144912192706764834) (lf 8264916047727113371672) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 44535120437257) (lf 698139315498287116) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944113) (lf 90169885884436) (lf 7449944113) (lf 7449944113))) (node (node (lf 24740957888517) (lf 878307491057238046) (lf 24740957888517) (lf 24740957888517)) (node (lf 35737416572945) (lf 7896107269240841109532) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510223377) (lf 15973179502) (lf 6510223377) (lf 6510223377)) (node (lf 25502318652) (lf 1153035863883120662) (lf 25502318652) (lf 25502318652))) (node (node (lf 14161191059) (lf 819754099167117364) (lf 14161191059) (lf 14161191059)) (node (lf 31339772813337) (lf 864790088797028392) (lf 31339772813337) (lf 31339772813337)) (node (lf 778323) (lf 1130537660177088582) (lf 778323) (lf 778323)) (node (lf 3211559) (lf 135255903092846) (lf 3211559) (lf 3211559))) (node (node (lf 31337759285257) (lf 6346382602065745772560) (lf 31337759285257) (lf 31337759285257)) (node (lf 8523358271) (lf 139652204838996) (lf 8523358271) (lf 8523358271)) (node (lf 1990891) (lf 7231952413996934955016) (lf 1990891) (lf 1990891)) (node (lf 3309929) (lf 7305793459875714990136) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4764852231) (lf 954852741401444376) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128487) (lf 7822284261949826400280) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 747682759824424974) (lf 128107132035269) (lf 128107132035269)) (node (lf 16443662517) (lf 7674674278363839266836) (lf 16443662517) (lf 16443662517))) (node (node (lf 1171471) (lf 100066497314856) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 7084324430306089467934) (lf 16308920467) (lf 16308920467)) (node (lf 1531270608053633044) (lf 1071946881670430756) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 141304358772929) (lf 96768163708966) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 86321931657349) (lf 864791188510081078) (lf 86321931657349) (lf 86321931657349)) (node (lf 12416639129) (lf 954873077803057192) (lf 12416639129) (lf 12416639129)) (node (lf 1663131) (lf 1062927586511929352) (lf 1663131) (lf 1663131)) (node (lf 3350935) (lf 8560118002699601379364) (lf 3350935) (lf 3350935))) (node (node (lf 221203) (lf 819734300642836496) (lf 221203) (lf 221203)) (node (lf 1441187619047669808) (lf 8265105214304626065460) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15638241445) (lf 1062963870396186632) (lf 15638241445) (lf 15638241445)) (node (lf 3219847) (lf 1153049061109858372) (lf 3219847) (lf 3219847)))) (node (node (node (lf 22541129293831) (lf 10469531676) (lf 22541129293831) (lf 22541129293831)) (node (lf 15772000427) (lf 9371657643955939688476) (lf 15772000427) (lf 15772000427)) (node (lf 5436383245) (lf 936833944576983060) (lf 5436383245) (lf 5436383245)) (node (lf 17114783959) (lf 96767089967126) (lf 17114783959) (lf 17114783959))) (node (node (lf 26939175854093) (lf 810742495423397932) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702591025301) (lf 7379517371482252951582) (lf 134702591025301) (lf 134702591025301)) (node (lf 12618104422856248672326) (lf 891809493645049904) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3547567) (lf 17181311024) (lf 3547567) (lf 3547567))) (node (node (lf 47830836387863) (lf 1008911876090257472) (lf 47830836387863) (lf 47830836387863)) (node (lf 1548459) (lf 7084360466799689891884) (lf 1548459) (lf 1548459)) (node (lf 1827031) (lf 8559964864919107715080) (lf 1827031) (lf 1827031)) (node (lf 3424585) (lf 1062946280223146022) (lf 3424585) (lf 3424585))) (node (node (lf 10551960982613777399830) (lf 123154966773776) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1614019) (lf 8265096213702441074752) (lf 1614019) (lf 1614019)) (node (lf 6912794663) (lf 114358605185036) (lf 6912794663) (lf 6912794663)) (node (lf 734170311808974864) (lf 140753462198382) (lf 734170311808974864) (lf 734170311808974864)))))))
set_option maxRecDepth 524288 in
private def p28536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d7c3ec40938de61dba048c5fd2189000604880010125093e191824e839b0734837446387fe118a33bc5ff215519ce388872e8b4b19dc2d2867288c7012c2315111842617fc121446388c61052887c75f0ef64302886c1d7014d442e1e88589210144263258674a20f1efc30c50ed86220ba439e90eca20b13bc0b85103853a0a441cb51018542035a286c50d0a12158287fc61921361eea84fc401089e427a38dc3f700c610cc27e90ff0e360632850c5e709da4282811c3ff20451c6e38d8776a1ff17ec27e841ca1fb437402c87bf011e1c1e3d38706a1f7074487cc06901490cd6306806d08590cce1998385066943de01d811521991d561088754a1db084c87650f5836206bc00680f301411f4e3a0870d8fa61c32879c5c50b7241ea878c00d001206aa877c009035943b62fa806104851c6e3e1871aa1d711bc053430d8cfe1a040d74309861a0df4184505180f24142874c5790b41439e1cf83a916fd06ce01d809f0026035a0d7c1b3002a06ba279c68109e5439687290e71da609b478350e784e209e476550e59b2236241378d829e8b3d1476e82eb1ca5438e6b08d9505d6360a52cc219008a08ba317c3bd0ae24212315c34b067a0d1c52c45af8c5e16bc31550e1817a422c14590df8fd21d263e587488e971dac3a550dd8be61862274c4e90ac1082e1c0837b0afa082a86dc0f50049436609d81aca1af16b42d7863a8f831d7c3e050d58bc64112373c5f500ca186437387baa1a704ec0ba50d1815e03e2867c57f0ac1433605780d6a197151c2a584a28413161c10450c986361fd43a8c7db0ea1105e1ff85e7082e159c27b83e083ef07840fb47df83ce078406a47cd8fbe1f32863c21d04fa0092855c0592155431618982428ee31c04373c6e70ee2106a861c0170b9543062ff841b87f2106a85fc2d7072d42f60e89054a1770e041c982a4a173012c0b850b78436182c2e550b5a03e1c02859c1430a12135a858c60b00d60932857c08d0e731ce43ef8702a15b407c3dd50ab87f2106c04690a98ee21f743804d1b888610dc6164c839a360b9464150a789ba42963f387938fb61e4a851c0f9094942861ff8465213f010420a47e3800e1cdc3ee86e48def1f8c37b87ab0b211af61cf86bca13b1cdc84dc7dd0ee1426684c909b1dd2094c769509b84d6097c76350999d923be412c8ede844b0844112509780d2028284ac06700da1292849c0790949193635b864d0ac11d5617285d1006a089a39ec3510e7a1f743aa5091827605c206ec58907a21b5a06cc0d900160372812c3cd204942168428590a11f1ad42c0868b0da942360ee83c102fa07fa845c3a90d8142261cf856d210f164c842c3dd21071ec43d98766a103078c10443f58af61ad436f83f387961b5a0bcc54f0a8e082a0b9c173001a05e2054c3f506f60fca053c0a90012029a82ac069014d1bae02584108dd3001c37586e89dcb02c406b4e158b261d5e364871fa01e1ea21a9c7db0e3d09262ee840e80ff177c30d400580aa015c02c80fb00fa01fc08490551c2a3a1477a8ee500a241e478f821b04920c8419483271e0632c4657800500020b4416683d505060ebc1a983970eae0a3c3758ecf0e7241fe2e882249c3b086c1264e15821601540298e1d1d0e125470a46d384361b4a39ac4010e693876085805700a23874773907d843618441264e1d80ae014c70e840100a2184439a507b8a2210b2369c321049d13ce1e786d289cf139c2798560a0f3086c303824ca0ef02cc07c507585ae0cba839c04b02e941c68308756a0df04ec0d846d98d6a1b623acc7c30eb1415682a830f00ae01640288ee520db086c12450558216015c02990551dce387624a8e1ca0ab01441879054a0d70ffc20b506987fe08640268024a0cf178c20747cfa0ca1862379c6f30f9d145624584910a2a1582634cc6918ce1582832d0610f79418e2f5804d082541863ef8738a0b30cec51847358a221144216413d827a0e5a05ac1e701691bfe39a85930dfe1ed2396d0590e59094635a82510c16183c36c505f8436094282ec13b0355401e2b29006a0b70edc0fa50598fe21ea20aec16b02ba00920fac56703e9415e8258592a0ab086c828505387620fc2824c1e120911c5e3e187168edb1f7c3b650518c22093a827c7a90f2b1fc43ca504d8e221eaa3a3c7e50e8d412e80b87aa8f371e543f887e08f331ecc3cd46f98df21e623a9c79b0f661d4a824c3b103ed1b4e35a86d2a08f0b144fc50458c3e189a3e2c7c50c8d410e3a687db0fcd1fbe39487ea8f8b1fbc3f887c48f9341043f486470df71bec3e45041874e1b0281fd00f0fc140f61d783eaa0770d848065039843a087c1cb503784b23b6a81ad02d07b51c8e3b187118fca1c8a37ec6fd0e2140ce20184050ac140c626585028f8f1f1c324502f858a0f720f6c1db03d940b680b8762a0570ed40b083e0a05307dc0f983b502e9409e1dd8ba0a04b078c0cb8208a047179c20a50218e6e407e3ee873c8ed31bfc3b4501d8276009280dc1e30415406632386c10f8f1f1c80bc7e50fc540563b090138fe21cb2808c7f90e671ecc399500f8fe21fba806c3ad07d5402e1d982a6a0131fbc3f88760a00f0edc0fb47298dfa1ca20fac1e102c607d21f0c1e103e90f7e1f0836b07bd40160ed839d03d9400e0ee8571077a07fa800c4770945) (ReplayFast.packedGroup 6 0x28147b391531d9e1a941848e7b1c7e3b645ec82e91d952f665ec84fd0d363b6a8a9c03b22a64674090916f9da245bc769515383ae463a74fc3b107c13a5e1e482049d2b3a5402e8e9d1d3e3a5c12f9152a3433b2c76383112341468e1e68204a3433b2c7698ec704c617d402e82430e861de48608ecea33f0c44887518d85b2051276bc06d22ea1f54502918d02423b4c76b863f1d914636036803b0145460e76891832319467603580a2a2c7458c768519b8bba104a83fd07f1ebe3d2c12f8f54940b37e47688a05233311fc766519784c63b1a8c6d18d232b3b3c2188ecca31b01b43ea8ecd087a3b4a376c70d0dd9462674f843d1d35281650285dd230a4622502d1831ece46340ea81d72142129c73d8ed122f606dc50280950fe23b4c71f8ecb1db243b47634a05861228147658e3f05d23b628c9c57d040d464602e82131c7e37e473d8137006202b4374518f9d8e3b2c8c783111cf5463e8c782631da5463e8878ecea04713dc811518d80da10b42d680410825461603687d4a30701048c285dd230508362c4820ca31717748c4c76b094d4616768918500da458a8c2ced1230a458a8c3ccd719b215828c2c041085a16b48c1c533082946062c38206a2ff176430d517d9c5a10c4715517b9c3604046fc4f67a1f6003403481d10fc91d063a082449ecb3d9c7b5843d1ec945e6708843d1c1945de02e85f5048145d6304842ca2e738bc21b8e2ca2e338bc21e8e2a9e9b3d3c21e8f4c9ecf10dc2188f66a2df190c764516d80be454a870d0e1218145ae2f18412a2d318f476b516782761f928b2c5510ab212928b1ced3086e3b3a8b0c0c50049456637080a8a2a743042ff90e0a25b405c82050fd8afa406a87ac56503e51f4e07387d3048143863bd8745048141fe83f8f5704b63d3a83fc26304ea3d22814c4a70fe3182c70e47178b0e0f4480d40078e2e001a3f2c1ad03620f343eec58720351f6e308842c8fab181421647cb80de43d23e1c43b21f91ee60f09028812317d404847b787524382128c21b04a11ece1d4828a8f6300ec8ac47a780ce454a3d2c05322591dae300861a8ceb0c4c33a44ab80ae12aa108c21120fd08060ee82008453084411442278422089a0f7c1db03dd07ae0ed81ea8407077410141ff83ba07fa0fec1dd03f909161098244847b084c11e441d87f2107211fc213047d107e1fc841e8e571dac39547138ed61c4a38ac7b30e291e2e3d987b08ebf1ecc3c546f58ebe1bd23adc75f0eb51c263af87088de31e9c37847798f4e1de23c4c7cb0f111e063e587808e1f1f2c387477f8fb61dfa3a6c7db0e991bbe3f286ee82731f9409c47858fca1e123cec7f10f391d3e3f8874e8f471f0c3ea46e58fba1b922d5c7b90b551e863db85aa8a8b1e842a2479f8f4615123cec79d0a891c563d285448ddf1e7c2a241398e2a04e2003c6ef000d1bb637680068dcb1b9400346f18de2001a37ac6f5000d44860f09120a22b017c88a50f380ee43ca875c1d721d50cd62008334a167101485950c180ca43023aac26f0ea91bae1ff86ea82f30f240bc43f38d6a0fca833c3ff20cd09261ff82488da701d4369473580ee1cd28afc60700fd41de0389076a00f0784803414583ca0512329c6b70ca50a0610e82808da31ad436846d58d6a1b5236bc6b50dad092e10d824a83e307840f841f383c207ca0fcc1e103f108de10c8236846b086411a4231843208c2119c219046510461ff8410885b100421642e1843e0b8226bc40509ad08be10c822e840f078c103420d83c60832102c1e3040918361d586be88270ffc209440f87fe103a28bc60d0a2d423e1e7908e81bb1ad406e506387fe418a8aec05f00ca389a126c0250b76093282ac11b20a9456e0c88024a2b3048404f515781d60092157c56702e90aa6154837f055d45562a584a8a2a7046c04f5151823644328a7c4590802143c19a514d8a8e152c252514b8bc644728a4c041014942c610d90b08e8b1d7c3a2511f84c6447a8a3c1d5007a450a18ec31d072d4516020846521f543b613190eca28701ac052409184c60244856d0ad0c31450634b80a8a27f156428c432384360c8c307824a849f086c127513d8f561e463f2879089eb1c8c1eb44e989ea13a2206c3f70819090e1098242a23f084c2fa911e8ee317cc3b8513b81fa023289cc5f30835414610d90508483084c120505186424142896c5f5225944de0588560a26b0424046424f8c1e093a899c61f0c491f063e08708a26342d4044512f8e8a16ac3af87b8a0f701dc83d449f893e158228bc40100ee145c216467584c2015c33a4e158ade385239ec30f0de512ae0df82e90e79129e2538553095519762e984db0cb91cf613083130e7a0242385c7dd0e1544960ea912488c71774231475d8af61682231c4ef08c50de63f8875d06f144b6109825d04811c763af871ca2571764822511183aa00f4050510f80ca443c88846f38436414233ac5fd0122192c33a86f30e8944a63428332a24f00f404f510fa21e1d12892c03d014910561ff8414a247039c3868774a243159c0f947198fba1c6288fc311048544761ff804708250246109809084130824868511b826e063283dc6050802115c83d51198b7616f4012511788021764023844d082544562fb841aa227016420d50c58b0a1b62837c5a321551dbe226861a8de7)) (q (ReplayFast.packedGroup 6 0x15941f05211876e4842267c4cf0289484e12b8f7ca42315948ea520b819e07c490582aaa41f1f1c35d520d86ce0fba905c2a502be48262f28234a40f0eac360520582c20c1a901c655060d480606781f0a3ff0d9c05451fd898a43a28fdc147061147e60b38306a39716c48e551f7897240628fac78b0b1947ce3708363015147c61e591ef8dba0fc23e2c7c50d9147b62be9024a1bf437c14351eb878e0d741f751e9829607b2178d04305e1479e1c682a6a3cb0e1c15351e387961b7c1f851e182da0f828efc79309b947762b28e9ea3b719b436343a1a2ae12020f5c3a1018605440f547278e4e07aa8ecc60704951c9e3c487268f331e643fc475f8ebe1faa8ebc7e90f1212128eac0cf03ed474e2f191d1854a473e13f8624a39b012c8b551cb8b7e1892806c3c706aa4032117c049045d47261e282030d8e471e0bd8667066147162ef8230a387159482451c1846208bc2d680091c3946fe2b281f6a37b0f1c1ad83ee9ecf175c7b351bb839643628dcc5df236f00fc119518588b64612838d10905ce41c28dac05302060222172c1bf05ca1ce4000501d80de40728d9c5ff048146c67b38109215d46be380901f1c2546b60168109215e45ea002c08f000a000203fc60100fd103626d840ca35701c43f851a98bea18628d3c0ad047a469607181830dd146860228232a3330f941cb476f8bba1dba8b4c5eb22d1465e13485d505d6022439c8226a247012489151958b06406a8c8c0090469463e02485e9060208d28c5c79709fd462602384108eef112c3bb5183820642aa8bec02b037e1f0a8bdc5d11ecd45e62f5804d20d545ce1e3903a8c47188c14051718ac204fc26b513b8052014c89d516f8a22112c3ed5169809a1052285c48b0a0f142c2838560a20f1c1c883511d889244728b1c4ef0dd545762ee845f2239408e0259022a2af1e243cf449f8936127a8a9c5f90481448e2ef911f85f608d2884c2e72211443e3f686c2a213175411350ff8c0a186a870c2d7066141c68388350a19f42a470e85ad046a08cc179828f072e0c7c83650a9852e0be41175097889a104a814c28f072d3dbe02991152152022a7b5c2e9037629427b4c1d1212d3d9e019828504490b9601b82e5044d0186030831104853b5e01c84331dae089a716ce2d0f791c3638680a29ecb16b41194f5d84be2cca7a6c5df04653b5e83087bd21b93b3e26690ce9d9b01a404f4e9d8396027a74dc3af07d63a561c382aa9cab11b430d4e35853208ca719c03f045d38c602080a29c5f01ac04f4e2da0c2089a715c587210138a622a80a29c4f019c04f4e1b8ba2186270bc7790f7e299e2fa8a669c2717d413282409c2317fc03290e09c1f04ec8ab90d89c1b0f341984e0b86b60faa703c3c707d937be2c886ef0f552fae02f91232229281609d90728f630b5c18145d38c1e38722a8c5510ab212a2074c5570abe1292072ced101ca03a4035846f0ba63b4a3bac5d922651c3629d809e89ef13dc83546f58b6e18922f6c47d0ddd174e3f8916883670f241f840e59c363b1c074846f01d210bc0d980e522da097c76940e581ca3b220d9c0e9036645bc072c0e508de03a20d9c45b1d9d03960748ed117d603947138e2f1c5a17b48ae84651c5610bc29d81b3024211fc6f74335879e0e5a0d9c5cf08fe37bc0d987bb203e426c20e87b100d2385c88f84fd1c521a7c71941b3a1ba38c413182a11c6a381c71440e597d603a476884651d8e10bc76780e503ae0cd409081b305a20a841f48f74866b3b3423f86af1c2503960728ed321821dec3a285ed1d96017437a911f1d35039686087750e1a1dec1fc805d042601a40e887b122f6174c0728263066a2812703c3e905a51bd62e782630c321eec703847f00d207443d88a0481cb01a43d88e11015a03940fd81ad21b204d472a80310de9381e02e901f2136447c8608e9c9bf3018488f4beb88b203a25ecc2a10b5d2d2e84d90c0962317cc20d85cf21fd2bfe2c4901a94cf173c30c4a059c1e381c70690c10b9e426c3dd90dc866b017405681012182443c3ba830f0e1a06bc0fd80e481d303a403583348ba7382c23f8f5c866b1f6c81442458b9a1862074ce1b1d8e03a45028f67066a39ec860877b0e8a17fc02f8a6723021e8c1878244881b174c2064a6794ce3d340c4824481d303a48c28ece8f471e8c588817d17d51e8e0c0817f15fd03a60748e1a8eef13bc20a40e99ece0cd476b80e91d2a281484c8b4a81d33b1c7b38a05066a3b5c05380fb1eca2d2c0908ecf1ed2016c86087750e1a2f6407483351da243043bb87a30ee617b41fc8f6702fa05fc6fc919108fe00f476690231db23b7434c91091db53da653384fd23421a7c76d4f659ece39ea7a6d18114513b5e5028ed100da0294020803b1e992d2e5a591a31dad3d368cc8df89daf28dc5b0817f15a92f6676991971d952d2e51b8b6103022d2a19ac3351da228145ec9185231645f25ecd17317b245c219ac3351dae01ac83c4ed7866a01ac3ed8a051da245247b246ed8dda039a3a0c04123350cd63a083351da2462c8ca4741866a458a2a9c5530b4117b62fa85ff1ed50cd65028f671da201b419a87d5085a17b476b805b014a029c020803b01f63d348bc80ad1ed2039c18b870d0e813da67b7843d1ed13b5e8a4918897b3010403680a4940b075c0ea8ed72306) (ReplayFast.packedGroup 6 0x44cc62a52e1811a42d48a94c4da5b2319c628843f0ede313296cd2d925bb4b04302842f25b94b7e3208d20a263015c8989152a5bb45fc65d52d9993e319c96692c1197617643b7913300524b6402b808d0e02407c8a98d4b08fe34aa96dc47f19d51dbe3b792c0a5b333bc3208cf48edf18143b752c198ce001464f839303ca0e040f38c531866351c678810904ba19046a7847f1a4a41a41528cdb050a4b044ec52d38252276a889c2731a25319e0028cb718ce1aac61d4c67a226319c2af855725a6181425652d3a226319c65d85d925a64afa96acc4719ea33b49618c5ea5a7114c30d51139976444c967c42f2597176437a861aa51f00a40178c4ca22712540f381e507020e4c94782a520d2319c64f8ca9195e310c01780590212444c3bd8709011a09cc3588ca2a22732fc24a8caf0bee444a963cca9086a32ba95fc55f0aae12b2951c26904e6334294fc4c301f14a3e2d78cbaa39b0e041c791c5251e01241834d5586b20c1a633ccbb0c3e319c6aa91978bb2189a622c02d005231126aac005196d0c06024830098cf32ec30f83810726315e1528b238bca1892002ccbb072607941c081e7000a2c8c62b8c5920d20a9486a4c5989263164220843b257d31666158433184d315e65d8b230c3e00141c981e50702079c61c85e320d20a943164c39987211042218d20987330bc21e8c2696472c8c0028c9f1872110c9694b23800a10bc64f8cbb07260e0462c82a518ce110421d8b23188a3134627802d0bc647342078495187e13b49638c3d18ae014c8cb81b703724b3a591c27707020e3c31f8cdf1a560a142f191cd081e32042768d5506160bac5914c679872327a62cc005193e316461cc63f187131660f381e520d2327c22087358c7e34aa002cc9f182a09dc96a92a3253e00a408492cb000a4a149684005a596305464f92d525464a7c0f381e5043210040128049021209dc24a80050e02407c38c84510c7e319c02987a519ea18443ed873509f6319c6408c930f4a04dc0dc8cf5031a0c3c82f40058052001489d808d036e015495b8c58a5a318fc69d52cb982a327c96a92a3253e09dc96584970926318c89d8701203e1e943f88ceca597305464f92d525464a7c08492caa53f079c0f29069193e3134968929f18a94b4631f8c9ea53f00bc94f52a3a5aa327c60a863f25a2311462a802d253f124c62792a3253e4b1a968cc9f0c7e4b5460a8277005204249688493197d4b5e22e84ed081d4b5664f864319654b4e31f8d4aa5a34a1413b855f0aae153c2ad9187235a18fc02b80531a7633b48d58c62a59f4adc62052cd821e042462852cb80524a8a964c08d00b232ba963c103021230f2962c55f0aae128a961c0ad01fe2faa960c4a1025945ee135917aa57f124c68e52bd80b2107295dc1e503c201240b852b984b2333a95bc1e503c614440d652b58b9e174467e804d199d4ace2f88618a563016402b805519fe339c8288c8aa55f09e41388cf9223e333a956c5e308ba104a955c5d908d2186a88cc1e503ce4462954c55f0aae4a9e300860509454a962db862c83a7181c30d41b583ca0e241c781e3035a06d40e9832ea54709dc942408980aa06e404452a1995e10cc65b529f821e125c628529d8886128469a529b8cbe0c1a94cc03f192d4a5e19090f0a52b12546a552938ae20dba88dc4fb061e01540dc911aa50f079c0f192868a1f143c198424d84360932947c1e503ce4a3a948d0b501194a3e11982190b660092946c3bd07b54a2e945825304d23072945cccd04ba3062944d28904d6097c666528999b6094c6785287823a03e2942c5f321554a0e0bf81fca503184403c8e1ca4ff0bf4118527d818607ba93dd0350d8149760cf81a500490c06180925ca4f30f342c181a7210149de2b6856f180949d61e68197040949ce2c18199040d49c62c18199210149be1e681a3040949b6934904d0b211c4e38987b486df0804146c72d0b210a26146836f051149ae8079013078a1b24100863101be12b289fc57f227e12b2934c3a7017207ba7ebc56f0ae22c326eecfd71bba10d47f152678cb61b0c85284e189961382932c681079e498e2c286d4a4c31a5c199525f9b463db41328f50a4bb17a411b447d8a8611f426f525b8afe10a425652598cfe160436a525782c6448291fc3b5247d495682b908a8e2b1c5436052418d164902929c56520551fd63fa86c6a4a30f2c36f9246a49f183c125524d816e07c2924c3672491492e1b39230a4931b841f7515985624562923c3ad06c20fba922c07120d9490e061828aa45b48b43f3524183360cc2364c3c50aee1b2291fc16103e11f1625a87c4a47b17941195203828e480a887c3a703d6196c395910e8c9f193c26b475d8dbe1d7291dc56523f948e61b183eea46f01d48364f5b9eb63eec91ac5e5046148ce34086d4a0870eb48de42efa0860bba918c3b107dd48be1ec8763202e422a916c79309c103b623c80eca4570efc3634e0b878e382a8acc36722b148a61d2865b0d7d140e3cc8502a4170edc06781f102aa057c8ea854b012a0094863920b023602d2912c0cd2449489e1a382c107b14896063802481db03b405a522385ae0c1a38ac7150fd54886333817b0665487e1ec921da05a1b0290dc75f09010bc61d282f10d7d1d463a88730a433092c3798639094d485e305824aa42b))) (q (q (ReplayFast.packedGroup 6 0x4a22127c271192d024e27c8381071e024c1278c5b0bca48f414d804904620c1c3528c330dca3302619d2cd186630741318c229983157c0498c5b247a00242ab90ae98b7093c04984f90abe155c62d86e5199a308c95d8cc11865333604984f9049e316c372855f0aae33346608d12999b024c27c824f18b61b942af85572572330695484570949316e6668c19183a0954611424f812613e462d86b1049d316e14d85ae849f157c2ab824f0dca42bc2ab855f2126093a3b7c04b18b5093e96f92d91865024e97284c319d24b9c972812519a2179491e829b0092024c35886a52399024e11882e303ce0794834876f195232dc636826504f2110464d8ca3049e49fc6628cc10c961034049865c99a333449734ce9a5ce002491e8ce899a34b8c3588cd0a5cf13e460a52e589f2305467485e5247a0a6c024823105a60d8c1c0838f060e1a9496ecca304f232da966d2cd25b933a697186b108d233469548ccd99a209b41308ccc99a333a412b8cd0a5c7325c1388cb69a27344c1388cd0a57309e495c52dfa5be33c412b8cdaa5bf09941388ccca5bb344c1328ce8a5b3307412c8c18a59b09e41308cf0a57709bc13c8c18a57330cc1368cdaa553181c8bf528983ce078c07c50958bca0a8c11944f9a51213e4303846f22fd13e664d84f91946096c12a9094a51313e46518cb704de09d484acc9720fa327a27cc1d709f141f601f923c89f313e40048041007600146218ca920fa11fc659507d824e4aa227cc4f911d71e9c475862498ff05c418548eb83ca079c47547a783ca079c2e085c3004913e603684f90f4e31fc07444f998fe425495d8c7f014a027c27c811520fa11bc944507d8abe07942ab81e7043641f284ac55f0aae4252944d2891a064ae467352bb98fe157c2ab85e5247a08cc15192baa583157c2ab92bba12a001263fd2a90246049c002806b0d6231fa954c46b014d48f614d923c81c7038c380423d84ba06f418891b5216a08f2950c7390ea94a762f392d6a24707940f3821b00f20092857c7f10951319e2eb8039215e0892372c0710fe2448a2d3c2570119060e0f281e718cd038e109870b203e090411e80e30b4e060c37252998aee0802943c4392539448e2af85572502128a6a5cd4b22a633ba882cd0904ba33da64ac1890cda3252837d01507b53446681843b19fd2fae0568bea99031d8c1eb4c7f993e32dc12f8c9a98b707940f09104988b3114673827719e1311612e82651a052ca62af855709512c9e1398ce882a7005c00c86010d4d001e00381528727001464f8c4301fe042462d80671829001665d800509f2203c1c948eb8b6616d401247d380ba1f4a407c5e3008211842094393901e327c1c9821904364a2446c4393988a0e041c98005165200fc15288eb101e13e464f9299188632a4142846b164e4a84249863f197d31160028b29007e23ac64f826b192d2ca60f381e5004a26f64de8cba93b34a8465449bd8b8216cc31248eb996e203e27c80051976157c2ab85d908da186c3008605250e12b227cccbb19024aa427c87751a8d13e600289d90436448c9548d2118a232043058c9f197607940f391ab20be319407f84f90bca00fc11a8025080234c4219880f04ea0d64688480f83ca07840f18877114e203c475809d107e26f4477851d035a23cc0bf8c90937b13640a692bb18fd13e69548c51193e276464091ab18ca03fc002821b2246348465d861f0a9e0e4c1c081e10ab60a948378ed104d6311401e89bd164e101c3148b290bc213e2954cc9f0c8632ec4ec80050436448c6408775255211fc69252a9990232ec945877518a54a2e3218c9ea0fb009420084a4990341f464f8c811a9618fc6a34c81993e00144ec907d0436448c640847f25be34aa933c401094541f683c89d8a0df31441428ed09a33053c93349d9800a327c65d8393070241f415289d9258a346494485d92552116c30d4d199642078454080c31885276668c89d920dd465e678863f19e941be2508cae9a330e4c1c0907d054a32ec68c85b50b8618a268cccb3193e41bc1c9838120fa0a940028cbb224634648cb928916420a1466a843d19b5465e2af8557232d448e0f281e707fe01040124d199966327c837810d072627641c0907d054a001465d855f03ca07842ab81e71a3200948919289232f44ac2545123937a2cca837c393070241f41528cb3193e32ec2af8557095244ac640c64318a5276620c8381072641f41528cb3000a327c65d8c81258a448c8cb906e937b026c4de80c313b1465e9448041192e0a1462251239976187c1c0839320fa0a948cb4c818832157c2ab86431902314a83eccb31886079c0f2906920df11fc6544d19880232ba633c219007e0092622c1e503ce235446b802498231064962467784ba19da3b7c1e503ce3114834928e800b32ec64f800518ce1dbc60885d922664b12640d12b0945313666f8d1922463202608cc531866351c69a92cd00b210e401481e503ce11fc692906919b609a483791b096eb0a942d7476fa0fa4b743b78c6718224b0464f839303ca0e040f38c4d20d211341528c19050a2dd2626cc2f182211fc61346a78bb20e3c2ad861f0b961a9c34e86528edf319c64f81e503ce1dbc12e928b188e33bc83492da8edf327c63392cd258232ec2ec92d9188e015c626876f251e0234380901f22a6) (ReplayFast.packedGroup 6 0x79c66f8d2b1832319a071c0e301160d44002839300a232ec00085d9189e00a40468701203e03a40388ced22a644cc69d40e38116115c64f8351000a0e4c0718051003232ec00085d90c0a448c03b8073212e4a3c35386d3188e310461e823d18951b4e96d86e90da611fc64646a7800a005c00c8cbb0d4e2ca2374c47f1a151b4e11e847f18c1038e02880191a62448c03b807301c519e630f863b0cf2172a1a8c0010da60d44014802b187e118c94746d386a200b464b8c1f19750c8e016802f03c2079c22f928f064633521a8c05908ae00040458cbb03c2079c1a886d30dd2117c3ef811901b603ec14182a3011a1c0484d870918ce318488a8d2a8dd31b4c60845f7821e1dca2d4cca918ce325a2d1c01921850d4665d80010eea0d4220cc0ad23490d4602c808b0726023438287590e02426c80f8703000a0fe464f8457197600042ec855f0aae153c2ad87350832181c03a90ab0b4616a42fb8c5518d2324c8d880ad0e121ba411a813704960b8c626830f037a0d4220cc4192366316a39ac05907260234380901f000a01c465f9153193519e62ab8389071e156c33c86d50d42194a22fc45f22d5115e64f8cbb00020b9422b86d30abe155c251860725551b4e65d87750001115e36982e5197600040458775001200140238ceb19da10d40138cf508ae17dc8c18c5e8da70b9465d800101164b3c3ba80270012115c3698e1118c51b4e02b8103011a1c0480f909b22a6430469d467788d24b2a22bc00503ce078c962811901f10b9600082e519750bf617e89b1029a270a17ec151029e26aa172c60508ae45fa049c60508a645fa000c07b1976024c000842f22960bf465b84411872316439a4001996e024c65d81e103ce00049458677004e00bc01682e501b62c9c2f1911c8cef1ce494580010cee124c67780570da6022c24984a118ca040c94887a48cef1ce49458001011619dc6808451166519de33b80530ef6308e081808c8ef71c0480f8e13232d19de31f86768ee7040c6324739a5020002369c4931a0119de2af85570a9e156c94a8c6885cb307c66a4001812632ec36986770002009c017802d005607840f380db0546335463885e309de41aa000c1e103ce000417280fb01a90b9617280011846022c65d81e103ce34c43ef811901b6318c14182a300a6335c046873904210b96000808b021e0b9438192c885cb043c0458cbb0abe07842ab854f0ab6079c83080db05060a8c1088c23230d000665d861f00020114004808b0506033417290610422325a172c2e50ee644e465742e583ce078c02c805301f2318a000c0450086011c04581e103c6036407d877b0e060234000805900ae01540db8d1d18f6335c6768c8f0b9e0b9494b8d0c8ef7022c65d90610ef631e466a85d1044e18a417585e11a591dee3b6808b0b9e308c63d8cd705ca103468686a91a7919de0458cbb03c2079c67f80590ef619dc04687030e0e41843df8c4301b64ad486e4c43811632ec14182a30422333a33bc1e103ce19da3bdc05903c2079c07d877b004e03523bdc0fb03c2079c06a80fb0ef51b4e04986d301f6310c67f80590fbe009c3bdc5f3011607840228ccf01b20a0c3bd4c4381f6022c0f092d100b217cc31f87df01b2009c022828319be1dee108841ba13a106a369c0930da61dec9688c2381164a1260cc28301b52c9e1518ed08ef732ec013802d0c7e07840f3832319bd1b4e049808b197607840f386d30cef009c0168ccf06470a8c06d4093800a0c8c03886770126465c67340938116001419180710cee32ec049877b164e30640148c490c7e315260cc00500a20e4c04591af01192c9e00280510726314c6788d4f00524b823bdc00500122c9c60c877b1a69306621d8c188cef0c8c24b8005064601c404983931846310c6818d3518a633c401486769887022c0498323184632ec30f8393188617cc855928f0bc61892621c09319fe190c6984c23a50e351c21d8d30983310bc22090631a392c9e85d800500123444593843b0ef71dec21c8d46964f34d42208d1d21aa4b423bdc43b086a4ab4692470998ba445466f46d39a2233fc6818d070bde42aa191c07b0726022c96942fd9a06110467e40e398ca32446288cef05fa00a405680e285fb44ec6214269a0ae1b020a9d04b0d81024e045800500e60e4c03d92d2811732ec049815325ce31141348c1f000a01e40a992e704d2307c0028c4500e2022a134c2691a0609c4667426984ee09a466d408ba5ce157c2ab84ad0c3e054c1c7855b188a182c59386d3011609dc1348cdb0bca307c0028019001242dc11a82fd0646194a045c153164e34446458cff1a064ac413885f3199e106c2f28c1f0ef600141c98c490e120024014808b255e06e463a4b27964e09e413b8cf8964f444c68141538bb244cc60c8c1f000a13e460a8153164e01c403c92be82a71a7461184f91832307c60a800500ea2c9c0a9800500ee157c2ab806f0959316e96a8ce698770d641b281ae9847308c27c8c150c0e2c9c35691049847306460f80050012176411a84f9182a308c356835904964412611c4f9182a0e241c7833104962c9e6118b2719cd308e12e826119f1307e0229094983313e462d8c1f183213e41338c3b1845316e62d8ccf25461ab46724c5b84da09a467c86ad1a1130ee3568c3a8127024c65d46e580e2)) (q (ReplayFast.packedGroup 6 0x499e1d9822b02d20c0a920c2d724331a04197520b80d206c2902c3ab18f1480e1e583ee8b5308b42d451e9801a06c28f3c06b20bd4786836924500ea0812366c3d50d99476e9268112a3ab1a0430151cd867249ea8e3c6852377069c19851b382f6420266bc56719ad469e90b91a6a36315dc84651ad80ea44fa8d3c6f3248a129a6d2cda504b237928d2c3bb06860f6a344c1470d11468e01e8302a32f45dc0d85187a30e0d341a18b50a30f296c1a08a38a2ef0b6409d8302a2df0b64182515b814e3662898c68b0db1448e1c282d9223b3b5c80d511783223b5a88acd3d08a5444e32a8e3495ff0f442c48afea20b0e7422946bf87ba1d8c80b86bea1db108425350db880e1222808d01103fd435649291c703fd430e10f8d208d9b0b1485b86cca1771fbc22b46cd81f60b8c36650b7873e32561df8c94a15f1ae413f8396a13b0ecc116866106091bf637e8110a12f06548ad509596f6322c55050938e5e1c440f65069873e3252817cd3d03d940a6116866106113d760c884ce9daf03dc86d4e35845605941844e13a48a4862706c28f060935562c490249a9f056c0b4802483f3151c0fc4d3d8e460f723dbc3bd15e10bde1d9838d05ee0a92366cbc50d9a0b143db8681073e355257fc25100e22bfa3dbc2c5073e35541e790c48d9b2f145cd8cd50d9a34f2367c7b716f51b3636786cd073e0b146a78d559a0232526a7c2d706620cbc6a5c60b1a8f01d470e4d3d858a327a515ca6d031228aa69dc38d06fe0c1269ac15700492fc652d8bf102fe2c02698c2db0ca534b61828307009208ca695c0df022134961cf86c10fda1da48174d2185b2009268ec6610d651a2632a830a8d0f1a2434346fd8dfa1d9a68ccf291da209647734d0b87c2342c0fb4d13877a0eec5804d1185722dea686c0451e99342e02180d69a1307dc1f080432199341e39183de9a070ae43db4d0187762e9a67fc2db072d31d663a830a99fb0e5c81c827f0b9533e6201926699ef01d41284cf5a02a0f5a179c3b305e640a2678c04720d533be00d81b099db0afc59c4cd599aa2ec2675c06b20d933a61698efe99cf02cc1404ce584560aa266fd21d07bd336e2c483d10db1335e0b681f899ab0ce4668c2c5199f0f7c666c7631983405c63846878d0e172a4d5c567135532fe3b483da993f0b4477f47b7873e422c3db87ed06ea1da41ee4c978dc63cf264ad21d07b9324e1e683969923011471a4c2b876a30aa647c1890aea07fa646c4b90f8e1b02645d0410fde49a2644c3431e1d31ee1a683de98f3405c3604c75871a0ab2638c39f0d8131a632a86be98cb19f434185ca851702f41454c6385ae3832630c3b507c1317e2bf84a898bb1dd49054c5b84ba44c211ec057047931661cf927a98ab09ac8d64c538bae3b5a588c4331621249e331892698a3179c2074c4f8ada40c2626c5cd256503a62ea80e898970f3c9204c49874a3462623c575250502260158088988b0ed49024c43874647a2620c0472201077e02e82408273077c09c4c3f837643b261ec3a724f924962bb89248f870f0c3e1440d80ee4ada01bc037081930e603491ba8d870ea43614c2f876e4752615c56723c11dde0258776984f01dc8b74c1d84be45da60cc3c921f91d061d881f485cb179c172446788ce1d023edc0790fb530461e49270965312d42c944f589ea49f2593c3db0e4649f24d5c3e103ee02bc0ae492785ae05b46aa4925878a1b1a475c3ab0e22405c0f692030c19203e0a687df875607b23e1c57323b51e9e2bd83cf0da91e962bb9013201e07fc18a86c68ef715bc2c84775819e48fa3b9c7a90b211d661e682d7032e0d5c39cc68106611cd62b685908e13069c8d1470586820f7a003c0ad0062001a374c57502fe07fa369c5870d4f03cc80d46798b2219de38f86c68c0716241e886d48bef065c1e6832c8b530ecc8f383048abf1cac2adc7ed0d8113de33f86d088bf15c437f820088af0eac0f74453817607ba20cd047175508361e8820c872700b42e887c28647015c70942e5809613da113c45b0e8106d6034813b039606c2074c2eb044d038e2f192d6800b01dc28881b480030b94000806d06a223ac65d4001800230541a880e906a210641c980e31976203c1918005193e01ac4ec8f5d193510660718cb687270b9423580e906a3002401d800481d34b043ef855f0aae045425240e38002038c2378c1481c732ec2ec81d3197617643b58cbb0116155c1c4838f0ab6038c172806922fe180c35886d9065e1464074432382461f7a172c00118290a8e01c85d70449038e0458001197600148a582a3007619dc07142a3997617643d3862481d3078c5678b3b166e325459740e3985630bc6138c1d08623842000ccbb0002038c21785d90ed60b949628cbb08ae038c172800108be4b1a071c4571976000404581e503c2079c071845f064603a4200912308a612542498927004a014403b83510fbe036c07d8283054616a21a8c389124a24a41c78393011a1c0c380901f0e160d448a98c4718be322467b84190d5a0cb45d043518abe155c2a7855b18aa33d463491a71925038e07180e986a232ba071c45701c61e9c0008cbb0bb21892071c0e3000232ec88b840108ae448c64f808b00a201cc2fb8c1f01d117de00b86050802176433c40e98bee03a43208d211a9600bc94840e983c2) (ReplayFast.packedGroup 6 0x4bfc65f531786ba0fb298ac5ad0c754c4e0c090c8a6230b741984df182a237c2898c3cf22614c3e30285caa61b0df4198530ba02a323a984c6dd0da94c1e1e786810dba498a367c6cf0e494bfe1d592fea1930f0c33690c90f850f5e1de83d6a60b0ef41ee5303854a1794980c03f04694bfe388901703da0ba430652fd874605440f652fb8ec64be61dd83daa5ef00f40b752f58abe1b32647c3c1191d39661758e588ea306242ba831b0ea207fa3a6c74d0e614bce9798bc90696296a979c345067a295a978c7eb0e52310a977c00d002a027a976c01d001e0352944d2891e0d4bae022804306054ba60828d86a5cf05346b051e9a5be47a406b52e5895a108426452e3801205c2970c30700920c1296fc0130012035a963c577078a07fa3d2c3c50f494a661e29298a3430ed40b091a1247d1d7e1a1921e891312243af908aa30f461c5f392c714c14b761a28e8098f31b2463c87f2a5b716bc79e51fb8caa47ea96cc5df0bb60c2296bc7e121152c6e0c0817d1635191637d864488ef11dc76752d58ea20c6295ac3030bd208ca365c66d0d954abe0d1819d004933fe35b8cfe9b07010c022830899ab36446c282591b05009e95a8cd5004d188e9578a4c816702cc31152c59c5601a488c52b586c6009a88ec58720664472674c39b07b930e639886cf86a60712013c02716f60af461c86cf176130e661c86dd19d130e695a8ce918721b8c1e483b5258a0faa8e3c3cd238d4b4e2b9866d0f86132c0c08502a34317a48d083029873009c5bd8ce90dc62bc45e283a925a60b5c1e390d518714b4e0138b7b0752404429492d318f21cba969caf1178a29348d88ba6a1ab15dc1e29013201e4352919c3cf246517a618185e9060d4b462d78efaa59f199c28c52cd879a0cba891c58722454b261da8169061201140f852c7868a2d6a649c2d7192533a601392c71a2203ec6744d119a222ec2143c305072e088413d8286a58f02a4962c0fb004e0b320e0c73106a60702960c40709ba150c2404f9b9f2a3e6c31e8f96a57f0efc1ee52bb8dba475295cc0df25514ade36e9246a56b009c84a52b38dc63bfa958d02d0c1946ee16b91baa55f020459c52ab8792406a94bc3c9252d4aa694084a6a547161c812529781be1f7294ac26f1ef9366e6d48d9b04de36aa948c23b1b123b841328f06a51f162481952138e460f6a7abc4c91e613d260ca91809b3b36747ab92131b7136766ce826504e23d22945c39d029a07b2944c2591dc14a0e14c830299db33b45d84d9d9b3a09646d34ecd8022008c0b84d3187920fba67dc60b0c7530ce06480b48d9b0eac229467b84e609dc12e8f84804f1b34013867b07962ec2399ced723011a4632a83048847108c253467b8d9a2ec41b18027078e1ccc34883c919d602a49418cfa89a3134433d865f1a611cce01383c716722e9c34882c301523bc476f831304c63bf434a8ef88d23009c1e483c70d221bcc90b924f248a41b403a8c328d23009c1e38ba7004e0f241e38b3907ca0e141d98bc51dde3b3478792890622098c1308f4715e21ccc79b8d990d22072c18352899dde0c4c7874dd588663752943c2d70659009e366802717614a160348067040949fe2c39269a10201bc80d402786c6009a905c3b302d203440f851e1813e446401e81f0a3471f8480787c28413078c1048204a23300ec04f50c59dae081283bcc21184a09d461a4d058a8e152c2564cfba0da01d459c8ba7149a2bc4040834502fa35da610cc2119f609e46824e2f84de314a6d2c069035530e63f086c08dcb10842bf84a28cfb0e3415240278d9a009c1d983eb176108e601d80a0830736946d74027804e0d8c93f4027987249fc013823916720ecc1f782d7076642740c183310c1e19f434a8e1d00d6168c85792dd1829060e16b821b076603ec03a90791c3a1b940c18e2f21ca08ac147829b223232f41cb41838b760b5c1d98193030643941158299051e009488c907683070ecc0e5830304560a641478183004a41de1cb855d01691b9603a90790dca41dc1cb8ca5197209bc64c829b197930e60138239167203ec16b926903c60b5c1d981970346468c83c90e5051e0e5c60b8ca504f232e2619d13f202108e60139217249e08e459c90c519d6482c5268ba701020d146c44239a3c2009e93f8027250a2ce41d983ef05ae0cbc342832d07661a543478239060e30e46195285804e4a1459c8ecd974e03ec5268af101020d140be8e811b1243c47665285804e4a1493f47338aee0f1475981ff06261ccc3fc8924a50b491c941c6dd241714a4808cba717822f145788e358aea0f143e181892021106e20d826d04c23b1a20dcd8504aa360a11dc23b04c609846c8423b9dd209e46c24027a4fe078c01383b307de08e61d982d7215e0cbc84e868f060a086449c8c64804f49fc0138b39174e30445e08939126a491c36e8bc50cda08e4786868f1c6a445a11cc939126a445c71a82390d421a3c1318f3484733b8411592831c69009e14182e301f6293459c8ba701020d146c48ee1014e38ac11d8239085e468c03482d9013e482c013822b00823b2c78084210bae08a420d8f02a5073b1c13786a11dd149fe07d82d0a3470ecc03491a3013d49f60cb92690bed445e2c39081222e406a93dc26f1d8d49a6198860f1c3a01c41024e2f876638bc8d1c22b2345)))) (q (q (q (ReplayFast.packedGroup 6 0x3dec7d886751f5d3be61c2837b06093b7e00d800d01ad339e10c92f29843339c6104d158aaa15742514cd7876a335a649cd871df2099476f4b2783c6324a1d3c3a7164d339e83b827304ee345233dc67b19cd4bce10e82a6a57f0e7c95f52eb80b22c426c1cd8321994ba654882b915354b5661e872b0fda422a952cf051e5209e46c75289a0c6103c37585e7061148262ed85df0609480e6d484108d7f0efc35f4dab878e1bca677c04d19dd13d61d382b309e919e62b786789b530ed40b4804703e119ee33d8dab04be09d46d44dab8cf636ac12d8dc4a36f0ed48618307060a08646a75103873e4a3284ac17b1b35424e56f8c3d14ed414e2f291b69efb16b495241fd8ae20a340fe4f6393ea3d7e64789fc9eb74bac06a4f4f9b3e040c0838d8e9b4301c46d04e1fa5123b2a709c00b001203e26ffc58519b60f4428b908099fb0ecc67e4d35808634d26d0c5851c26174c1e786d899e3178c6784d59807a34d4052404f82ca013a07fc10301fe3562080cda1020237fc07e8d8e820304040828d589b6301b46d3c03f01451cb639681fe9b43388c6f6810b1ab9367e70f92e91ded366e2b8828d03fd0cd635a82d7066934866908da11b3e09641388d9a9b43348413c82631b35367e6cf82651e9534866908da104aa09b46cd4da19f0a095c6e24d219ebe3d3c1308da099ff05940ab8ed699df0ecc023804b18e9339e6738f791efa09e46d34ce799ce36e41318db099cf09941308f96958f10b42dc84d685b30b640ab814495272a4c5634c9f876a07845f8d0391a420e5a590d02d07bd2b1e5b98b31056a27da549ca93158d1afe1cf86be963f0ed40f085bf19ce33fa58dd08b11550dbe2b883bd06dd2b2e1a6834313bd2b1e4f482b313b52a4e15c82bf16411bf637e83de930315b427f47f7802633ba3f7c567185d1d4607992728e9b005400481768ca30f343694645877e0ef458f43ed81e61c5a186c37b0da907065cd81c1061a1a9c1e583ed1672191419e8ba68c8b161436a866724b21d421f6d265038307045cd42e18c8a1fda0e0c1c10762063c17083ed13fd0b860e083b105c22ce45bd82230b5e3dd21f6c0cf058e07c48298387054a0aac024920883832e6c5e2865123fe070451183ed15620b54547833d05e24c4c563851f1595070632891ff0e9a0fb418686a7163607023a6c65107da0c3435391ff16a22b641d18a390296424c8d84651861a1a9c1f682c70ca22ce45d38b7b067a1d32328cb1b178a2a8459c81c195e229340e08ba687db2e6c4c0833907da46f405483af05622a8459c87ef16f50fb64c08339078e0c345f883ed075e19441a58a93147d2fc6163865106962932328c651151d2a4e11182b71eb526064c0835d015119461d18b2b1472052c32881ec930326041ad8f0e93030c341638bf1151e26045494bf1949a0c3416383a3029607b439587ed20822dea3f7c22320821fa43a482ed81860a220e0c2d502960bb43f7825703811d3611183671ec50bb616a83a3029646c43a682ec8fdf0f140be87ee9303088c1ae8f62839b07340d946a78b0e0f2435347efa5aa46c2328c7ef20810c364ff818f81f6063c64f42e194b208bc0f8418f831e0f2c32885850daa26041b3818f05c2496418683251d252c6e9798b4514720cfc5a8475197362bc45d3875117810c961928bf09457159c0fb4981831e42541d892028b474c842d185ca864b2c6c51542e1a12a0b840d98ced1dfd0b8617082b1031e037431883d10b1242540f086b501f60c94167871721020edc881903913023b5c998c0d1265b057c0f84981a65a2602192c18f07a2162484a86b5064a49a4840910323ab0f448ea92590361440e1db81e1028204ec88181f0864b0b8407d82ce85c3063c84a83b11a620d8c0e6c603076234c41e8858921020c94934871701ba078435a82e1072e02cc88181f124b2073284ad09519da4cc477f4dfb9bf6361c07e8e1e8b47168c00f80f8a66303ec84a82d0a4c7087c0108017035a0cda84ac18f0796425434f926287e7161424983f289f313e41565095831e42541d7920285c305041704651a4ca063a170c65105c14c5e0bd82028ea30b541e08750a58b0b34054528584462d6a906d06d19d601d40ec51b38b0e46ca0c7c18f004e2e6a0c7c0fb031e327e6768c9e8c470f24906418fa5b60ebc0c791bd06ce3c3c5d3833d1671063e0c792db075e03ec94286231b3247ac8f08ba700d22934749817d15e14a161d780fb0c464a120c7d2db075e4b148f5818ea58b0f2407d86231b324b1498b8e04a50b0f246cc928523c14c7e1e48e2a8d970f0c365531781762a8291ac14b263d3d8e7e792351ec507061e1857702fa07040ff512f878e4c5a11fc213225e08fa997cb9b06762e9a996c39f23ed3d2676b8f4900494cae0a784e0a5cb0f041e28bf483670ec40d94c5f8afe4b9462f53298016006c0ba53278a4e1322683c3491a0e310a992d01525f14c8e0e89080a643007400b80f886370cfc18d52f58b0a172c34386390db145561d592f4a22b48143b150118a8e4552329c4550141135626a8652821b37f4782810d1de10bc632d814f05e11b2e2b986ca831f2a84808931b0a3e2ef20c5c39d2229000e0c7800303154c7e0a78ac6a63b0e94360531ba5fa1fbc9144cbf875632fa98cc3492426310a65fc7f30ff6) (ReplayFast.packedGroup 6 0x1c8e39181eca7430b5c1aa8306a73f0e7c8d2432d85ae0d541e3832ca73b0f2491c539788023c9c9cb84331e6d4e6e8268594a73322440618906a72720cc44d817f10e14dfe6cc82571ddd228641388a0a32b0e947aec56f1f613c8e20d93509deb1eac80b92289de70f3c7ae4ee38ada3ec268ac4b70b2533e62b7922a933709544cd4b4383c215945a14caf817a3802654c82711212a2e82f9098937b0f248ca499b862623822fdc8271119018e2fd806292af05f40c088ca8e5b15c41e0872c81231a8c2e085b312ae02443128f3892af17042d983ff0c4a3c5c203892a812310bc32c86af0d561a5c2e085b30c4a16ec20080191e423cec7998f090122387477548f7904e26f4545853510ce22442b28b430b8216ec2008403080a15e42b0863b1a2923be2bc8cf890cf100447748278802209c43388ef91de255c47b8caf086232d24abc401196210cc9cb8cb891ef16649c98cb491df0ffc6558f1b19521662433c827085e16ec200801907fe4dfc9cb88ef1e223c5421d8d8b10ce16543d58711202e1f7c30688f703ae07447808e83187e387477148f780320044052486791de0ffc2008f11104e4dfc9cb8f150876362c789842f003200444338957024e3bcc05283ff03ae3c0413a88f690cf23bc1ff84011e22209c9cb8f150876362c0f482e32636266c77a88671c893bd6011801103aa05ba433c14b0a66219a477c82711de10cc9cb85c10b66189479948ef904e10bc200937f1e3a4e5c78f8f2708823634200801900221abc3518f031e46028c0529125024e14cc7238ef509b609d44775397885e16ec2d9861aa72b10041ff93951e2210dc78a5395886210f478f539388020ffc78d84311e4d37562208dd4a72342ec3ef538f8f5616529c5c91b115e1b74647925912653b3690d9206904f209c9c5938f26fe24ac0f493912726392429d8ecca727266c0a6853b10cd4e469c5938f104e266c98d8957098624aa9c7d37f196b2a2c6598cb50b323cc2413c92b0a56209a9c6c3ad05ae0d544754827a716209c9bf892b0b8216cc26186251e554e2e9c0937f0b2916662ce859920654e1e20084030b0e4e1a9c4c7250f26137a9c3c0f309494e161d683f09047208c2c85383877e0f6a9bfc5c10b6618949bf9382904f45544134957904e009c4ab538387fe3c5a9c0d2050f55208e2b685710ad612bc20084031196129407984bf10454dfe23f831e932315c42b788c307da264285dc72b0fda481a5a1c6b50af640ca545c59f19922a2a0a9c1530b292a2e2cf85970b36332c819431fa176481a18ec31f06392a0e0a7814b151528c65a18a83029a28c26dcc053020a110c0464db39b7236ca9bec3b113551f8e09b87e2a62b187c98a8624a6f70eac81a9206a6f3113c8314b23964632f29bbc1d701493a760348e9c88ab11540938db0a6eb017c89c511f993a098c6524d4980b244e269bc36b0d8134ce02c802b037e023a693d2ef02e90246032809099f71ae435a8cfa96471ae45914d1f8092447a616c127014d30a668f8c2d086630a268dccb10876305a618cd1b186210ec699460f8aaa157425645139a6e349c2188d488a1f1bcc28787da8657144c35b86b50c1e0cac3465373886600da987c6b90d6e10049874045808a0a6408b90cca6e300a4085808c9a3f10ec2208d1e9a47348c21b843d1a3d348e69984331a4530d669b8d27086a30d29b7c5ff04a6077c81082a29b4f01ac6d3536d8b36141a9b5c5cf086643729b4c3b103e1018e03184fd083d4d9e66a827104ca3b1a9b2c3bd0ae2421a9b1c57104d14d863b3935f8f16164295bc3d1256d4d760a687df26b7413439a530987964c229acc57d079242029abc42f0825237e46f88e3067623729aac067014144d6014825d2269169e01685a6a6a7015c12e808c9a1b0a64686469d8d2a1a7478751e7861e479a9a8cecb1dc2095c6c44229807208a29a7c3d121014d3690287f2a05f0e7c817534b8e221f7a9a4c75b069d1c7e2b885930e3e24929a3c3af05994d169a28da31b8e09546d65345a68a09b41308f50a68b3d8412b8f868cef15bc33b534380d638729a0cfcf1eea09547c9533f824e02a2971c01525c54cf61d68ef907dd44f62b684e1227a163a99dc3c706ba0faa99cc17d0782366a339c7df0ce607fa99bcc430ce61ba2989c2d5262533a615d8ce8a3f30b5c1ab91f8a66b0e7c15d921d19d14cce32386fb0f5d490615d83d8a45b48a432d922c9f4301c483c4203878a080a6dccdb9088210ec7d05191849641b42d691909ebb0d64920439384e20e4a698c3b11a61249e0ac8f5c89ab0ed449340e9806a03a216fc2df09a947262bb91c8a4d715dc9354e0f80de383a2edc0f3026116a62ed85a88eaf15bc3ab8590a5e714446ae51f5877e0eec5d45077860a408c1814fc78ade15c456d4fb182a616427d7c16504560c0a027c22b009d3ea6009800901b53e8e2b785710ada2c727b1d01120553d3e1de86e893df422c4f74dfb9ec627326f6cb9f176638d45d744a98aaa15742544d5d80ee10b2396c72d0b2503fe6fd80ff1aba04246f64d9f9b3e3d3c6ae810f1c453e566df84331b8136e67d184351f5136d67e184351f8d33be677841099031b0480b83bf190136ce6dc8db3086636d27bdc5ad08591fe68fa87f88cef19dc2c94db785722df233acf951b6e)) (q (ReplayFast.packedGroup 6 0x40943468367083616ec2e2868d08020ffc43d8f251e323bb4786806504aa2c4479a846d8d563d1a20dcecb1db63b1c44b8263083611b4769487b8032004444b887b1c3e4d44236c46d014521ee4cd85bb0b6609bc20d8e551dd1209e14688c3095e23dc49c88a10ade209a386c367051a00442d98233023e230c25788f7127216ec43d870d0a76186a386c01900221c34872487b91ae3f1c92a4827904e4e2a431c4a50802007c6828d0a90b315bc2b689a6823f218c08f83e90032008c008801f049a230c09385b304661704313934511b50a3647b828c823f230c43181250032008c008801f049a0d9c08f8859094a1004682904890b317042d98627002208cc9a0885890c7230c26188c3095e23dc49c8863120e264492a4863918612bc47b89390d4e218c3f487eb0df61e2c2c985711156229c30b82b70c91218e46188f70d4e24e42d985bb0c36004411984af163615c443188d3119621ea469c5bb00322a2a43dc6c1240e0ea443d48cb8762382a461c5c10b6618a479588f7096a24e245dc011003e046406b48b58b8216cc3168b2308020ffc69c8cdd1a52354c35586af0d46353468b8d5105ce38ba153c395054d226e21b84431b95225e47d88f30cda2382448c8f7127122361e6908090e33de412c8f96907f22d48468940906733d47a74823875a381a2f6d39b18850ad615a82231c1116666e988bb1bb5129641184a5051914de23f8e00894b20fc25788230802008c00c840307fe2d0c2bd8599104e21c425981dd1122129429b852b0a42037c4198897272606b444d8c471d0615d426585ed0e5d1666411857b0d6a008c00c81e307a242042cc888c917f0ef467448bb88663792446c53923a921de4ab81c490c7495446b4859904e21da426c2c7109920fe65a883e90a71a7c1f7484d875e478a41fc93903fa208a41cd3330b29208e2dd85c10c750a9e59182a6903730a461a480b8ade15c4469470587620faa146c93903fb008c00c85fb03fa16241e8828d0dba4ed2146c1fd0bf60a3494783d10b12008c00c908123aa209c4468567012225ea146c28d10461bfe66087aa851b07f42938589051a1014200867f0a324edc2c5801107da3da42648fe2851b12bc9c3881a83fb17ec0118019051a1c140fe81ab191220e440586ff10b1202e41c85711016404c3b0891712360cfc4b0839925f120e641c88bb116a22fc465833f073215b49b092f88dff214c426886306760e649928c8e83fb07f4932454f9e9e405494641fd8bf6008c00c81fd035a1a042dd86af1c3a0cca0fec40508021a042c085190e0a17ec28f86ab0d5e149c14686ff107e1ad41e7858b0022008c0ba88c302f607f425785950f521eac80990170ad2153c0f893ab064e048c0928b1b0cf6400c47248c388020ffc81983e113b232a22a7c5c1003e153c2b4839727560a0241fc4050802160428c817b0d6a162c2e085b308060e042868569076e18940fe84af0b2a1ea43d59013202e2c6c801897483fb100420184a5107e037c0fe88c2907f4e5420083ff1e263c742198f288e0b17ec146870512ca20fc9df49658b7600641e7868106b2387483a483f8bf61bfc200802300320ffc0d58c8912ae16143558965107e3a1474184331d112596200840307fe130c23884a5022a37d4741847f1d0d20fe4b2933911851c162fd828d004600644b683590356322438280190bf6008c0d58c8912ae00642fd802303563a4a382c8591072214c41f886305824c2c3824c89880210149e1496d8bf60a344b683cf277e32244b053c38b0219fc28c4c89a77a322445d53bf90b24ef441c4961917e4ce44b0496da4b200642fd8023035a1ce44238957004600640d68e9292af255c4b6817f1175202e846880b077a25829c5d25510f50a3600c85fb00461b741e59259035a4c1c14688391176255c749428d8dba4c1c1e592590bf64e2c14683c112354e2e431885321470624749428d8ae21b741e59259051a202e84686e912d91bfe9df86dd2146202c2b886ff27154efe85193bf1245428e25790a2a77f202c9ccc39f26c54e5e1ce93649017162c40588bf073e3ec42b688cb264e428a405c5fb0046006436e83cb24b206b4405883900224c1c45d8957013e229c0408d80a7170f2c932938a9047208c2ca532387fe4e5c78d45fba64614ec29485c10b7616cc200801107fe007c31293bf0bf61b748ff861b058e036c7008f211e2e3ccc21993988bf7209c2fd889b27830e7c77153bf8b8216cc312932307da14ec2998529249625d41cf93bd1dc6232a9dec57127771bdc638497587fe25d44bd84071e2d492e1e5924a9103209c44053238a76162c99184c92147161420080190806007c85153238a761c5c9dc8497276e206c2c283d126463f8e7f1892aa773037434b8cda903712fc25d881a9fc710041ff8fe31bba10cc6e6c43b1b994ede355869b0c05492e36e924a9fc710041ff8fd11baa3f8a9dad1d521014d3e8ea934ea767420c1ed53b1a25a1eaa947c1e3251d4ebe1e89258a51f1ad49474f95810e07226dacf951b6a37129d6c65b1c9d4eae0118011076e033c3f7817503e13b6632d8ed8a75305f471c4e0786aa381a9d0c3ad27413efe1e892708e730b5c1e787389f2b3e5421d84411f7d4e9e7818d8908763c1a9d2c4351b214e8e6c48f01086a3c0a816d02d2451) (ReplayFast.packedGroup 6 0x3e02497cea706263a82495c25d22a5248e05780430021246e80d891786f607da3d3c6810f4d241e0298c2291f7187c30485c8820b3cbc71281051b2d23de1cf82c12609001e3f087eb20261ca410087df000e115a3e0c4cb0ada14021c8c39107062c8c1818664811f023c3e08c4c91e7182c18e824a8023004480e48ef80224df2472c011236d23860088cfc91b7004486148d7802233fa469c01117e1230e0088c9e9177004469a48b580223562457c0111a9d22ae00892ae914f00447a448a18022425a44bc01125e91cce00887329123004486248818022445a43bc011224521b60088ed68d0f00443434863802226aa421c01118c920b6008925c82bb00440ae480b80224892307c01118b9174e0088e0e8b97004486345c98022172a012c0110049090e2fa80570ba209b401685c90486174c047833f1c5a46a22e9c5d1220d17262fa85d104da42b2289c057235e169a27bc58109ed143e08290aa872b0d6483a439389de073c502432b8b92218c195911f19960e2c1c886970d460cbc64e8ca516460e441c18305165e2c8c1898ce31aae0b9c596432b872a1724287838b07220cac03590b10ba6183c0e89054865717241c985131996218c28786a3164620b4309884306564394405484396460e441c1830303b2321c52a8c17037231ba405cb231016343c66c8d3f1a8631f44368c4c9017202c59190dd0f7a1eec830909b1a92306c612875518250e4e66585c916460e0c1c891470726206e35183048727332c2e4886307261a8c2878613164643946588c991956210c62943938a1e0e2c1c8804b09de10542d6839320e6005409d905f0d2e0cc21c9cb23036e32c464c8393182d144e2e488630a1e184c40d8d1b07160e4403585d303a2451461685129037206c0358ccb0b92218c287861310ee167c29c91490a2521de1c185c907160fac66586b50dc5206e66585c910c6143c3098b2307060e44610887710350e5666585c910c6143c309838307161ad41f5839518421b8c59183910706172466586a3060a218c2cf85390a4614b46188a3716c22d7c6248b4090f7132c91648778d460c1443b9163105921de4318d1b16810e561c585c907060fac665806b0d6a1b8c29c80a500760e5465e487180821042287c39107161844979850e8ba7174c198906c81cf041c073486da0ca1d52433c33b25f1210e4218ca490c7332c3558cb8908f00f4034813b0362146c0ba484385ce330a416cb23105a334c67082e918e520b664182e705d631da2d3c0570b4d209e090910c90172c8c2e885cd19c1144e69185128ff30a0c2d745fb8b6a18921cacb23072a0e0c5ba45c98d5e332a11cc1230471171601e8069039602822e0c3490a9d16ee16284bf210d0dfe1c6837f06050a2611182888b67004406591608b473a046c481b91c8513c65418a30894b003487744039e2e136c79c428d99260a346c8825d1dd10a3613b825f1b09008e1a382b307bd004647b8939002217ec01141fd857e0f7a011c023125614ec008411f8732489a011c8f7023d007e3c987868023004449c8cb5002224e4252801e8023008c00889228047100401181fd105a21b4201828d0f6a1da41ef834d11f5100e15f88fa88031bfc3bd428d894a1004201828c88371dec8418018851b16442ca856b095e128a048c39906920f6a011c091127207f4011811f80221b8c991409190ce008e448892b094a100401184c32195008e0fe858b110230bc2e085b30c5a004464b401f895e23ba00cc39d27050046440811f0032004416385c10b66033c31283671d35006604888af003223dc49c8091051a202c2c987a920261004201893d108e0f1493586e90afe24ca00cc11f002212942578401219630bc4404011812223dc49c84b5051a202c25285c10b7616cc20084030b8a168c2538c5f0992164c21787ab202e4c7448b8363003e02440118019035a17042d98625003e16ec20080190022027c70e8f211d163bac7848d9304c2467a048c8810792078c2e485c10b66008c00886251e7a32f488e8567012224ba00fc88111ee24e40fe88f7094a17042dd85b30802171400f85a30412129a00fc8f706ce1294200801f2196082629d84c8803f047c2e085b30c4a23dc49c8c11079212d400f83af0032004481583e1209208d4104819703964d1420d4237878e08da126c35520e9007e01180190022007c12644ad82fa1cb2202c56f1a29047e08f8826846f0d54870411f880a0b342e085b30c4e08dc08f88c300460064008801f024e049411988db049a4da49a2836302e9101647b82370762047c46184a50802008c00c80110806101499d84f109921a9c0d587f9095a22ec9b481750a7a0d8c8a085188ff315fc29e44f18762230c27884c310c513c611b83b1023e230c01180190022007c45d936902ea0d8c1f583c9253d08de1d881e1116a159c81988711d3e30ac46190491176049400885b3046e051c47b89390ad6047c46184af00460064353857f0fca164c3d487ad20260d4c278884326761fe2421d255108521c62b383b1003e342a42cc18304ae09c47c8483fa6fe3b723fcc83f12ae21dc74782e71cf51c3683f870d04ce09ac1298f848e1b21c412a92948837216447d88f311c20ffe3fc87c2823f1c3414680110b6608cc08f88c3182216ec01180190022171400f8587049a))) (q (q (ReplayFast.packedGroup 6 0x123427a834d11b113d642082b31075123635f92bf0caa1d8c4b0830881b7005c29c8869069a23e200bc87d002e0f5404f8365073a086427a8c1b091a268c467857501b6153c0bd89aa81b70f5404f836501b5153e10c83d5013e0d941ce821b250e3be432a86c289eb0f5404f836523da036e1ea809f043212345a18970802f0f5404f887d0b7a171c00b868d06b22cbc1d984f5121e030c06d44f587aa027c43e82190919036e59783b3001e007406d8dfc891b0efc1ce8802802f0f5404f848d10fa005c1d983d5013e153c43484f51345153e1df868889eb25c40c086cf043e08640a3814d0616198c4ce401787aa027c0108017091a06c443e839d100e13d460d854f10d2243c47c8723119d153e1ed8761201e1f0c427854f116d1c8e159883289eb15f41ea809f10fa42048fa837b0d12243c27a88f88d130e7410f82190d861a24391480787aa027c246887d12d6242c47883bb09e9200e36191fb0e45123610d8359091a0cca0b3c16706050dce07987e485e32d041b982f08fff0b5417846c3a5620f6a19ec1e3067918b61ce92132515136e0bd850088071a7c301433d8d6a0f4481c40d5867a035442f433d901a200c4a543118ae206ae1d48fb081f306ac1b180a901f20dec0d5821f04320d8c182821b0d421c3446c42ef85de0c444978ea486230c5c1888f7885df3e741888ea6835723f41d484030356245446c82d504460cf417786c2880703e41e38918835723f448a80f90796196c49d892d01f20f1c48c908b0fc2403c3e1851f126103e607c85c30b6a189c65e410186c60faa07fd04d08ad03e6000903901f2170c2da80ff0202189c77d41018b8616d410d82530c4e3baa07fc2190b8616d43138ed481f323541d892d510e503564248151105d02e604f86e1017248ec29a80d50a7216d42e382190a5a199407c88491082217c58d883a81f30084007816f0b6a171c33280f901fe16d40078017085e021c0528415020103e62da85c70cca23b446e8a83275902e606a809f0a7216d400780170042171c07c83b102de14b429a8665014203fc20a81010172020c26d40b9801e0074069802102de21243ff882f017237c442f40f98a72003c010852d035605d490a40d581f2484406a40f9813e0ebc07c85c30b6a087410c92ed05cf189415641ab804214e4007816f013e1b848f585b5002e171c10c852d0a4614d433280ff03621054050935902020b9c04f86e10a7220543ff8817100d03e604f83af0b8616d41638c24813f14e404f852d10aa250c2da800f0042171c332817501f225da04fc5390b8616d400780210b8e08640d58565013e14b4332817507c20edc3168e4d1daa0bac79c409f8356027c29c8815242214b42e185b5001e00842e3866502ea252c835862d080639320d5c5390b6a003c01085c702de14b43328883122a06ac0a788038296224a0d5c0170042393c32d8c210db61e9c61c81ab12ce4ea446244db902a200c40e814b2759123610d80170042087c0d692cd03610b9e0418f451091040610c8d8b1ac2438c6ca84db129503fe007802102ea16d42e3866510b6251c4c380f9829e4eb204fc09f01f614e410d800f002e008410c852d0a6a1aac0ba80a11852238c46e88e710760d240418b74813f03ec04f80d58af2159429181e10a72003c01085c70a5a05d43dc84d707c20e0c1db8ee50ac1027e04f852d0a7230e4010800f02de220c07c880d1ca5027e04f80fb01aa008429c800f02de16f42da80170b8e14b429185350cca220c21680a1082a03e440682e71c9e196c4a340f992ee30844a540d58a7203ec0078017003a03fc29a80a101aa03e408040ff8a7215ec29685b50b8e1ad4010800f01f6170c10e801704320074260862501aa028499080ff059e0ab41bd838124b21b5c26b848d0b361582441c5391106217a04fc5bd0b6a027c29a861a9873005c010857d269d027e07d8539001e005c04f821b043230a261ad31d128530c6388910498534d9c66a8ee904ae3b4a40fc33b103d30963128ce6984724fc414c34111b9207e90292fa902f207c4019337078a0f0441487a7102d3086449893d13390c6e336831a98370ef41df88ce982f086c10f83cd034e1a1419b4c13877e2d065a092289107212498d882e901b05340a788828c7315d40bf863885cf0864609814f05ce020c40642e79ad2359c6b184331ada1ac43528d6505ce35c2609c8151106020c9734bf197e2304c735843f1cc9304e21a84391ccd2fc66b48d67086235aa5bad0e30d5236224aec33d068e25720cdc19b22512d0e1dd937a96831fb43b48090965f003c010821f04320c14181866302e12c6e1118ed890f302f405d8878817320bc05c884086370b5418d4a8b817a02ec54a4a3780de01dc8a64a318ae23ec2502ca051afa3ab40df8e3a940b28146b581bd1cbd28160dd81b91b852766009800901a91b3e36787de935741bc0ff4991802600244c849a782fe366a4cdc0f3230126462be88a101de081a389c713022125b61d88565237e25b41f0497b8b0e25d680d926910c5006e00d801511c925b69ac8923183125962b786f724511b562bd86df07961b52391c39d0e4600624b0c1472695255e809900292831604368493d877e24e61cc9318926715f487e8011210118e61de8637987207fa2e4c6390c6e1722188c3150622) (ReplayFast.packedGroup 6 0x19c08d84651c61001e0198f250112365c0038f19044e047479a40e78c863cba055c493012718fc79f4007800e024c7974007800e38940198f250c82128479f4093800e3894019808d892a3c92003c0331e4a02246cb806d011a380c01d800701f6041c7148f2e800f02246cb808d1c0600ec02e80331e4a01b412980931e5e190c79a823d03be0a8c39b870b01ce02ac79d8f47000e176435088fb05be009211ecf2f0c823cfa049c0891b2e0234701803b00ba00cc79282530926048c79f85f922a61cfc83082a30506035c05587d2811b01740198f2504a63d9c39b901f08fe454c046408980663c9401680891e3208f421f8f2f092a024c712423d823a3cd40448f19005a015c0198f2504a6024c71284951e5e043c4178c671e7e077e141912b1e75024e0818092823b00cc79280a38c7e190c046c0a31e7d022602b80331e4a094c0448f35011a454c60e8f3f09423892046c73f203e4184046917b085e380c8a58f3a811300cc792844d0bba181402b8253023a389424a84a11e5e3cfc08791530e861ddc97987071ca20224748411d80663c942268605005a4bcc748823d0d623c32049c0331e4a094c08e82a31e760a0c0ef8f352256024c79f8f2f087e1af20efc05704a61104191901f0119024e01980931e49047602b87370e76407c3839153120e3cfc21f80a389263cba032c4931e7d00ce051811d085e00cc6cb802d087210d47978f1922ba17742318e031ca204243588d971e1a06fc3b58c5b1e7d00ce08e80a30bfe019412987f91e3200e42188f2f006643ac78681df0e7e4184884883483bf454c0ef8f3f092e38923fcc46701451b9e24b8f3e844b1fe479d40a39e6a1b9c79a85ff04a610bc21d84370866365c7978f190066089402080a322f6019c39b8e25203e077a112cf351c061b9c217843b0866365c78c80330076028c4ec92df2312159c1db84ef07c1023601685d10e021cdc04682bd04491b9e2e882530dcd04761298e10806717fc1298123023a380c71282850066077c9b7873f1e32418423382111e6920d63528f42905f043c35ec5a7216a1af2414c2791b2d207e786826f1db6207683e8f3a902f18f479f4815868a3e52406c207040a151c48b480789de33c2401c00d001206c23fec137062a06ec0c647a7807e450a39cc3a90576337a35bc27922f90e4635b83908b830e642e04723875a4e72367c43d1ba9106e20d88de8d87015c89a46bf867e4c4a35ec05712551a2601e8e9c8037003400d424d878e0932332c3590e71175e21b93748453175c11442038aee080a2efc6db0f4d0e0e2ef9300854f0e0c15345fb964633722fbc7f723d116a68338cee8af70f3c44b42f396460bca2afcb23219d156e615920289eb17642d44457843e21da0bbc3cb0dba496207cd3b30b2100861de8b30800f03e427a8006802f12dc396400781f2087410c82b102ee339c80583b7000e0ac467383b70432087422b4007800e005c43e89350ab6008448c445791120aa480580b708ae1cac3f68c3489eb0ac41d784f48ab70e7440f40f9856203e448082c111a9153e0bb8f3c89eb170c2da8c24891b086c10c86ad2131114e81b8eec87470e8c229441b92ba250c1a0893e87bf1394859430d87ca24d448f93bd11590b861f2837b0562087410c8177055a033c090830d07be066c47188a310e60b8447a43df87a21b8a186c017123d0b8625a93968337086c10c819a841f0b84364419b98521ab479141778b8617ea06acc290d623c8a003c0071285027e1d7821b043a087c64d8eef193a4662010c87d000e086c00780210432027c06a81b7029624e4683816f1c7e39041de82531145035606a851f013e086c10f81770d020f3c931835f065d05de06a81770a6621a20bbc00710fa027c60d839d243a32fc67c8667073a086c1ed833925fe0d1c199872f02f6400c451409f800e21f41ce854f079a305c04f921d02ee199c0cd8869077e32fc67c419b927a310c9ad89a282ef086c10f832f066e0ce40bd801910d2052c367409f8a9e0f34003887d073a086c10f8681065e0ce42ad87690e560f7c62182c11075001e06a801710fa254c9c0839d0abe05dc26c9005240e1ff410d820f0fc2404c04f81b706be153c0cd88b1129e0ef42b882012006016c0c28006813f1f8480987ed10921cd44a78c171162027c0dd900282ef24fc4148b4281ab16d42e3866510fa0c340bb894b08360354424900526ba1c444a787630f564e7c2c8893f0ae2305c458441ba77a22c42a7893f07760e7424683db26c2106c2b689591f7e253a246d3bd1162153c61141778042003c0bb931b091a13d22a7c21b043e0d7c2fb44f581aa217c80289390e220ef41dd87ab118a259c39a8c171325123698d848d11da0d1c27a8e43068e0864765834705d6094c59086bc89eb086c10c8f4b1cb23e22246d31b06720d7c5a18966861b16d42e386650042003c0bb801710fa086c10c8953132e196c0a88e571cb639e447a834704b239843568e74802f148c00b4171a0820aec59040db877a4cd204fc39d0ed21cac94687df106a052c4584017802e0f5404f86db0af614e406d830d0919036e0078021043214e4296817101b51236597800f0042087c10c852d0d5231fa184c30b0d520c0a06dc69f0d260c2200bc0db07aa027c00b83390a722cbc1d9887d0432)) (q (ReplayFast.packedGroup 6 0x3cfc0058d97007318f42358f2e801700e4776846d1e6a3314663827704f209c477e8f0d00163b6a01cc46d1e6a099412c825f1b2e3b6c83e8efc806f11b479a80391dfa00dc776826504b2365c83e8eda806f00e477e846d1e6a33146638037001642c476d82711b2d00e62368f3504ee097c6cb90b11dd900de2368f351e1a207c41440338066365c01b8cc7198a11b479a82771dfa09e478682651dda09c476d8f3b0017179414d923d0462002c00482f91c3a16dc140831d20d900de0038f1908da3cd42e780531e4a00dc1518618806f014c79280071e3200cc6cb802f08da3cd43df8707006e00fc79740379e7600e470180071e3200cc6cb802f0f7e1c1c0298f2517b200da01cc0071e3200cc6cb87bf0e0e014c792847f227600e47974053800e3c640198d9708da4bac79a404da5d63c9201fcdb91c4a128440b4039892a389201bc4951dfa241c712403588da3cd42f78064806700d4776806b224a394401980391e4a11b479a80071e324dac3de876d006e3d0c3518f46806700d4776846d1e6a00cc76d826b04de3bf478690b11e7e075c61682de806700d4776806b08da3cd401f804d00663bf2026cda708da3cd4858811c8073023401ac46d1e6a00d476d803904be089a01cc0391e4a01348b68e24809b3cec2368f35006a3b6c83e80931df900e601a8edb1e7641f477e846d01463cd201ac46d1e6a096401c87bd006900e60038f19007211b479a825920c208941084035800e299c78c402b800e3c642368f3504b2385a014d0c11e49001e0038d9708ca0132003c02b000e118c79a4007809a11740158f2f000e13bc8bc8eda800f001c77680531e4a17cc138802d0112389403880e2800f001c38387bf04ca0134217802b05ca3d0c2e691a8800f0134217807b00523b6c2d3845d1e5e001c0824029805200d4015402984ca17d4026842f00563c3401482431dfa3b6c02c80571c060a641808f43048a1eec84d842f2182112c79240598bea0134217810b0055015e02b842f26e2084a014c04d085e3c3413c802b031a380c0148eed0bea090c3618edb0e0e463c07340298052013421780531e4a016462a8edb01c601c403a8e251d2206f40ef405380f2014a109c45d1e5d063601588071e75042e38382e501cf1efc1228f4281c7038c3f88f3e81c7013422e82de80a701342248f2f0fe2205a026d163005500d62f58d1e805711b479a80531dfa00ac78680e7006a09e413782631b2e3b6c776804121421e9c2f59169046608d414b91f919d500d601a8f2501ce013474880e300563c340298efd08da3cd4728810b1e861adc61f8d971dda0104858919d023b3cfc09382de8217039c01a8f2500563c342368f351ca242842768d9722d210ec69992a11db5039e01a8f2500563c342368f351ca210bc2328d9704f2016411e404d809a038e2368f350ba2173476d80e71e85013601a8f2500563c342368f351ca21adc8a28d96806b112c08e844b00563c340298efd08da3cd4728803504de01346cb804121423d0c0718e91187e06ec77690710c22479a071cf6925e6049c30488171e5d0136026802b1e1a11b479a810b1dda038c121410b80563c3472881bf08da3cd43aa87370e32112c61387db1d2213ec02a81370e7a0632026c46d009a3cd2046d2811dd900ae2368f35005601362f982a31e4900ae0298efd08da3cd47288cc5198e023477682411b2e084c0158edb009a17ac85492810abe32441198f2500e201d4701828f0876389474888f301fa06e40854213811a3bb41208d9708da3cd413882128483010423281d72285084e10986a91e85084e0298efd011a3bb42368f351ca203a439b871904260904217843b1e4a414437987db22363a42109ce5101d241843de846d1c363cd2046c46d1e6a3944109844d1db60964230850f1b2e015c28980471c061aa47a180e90e6e1cec383937122763cbc7128b4b0119144e2268edb08da3cd412c84610ba239442898f430f9e03a2289c5e709da41aa287ce51006a014c77e804108ca42848a881d7228a029441388e91e86389474880511c0603a405687e288c3113476d80531dfa11b479a80e30483365c020846081c711b479a825900ae110c79780e30e6e407c12040e39ca203a47a180e31e75141e283842c88c310bc0eb80a5185a01b479784371e4911360298efd009a48f479d42df8c7a3cba151c5f50bde3bb479f80790fe108f63b88d32844f207477e403384ea00ca073c4ed22d1014e0298e2508da3cd4049c6431e5e18fc373405388da3cd402980931b2e1184073409380a610bc1138edb08da3cd41358e51006a241c3818f3b20c2178c1088283208a024a029c2271db611b479a823d1b2e014c79d914b1c063154321863f08763cbc79f84931e4908f6020916b1e75089e728822700620a8a113c2271b2e08f403592811c3a3c943058f3f20c610bc96182a39c06307c79d423d844e365c2368f351dda30743a1877926f23c942eb8f2f08c2418a113c5eb009a11b479a8e510206077c0df81b91e1a3a441138eed183a1d0c383935726a5089e190923683bf418c0ef8f250892039a0efd063085e09dc8da87012136014c89c411da0c63b6a085cf6f1e7d022621c850e80674ddc7864007800e3bf40198e03015e045c6208f3a806700cc6cb84430216144a019c0071dfa) (ReplayFast.packedGroup 6 0xff42e888bd22161c5c12f89030752137c3c987e70d8117ee2b2831b009a051c0a78c6112891746291804d09f225f218dc04d0bf614b418d44a987fa0fe42e8431b8a722184291853513120c6c4cf84a9112a1b7c1fa81db132a177c4b481810af615d44638c1926b21c8c2f387cb092e200c4a681730822052c5f844a986360ec4296899f0daa1b7c1e58852863701342fd85ff063608c429688948637183c2ff86110dc20ff41fc84a9118e21bc61583b10e8222cc8f58837117206041e1831b0ea61402254c539095118662b290e889530f1430785ff0c2212a429688608c1f148c30746118a4615cc2bb889904622322307c52d132917fe29c85ff03b6148c296899510c215cc30788c726b205ec2bd460f8ae618161e284a989521ba22ffc04d0bf714b44bc45f9911a257a2fac5730af517be163900c8bd7120c00f84de8bd30fdc1fd80bb09050e861fb83fd07f60e822bdc3fd07f215ea2f3c717094237fa2ebc50103760f6a2e9c3f707fa48a432d90a68ba3106c8c545cf8822103c0048f7a809b01342d945c387ee0ff41fd8481003e13722d9c3f707f616ca026c5c3009a0ef429a84b30b9a484499a89048b8714d42e1887e8b9b12cc25c88188b6b05540ef404d8b9a15f42e4853507ee0fec1cf86c10b6a1fa43c48481090e12cc05b888f1032159402645cd8a6a0fdc1fd88c1096616ca2e4c5350b85171e1fb83fb1d99170e49483f707f612cc76645b3873e16ca12fc565076e401c12f83e08b7b05349c4928a8b6f0b5c8e345b5873e0fdc1fd84b90b67486c36045a785ae0d5c625457b88361e5c280455fa116153e3f48789090d14fe36988048a6f0fdc1fe814d2712203a289c79109bd143e8ab848289f315d4246c1dd07fa0fec377848c89531cc437c8460891b1e5c230447f8f3a1e0c243446d813a04aa232d1df0a8911861fe83f902fe140222ac08106960722229c3ad217d113616b83590bd20414870444988923f7c21a8fea8893110421d8fd48747101482683a288370fec1fe86ee84d30eac13443e3a45248b43f5853f26bd0cf603987d48653055411343278afa07cc840430d8736490217cc56f0ae22c620f7cd3d03dd0b966de82611f050b86012816f02ea032451542df876e07da157c39f05823252151c56f073e09a2140c281054628840a88a648547052c0a78abc85032a9c52a814d17ad09de08a9118801f003c4bd425f801e248a122c00f1321090e00785c88483003c499423d801e25d2118c00f12d9089e00785b28023003c0084225801e23ba10fc00f261d087600788d68437003c45d4219801e22d2109c00f115d07ce00788aa83bf003c45341d7801e22820eac00f0af5066e0078732831b003c4484183801e22020aec00f10d9047600786868217003c4314105801e210a073c00f1059038e007815c81a7003c40540b9801e183a056c00f0ba50096012800f91b2003c2a7848d001e086c46c82190e1a1aac2a740ab83e207cc1bd80a38a8e4202049c67f19b502362b191fc8113497c0448f8f04ae378a044c27104b236b203cc6b118510136079891a801f003c46c4037855e07c2007c00f0b8616d410d8079011200dc16383e707ca189c65d804d207100de00780370242024c04682ca812701e401b808901260b2a04fcf2b0a6e3c5a049c00f0236049c2e185bd0b6a171c10f82e1012618ec37184a911c202e2049c00f05c2087c2de85b50b8e1ad4470800f05c2086c10c809308361aac70f40938436087c90c408d843a08641c084f881131abc03cc0370436086404480791db902262de85b508de186a03ccf3704b23bba032c3a921be422a030c85903063d4c1328f70806b403c8098577006a07fa02cc4bf24a9015e82b922880a70ecc19a403f82f64b3a007c00f1026455443e400f8a9e00fc00788130b8616d431280530972167c7954053876e078437186b5067a0c3481c403f801e0b4a00ec4bf1e61003e01f83af001e00741d880d307ce204c43c8e04809b17ec67982551a2d00fe01f85c30b6a189465e8cbb207100fe1f183e5258a027c10c88d91e1e095476e4039873e487a01bc21b0432066c41f4035a4422492019c28d0d5a3bfc6cc825d1ddd00ae1948327072d00a62e58f651c39002e02d80ad0dd9001e0038f1908da3cd40058433087a11047928f2f1b2e00a40198efd25021154229402988da3cd40038f19001611046cb843d1e5e10cc79284931e7e00ac76d8455005100ae0158f0d0016001c78c846d1e6a10f479784331e4a00d42208d97006e07440ea8e911ca21d5439b901f00c2023201bc02b1e1a002c21780071e3211b479a843d1e5e10cc79280350882365c03680331dfa4a040938eed22220284728800d0eaa1cdc80f80611d22144424a87e4806711b479a80071e32002c21e8f2f086602ac792402b88da3cd40038f19001611046cb843d1e5e10cc79284931e7e10bc0eb8c2d005318fc77e400b800e3c640158efd00163cbc23f8f3b17b2380a005c03308a2001c78c80291b2e002c236804d1e6900ae2368f350c7e3cfc3218f2f092e11b479a80330c863cbc2288f250be6001c78c80291b2e00bc00591831c4900a60148efd08da3cd43218f2f08d600ca014cf3b20fa3b6c01b8f3f21623bb4015803308b200a201bc46d1e6a00e4019400b806611b479a8f3b006e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2552075c0ef01d5105e93a823d01d703ac01243a187fa231c91688b282d70f240c1407187ee0ff41fd865b08c9007e00f8831009a21942b683fd07f201c433389810df21eb4026859110c901c6026886500e205ac07c886a82d7013443283f907fa01c44c087970ada0fdc1fd86ef03ba350469784db106d01c6038886b009a21942b683a102d605ec885886a87430134432856d07fa0fe4280857b0df207743d688370b1a0fb425f880080e30134432856d07ee0ff41fc866d10a201c443085d310960ed41ac83a102f61f043cb879109be13740a3865524450e8616b804d10ca0cc41e6816b844a20da038c04d10ca15b426a884b02d6215c0388347107908f6077926e844b0ff41fd81dd1bdd05ae026886509aa212c1d2856d07fa0fec1e3816b106e077438a416b8762003a07cc56d07fa0fe44c084a90df20ddc3fa401f882e05fc00f886f0302221c1e691b280e30e7c07c401f89f608f42b68417003e05fc0c0807102d60fdc1fe83fb073e37bc07c83a1194e06ec2778c6a82d705ec45e895f079a38aa07cc3fd07f603e41bb8dee80e30ec40bf817b00e20f842b383c3118d01c60bd817f02d6115403888c70ace1fbc82488a9016e0fdc25a848880e305ec0bf816b08aa0ec40c083c91d2e42040388547044a41244b48117267505ae1d8816b0086231c0fb83c9014511560a3817b02fe06042b684f91d2e231c4048c2b116616443d6835308aa229227cc17b00e2089498f88c680e305ec00a807300e213e40ba832d12d113e61fb83f909de3c4226dc44b0bcd105e11e83f907fa15b428086f90f5a164211ec01f009a22744cc8417135208f427c88cc847b01342c483d1047a0edc4868c2b12aa0c6c4bf83490e71038e0719120888b1b8c0c744178ae6013420b86051199105e0268445082e2092222c04d185625541d285730fde2434222897f077e0d2481a908a888b159c1fb83fd07f20fec8248e9f079202dc062848701c61e0c077879509b6081220bc587009a30ac4aa831b12fe340c35f890d12de0edc1e6823c86370ec41e4823c803f013427c831b088a22744668505003e144c412401f809a007c2a3854d082e14de2e98954882f13648bc83f707fa0ed46d484170a6e1e3c26f8147061607c41c2838d018a49a4461453789f60e84230401f809a0fdc1fe83fb189225541da8c6103ee051c05b84df003e121a289c4d909f601341fb83fd0742009c23089550f1e053c26f45058a0a13ec26c804d07ee0fe47888d8b08b214f2282c5050635143e01389548a0b136427d83a10ae60fdc1fe84610af61e3c28244458636111426c84fb074114160dc84de89ff01b47bd909e891b01b48ba43a1809a0fdc1fc8cad0742329a222c4610f521cd21e1c3c901463a7a0e6c72303990c6e27c831b11a201344d4856d07fa0fe42e983c30e6a256c33387a90f2a14040bd818112e60f341ac90e0863701341fe83f9063623342b685d30e6a22cc3d487950a0205ec0c0866511710e86225853c86370c6c30186670ba60e841e1c3fd07f22604827873486371b742e983f707fa0c6c26f87910f561cd41d0c04d0742255218dc5d3009a0ff41fc83fb063625144aa839f0ada16446f787a90f6a0ddc3ca87690bad0c6e1d0856d063616421d0c04d004e0fb4412431b87fa0fe41fd87a90f6a1e543ce87690a020ddc1b8817b030206ec1ed866512bd0136026852309fe0e842e4831b134a226436a83cb08350c6e2e483a1091a013418d83c3113e15948e18e9f016e051c1fb83fd07f617aa1e1c4ff009a1b541e583c308371a7c91843c3809a123436a86670b920c6c29a83f707fa0fe41fd888f0902170c3c187870cb61e543bf8793110a141422284df24a206e441843a1809a0c6c1fb83fd0a1e15cc1d081db08c21e3c1e185f50952137c26e817b0cda051c0a8865526b222e49d088b28787143c2b9831b0742076c20d872f08c21c8427f804d0a6a0f1437483c310ba323c97e8963208625221e1c3a1078a143c2b9831b03b6106c39786e908c21e3c3be81e9091a01341fb83fd07f211142fa84a909be01ec0bd81890cce051c1e1836703b10e862878573009a0c6c1fb83fd0742077428987830f0e1e543c985370aca3a7c0a384de8a6f01341fe83f910de136c9ac4513891a0fdc1fd84808743143c2b983a08a1f0134291851311321844291804d046223240ee91c3016e12341fb83fd07f6143a289c51303b60e8624683a08a27148c1d5831b09fe1234026857711921a9c391882112a202ec0a887270bd113fe370804c891b013437084af0a4614d4259898b09fe263c24685230a6a262c2b98565111e14e428944ff8a4614d4259898b095e013436a875d0cce159444781db095215d446086a70b9912362d0857d0ad6013418d83f707fa0fe429c8513091a3a7c1d8814723d6137c3c7879508c213fc0ee866d11711236437848d1061144e026831b03b6144c254857b078e0d748f5866702f64c32289c3f707fa0fec0ed854509521e4c33684df029a21421e1c04d063620c44288151046e212a12fc3c30cda13fc37c87f4809b013412f853910ad097e026825f111614dc18d446187fa0fec2b9879c84bf0c6c1fb83fd0bf6097c289879684bf148c026897d04be26142b983fd07f2118428088bd02f606042be85f884bf17ec18d804d07ee) (ReplayFast.packedGroup 6 0x12a454f8b9901be18c47b144cda49613322e4c5c90b5e0b3477d45c9879203e44fe8183099a171e0af80d126d1170e1de8d24803f06c42fb813b21e9002e00f800a847f007c11f45ab803e1e82289c01f0b55044600f86f081f304444fe851301f116ce1de8aee8af70edc19345138af20e7c162857b243a144a2bdc6db058a0e7c8fb90690c620ee436b4111949604440a94545a02243a226ac14d0ce5044608884d50a8a03e22afc6e122b5151657783b10dc247ac0d78e9302fa2e9226ac0f913fa135429a84b917ee020c2968bf717fa101c7899067082201046ef44d593fa13042a284d505862d6226ac9fd09822fdc2af83a509a9157e646861716b115165fb8bfd080e15142a7d1890dd643d22a2c59f1e3514de1da8326822303e41188bae81f327f408880f914da300c0138bdf06923342289d2bf178503e64fe84bf0a2603e44fe85370a7f0b1485b8bc28a6f27f41cf82c5203241a431883bb19b61a045d2451382222eba23cc479186509a62b78268822304445e0450f81020b0c6de411181f204440e68153899a27f2088c0f9149627f408884bf0a1e2f841d281528a1f15bc0fa8b988a0b164c3d58711153e310c5cc4111897e0d8c1e484cd0e0a0ac42828405166e1ebc040870f252e0442282cb6b010216543d785870e1e34ac80d44cda2aa2a7a07ccbc101f2133226acc2b17a113364fe8aef0ae22ebc1de839f0b7503e65e089fd099a2bbc2b88a4b01f207841d884bf09aa164c3d487ab2026405c7d8908d0d760e945d28655173240341aa82d71c1a0cd207cca4b0ae22a7c25f83ab0b261ea43d590130e22405c84681ed188618345d2814701f22e62280c3b123e113e61e586dd2471136e16b88ea84d312fc13444cd9f462bbc5e18a4b080a1ea4809900f258e1334492817b0cce3ec411b83a5173113562b8805916f113368d88ba4895315bc3e241cd8dba0732193c565237e0f8402180af879a0c9c05790fc89130ec48f744878dba47fa051d20b205648fc0b085490192075c0518385028a077a241c1af1cfd120600684d688ff0d948144461875e0cd41aa811d045a34ea20dc3cb0dbe106c36a4455a40a1cba225c3ab1f61105e9d88b2887fb1cbc3f98925258e199c0bd823687f71b848f543f9844e4cb21bbc37719b50fde1878aff05dd0e861ce91a486ef1284106401f8912007c25a85c686b7198c9d0425f875e4cea112c3a51461058e2c184cd0ace0784103901b1236039c1c59136803f007c0b18488840b0edc90041f5874a3ec20b1c56f07fa0fec6f783711f6103e632a93a080e3482c0ae404d87a21a2c8dd401f90fe007c02680f902c601c44d0817712fd01c60fa897d0dba01c40e688c883eb05dc4904163809a058c4d085b30966149c4c64163896a16ca07cc01f10fe269402689a902c620ac25b83f707f603e405b84830f0a4e3a07cc163105603e40a381f126d20edc4c28d03122103e602689a902c620ac25b83f707fa0fec24087870f121e4c3f484df133e03e4638898482c701344d483f707fa0fec0b189850d4e23440ee85710f3e15143c4879303ea41249b48567028e137c4cf41f587ee0fec05b848682c701344d4807111a249e48fa89730a5221ac1a18c5881f303e44688583063503e60268071135102ae269819f02b64632038c5710449007e1fc80710156222c0b1886f003e227c885871702f603e436e8d450942037200fc07102c621bc00f81f52546221a0b1c071009a22742b681dd02c6227c230877282c701c4055888b07960774026889d0ada007c07c817b0312221c1ad84a90cce0cc41be86dd237903e6038804d113a15b42bd40ab80e2013444e856d044a0134038889d10de03e444f80ab0ece1e2c3bd40f980e20f4429f8071009a097c44e40ab80e221bc026889d003e227c1df80f903ea199c443819706be0f34870888507320f6c1a3887480e3007c03880ab02c608142b683a1096a0fdc1fd858d24aa1eac1bb8810874315b41fb83fb04be12dc2c692550f56240c1bbc785076e4934241425f8ada0ff41fd839f1bde0ddc2dd420582c60134412897f04be243405e820484bf013482d8999009a174c287420587ee0fec2a78c7083eb15cc1fe83f904bd058e055804d07ee0fec9b480b702c620940fa84b9090507d6026874113320fdc1fe87830f0e403c3c984dd0caa196c925895513524e843e1896e82c702ac9b480b707ee0fec2b684b509061e143d5858c815705840b1804d0156058c0af83f707fa0fe41fd856d1bde329c2258cac815714dc4cc4071803e01c40fa925706fa0dec06580c5015602dc02683f707fa0fec10288cd03ba15d423f42058ada089422a40ab924e03ac0eb820480e3007c03880ab02aa057c0a383f707fa105c26f878f0f2a11540b0804d0a6e05840aa815f028e0fe43e0817b07421196075880c882f01344cc88c701d6105c38b8969133e19b407c40ab809a0ff41fc84651332231c2b6845503e202ac1db817b121214043cd908a88cb1194244c04d126d11962b683fd07f2115491f81f1076e11943cb850102f602ac2e988b288cb0fdc1fe8791202e137432d908b11fd115605b80cb018a033c22a81d7133511561fb83fb0abe22a2038c071003d112e225841080e315d40ee83f707fa0fec038923f016e11fa038c57503ba0894026899900e2)) (q (ReplayFast.packedGroup 6 0x1bcc922921720da493c8d642e18b2a1ea480982e10ae242345c9859917450b861708aec866b2cd49148b2c85fb29245208965149d0be694181f085d3096c6d7402b8342000c01583630a3e162c29485270d56132425a85a9014e3c146c78f291e2609e42208b32854b0aac2f282a4805700ac0d042518aba1b94195402b8a3e00aa114c025090a02d202bcaf3232a2b92015c4bf000605dc02b825103c20ebc2bf82e926761a141ae852905620b8426982290ae2164c3d7870f05f21aac94890e525022c8c147802b0a310ba6294857f097e000c0bb805704a20ebc2c582e109a615c42c987a90f5e404c38786af04520bf41f583b908be07fc06f817b05d210a421091e10992367a17ec3af05620be435592912322439217cc07b0b66476a174c6970a310b8657285991449094617c81f5172d08a659a84b1145d067e59183af051e466202bc0030792160c840862726d20ebc9348c11033e0b84024803d0636406c93c822907d2491479185b7000630440bb8057147508a61d786af07d501562ca87ab0e222a6c5d6880f1489000e0d0825100aa000c4e2817587561b043f5878b02e9000e2c580030dc506968aa8a9a8007149c25f858b099219fc00386c504a2000c1718055050613ec28f86a30d5e1aac2ca85a91e5a3ca43d58f130c9617c438886710fa21f5c3b690610f9a1de4114865d066a3b443ef8f1d1b6206945434251896a06a637f8594834f0eec4fa41a5a5024a420d0c52700bd06361dd8a4282eb12d42ca408fa2d20aa2001c51f0005017e2c584b51ead000e294800280b7016c02f84332749017e78f84411b19016e7888f150876362a001c0030b1612d42fc40038a4e023c84780550d5e1a8c345800709f61b1418785a50fb21d6c38e817300be162c25a84c91c923a1c7968f0503760ba43fe8003069e016c1b7405fa11e1aac345800709f61b1418785a50fae1de42bf91310d6a1444284858b096a13242b48cb31e523c742b085f1093a107c02f8e22811f149c04740a185fa27244db814b140d023e02a858b0cfe001c0b984b509923cc472482810ad2023c35586a30d5e02847968f051d0e0c547b540a1a1e210442888f690ca5023e65986b50e2e336c885849d0a190156294851f00a9018e00d920b08f2239202ac055088e1b142c584fb0cfe001c29384c9096a3a1c79886a30d561abc7968f291e0a192c2f886710fb21f5c3a287791bf2018c77392811e3901be037905c80ab149c2238055011e05ec2c585c50a22028426484b50dd63c746c78f130b2a10d43d48a1112ae274a050c13b0b024ebc1e893b7034e06940c686af04a205a40248d2113c226b44ee89e515960bc2047c5270b16023c1db84c9146e14440f8914d0c4e434202ac51f00a9023e1db83e080ab14a402a8527076e162c288808f099207c431383e1146e43448a6408f80aa144422385270cfe162c27d813b0b8a023c8c48485099212d403a8d8f1e263c7479884350d461abc0d4408f82761444293858b011e0b7c2648a37229a417470981a102e9023e2e2813b0a2219fc2c584fb275e0f449db818d034e1a8c357804b15fe12fc264865303510156223867f0b020edc2c58527099201540f880d1011e0ddc21490d101420b446cf408f8bce146202ac4470cfe149c2c0858b099212d43758419000e3a1c2fa8d8f1e261a8c35586af005e01547968f291e0a110413c808e88334444214806722ca14620d0c35903410cd62199373083a4af47248051224a363a0d4c2d1083219d20c6c5d1031906861e7868b076e0784905833521c209f40d481a1004916de59a84b18b322cb219bd1ab066d111e2fd84470962147c2948698896310042fd84470ade149c50884b10b261eac80b851f0d51111e29385fb0a3e1adc50a8a19142e0e7c20384b10b2a1ebc3da87810ed2279c2db89d70c5e4a341398275088d16de2db8529141e4e7c4dc46b78802149c28f85a90bf6284c50884070b161b8c78d45b786b216da354ca132452280a34cc9b9143228240a78a1907c6282219bc2d7066d0dc61b886ee8d1f1c4c2ca45a998a216a2343c6a30d5e0c1a339c68f0d320c1a329cddd0d9e37347e846278192189a2ccc14f07c5112622485988c4f034407346118a9602d2307c49f0a31023e0de808e8c1b0e64433448581921212269c3b70a92134c16f83e101a205d2302c06d0ca517fe1cc834919bd17ee25f858b0bf31b8c2fad3271e6117ae0508f6900ce081a2f4c38724d2172a2f3c54907c101c615282a90bb2473a02bc9bd00e23044520856f0b060c6c6088a49096e015a2ebc33f0ffd174e055920b033617460ae81a501ce11e62e5847880e302ac03845cd8372398a2d9c03d1a4d12a670282a11dfd07be1ce81ee890b0344012428b873612fc05e84a916521504242878d0ed21d2c14544a987361eac3da87470ed20a2e145837519d1054e1a581c681f303e44fe82c3166d03e60a9853901f1054e2548152899b0efc5e14153899a27f40a985b31a49054e0a9853f859e4b420a9c4cd13fa14fc07c815307a2060c2d5c3b72661113681f9228843b03242a481df03ae0512088c1110b55065e1d981e305ae065c1e69275215e08742264297851e0a5c1cb45c98a8e3422266cbaf095327f425c80f90b9213345e18aef0a6614ec1e28bbb09922f048aa896508be) (ReplayFast.packedGroup 6 0x4e344df4139896a0dc42b7858d0f52403c3e1813913ea09a454c4139882e15bc2c6813904d211cc1ae87ad06a60ebc1e481e305ae427485781050c4a318c0bd81a3033a0a9c1ad814703860204540435b85ae0d7484e83af060e0d6c1818391051e2c9a153c2a7164e0e3467285ca88e715bc2c687ab202e17ea20bc56f0b1a1eac90289c086e3000c07c407d810201f45884139800603e42ca8a7122aa2732028c003082e15fc27f9277096a180402892551715014693b8c05133605ec369837b0ca22fa407984b50b1a1eac80b87910f521e544c180cf0fde0dc40f88c010a8611cc23a86c10d76051c8b38c4f09be0db432b80510cde04e40884371a02e1fbc60086c109960dc2300c003082e15fc27f9277180a183c58644ff8d4e000c27f85051f46018e25a858d0f56405c031457f800615bc2bf8601096a2ebc2c687a9201e1f0c5cf44ad961212b45f246018afe000c3288baf0b2a2ba2144c2b7051115fe20b86a70ade15fc59487a92026403c30085950f862b9a300c56f00062e948468aee8aff000c2b784b50a0a15fc2e8c59524aa2b722bfc56f096a49545bc45058762180220bc4170a0a15fc3538abb0b9b4e0439a457f8a0a105c353856d0b221ea480787c30ca22e7a282c003175e1a9c20bc0031f46141420b85910b9a15fc3d545cd89fe3e8c2c887ab0e22183c2e684b5058e40342e8460f8b221eac2e2d0171a6e269a20bcfa3180a2b3458e8b29082e1ea43d58b9120261c44163908d18862fcc8068be08a0b000c7d185050b2a17142c8860f0f55171625a85c48a0b2ebc7d185050cea1a6699c844b155d14167d185048ceb112c53d45058a0a0b1c59487ab153e44b45bc4505a01a12d428245c58b1a1ea480787ab202e16542e292070ce917b62f686c08b8b015c2f785c48d1718c4808412d81e2025c096462f81e218ba342d2d5170d19d62ca87c314e916561e289a6897712ec2ca467181020d140e3465da40e2a9231dc9bf188627aa317c097026116963d590170b49189e0fa8b7e8c1f481453b457fa40a2aea2acc3ab146110862bf84210dca43b4865855901be4c5c3074611875e1806163933a800712d4001801d0b5e162c9938f2a8bf309a454845f1a1a607c22dbd25513d9169684589f080c7422c5be402b8ae2169484692071531000e293802b000605dc2ca86a715e615bc3d683530f56405c5128aeb00ae49549038add14e20b1c067900d26d22b9c0a38815159d00ae2b885930f56405c0fd800302ee00ac527908b03ea13fc5be85ef173900ae2b885930f5207ec00181770be217e428f802b06c6156c01f842900c6291c5248a43080e1e9478040638ae249542c987a920264a6406f87ab0f221e140fd908d0b6e2e845b892c10caa018a2fcc5710b261eac80b87a92026481c2fc45f18ae2164c3d483c500060d742f845fba40e07d454b45f9953246c450e45d18ba228b22fad31d15f517b61d585ec8be300d4940803e8bdb0e9453945e78352394a2e8ca7f0bda2bea2e6cae3187a29fa01fd00f202615fc93592c7124a156401f45c58ade2b7420b8a708b6f2bb48d88ba28b6b2a2c4e580c313e113fe5d4933915e508a62e5822887f300341fc44f982be16d2178c34905e1114e1e3845289e3007407c444f889e13fa151c3ad09f109de03382768397072c42341a9836e13c2048c3bf077a2bca001c4b5012206a400182a327322bcc1df856f073e164c3da876907b60d3456742a38546293a22fc2c118f5000e0d4809117663f5c5228ae90b261ea43d59013202e42345cf92071536000c205d31d1729000e92a8b730006033c1e285930f52404c0ff817b0f56405c33b86671c2a18c422f80df06b20b5c8709267070e1aec89f80ed0caa10a44724409819e335a088c40b0812044209bc137001506a60d48091148a2ba42b885930f52404c8468b9f0ae23ec40fa836b172a07fc0bd86648b67422c5c14599898643b2139c9e90b662802048c2730b3203cc38483ed0b6e47d42e280f30e1202ac66680908b8b0e7c7d885c50ade2a8a2e2c39f23ea3ec49bd856f06862ea22dbc39f1eba293a2ccca450b3200744fb82e596e60b942a0d255211615048eb459987da2ecc2b7859324aa1eac5b99017240e2a6c3f780ab175a16645ca45b38ade4952048c091273e2e4a2d2d207143915a60a68bce8abb039c84040ab8b0602ac2ae80cb018a03ac07382068abb160c05582e908ca039c07582c8869f130c37242e9876a05a40f842e5817a2dca164d01b070e184448d410982123622139c52704e6162c26484b5003a2a4c77b427385920076294801c834306847cf8f8b04ba37220d0c2e504e60ba200ec1a10a4e0074001855d075e029c4ed933b069e00cc355867a8abb000c00e83e90a4e162c05384b509921aac6c78f051e5209e44ed44778d7211da28cc5cd1d6514266cc8f0f04c23bba269c61f0c0218ea258c581226112768d58da085fb42c495442ab98ae0aaa170c421229900ae17082fc803b162c29384c90056007223cce1f08f2098c93d44799da609547744419837a3582015c0030a4e1abc355802b0a52029c0bb858b099212d49528418888f16b437a441f8b6216e430d441d85360a6404f4419950209a459d437786ee3eb21c6c38d04fa3d6a1bbcfef0c7e3fca09ec1e502790dbe8e882a8869f))) (q (q (ReplayFast.packedGroup 6 0x1ebc37d87ab202e00ac1e886dd01ba18c42fd93850562191a015c01b01f600ac1b881c915d100ae01584b701f6003c2c585af0dba3fdc26483f308d211ac22e8fed1ffa37ac03e8fe080570ebc0bc800e803700ac007800300aa071c02a81390056003c001811d076a07f42b685910f56405c0fc82d706b2199400d8ef283fb2c241888b86823b04742b685910f561c442e29092838706040bf89ce80ab015409cc02b001e000c09c81c3038f071c2b685910f56405c1f689ee838f0fb44fe41c3838e00ac09c81c283f316cc845933915bd071e015813900062f441128b0882f30f2c2c286dd10a64c2209cc00f0b5e1b7479e411d8d0a2ada015c003023a00ac02a813902f203e4505856d030216443d487ab0f5e1eb43a790170df60d4c25a86c106d60db44f08345038e0c64132825d0c9105e61d9800f0006033c0bc80ada2161c5c40180ad03e105e65cf933915d104e608e802b00aa000c0bc83b3001e000c09c81fd0ada16443d587ad202e0d4c106818122161fdc40181f915fe0b9c1a281c7038a01ec0a38335066e0a3c1bf43378b120f440f186b524d2234a19ac3d103c60bcc35786030d3a01820fccaff03fa15b42c887ab0f5a405c1a981f9041a0b9c1a281c700f6091c9db867a85cf481c54342478d5e100a106d207155507e60bd80f3041904e600182e702710156151800e8057047400780030056070c02a89fd0272033c1db910b0fde200c2f84139896a12b202ac13900a9067e1d791f08057047400780030056067c0fc81cd0ada16443d490131bf507e61e582c7091100ae001800f023a067c015856d0b221eac80b871103f2310c4e041f9a40e270a015c003001e067c01586a70ada16443d590170bd900ae2b685910f56405c3d490130055067e1e589fd058e12240cf86a714f62bdc97885ec833f15c434c417981f217344e2411d82f2067c19a89f7001e0f3c35a83b305ae07841cb827d023a0d643328ef30606351c1238212823b033c1e786b507660b5c0f0839704fa42bc116811d06b2438483a8d47048e182c10981f90db10cd60cf800303fa0b9e2b682e58b221eac80b9207153509ce35a83b3164e09f41e782d703c642bc116822b023a07cc66d8337041907f60ba8ab6833f05e4007819f03fa09cc32a856d0b221eac80b86ba84e70f3c35a83b305ae07841cb827d215e0d54933846111ca08dc03a907483fb05e40cf85ef001e0ecc1aa856d0b221eac16b81c9257623ac4dd41c98ada183a0cfc179000617bc4fe41398ada16443d59017027105e60078003033e05e40e1c2f9172905e64fe817917a208941f68b08833f4c1c007417982a627f209cd31d0cb901565e880550271054e1d782c70dba44ba09ccab718862f4202fd3c101f100a61cd83991701003e014800f00064f045e140558e561fb498e4051869a07f2014c401001f000c028800f01f249dc02a8a15096e163c3d683530f56405c92a86c1263a2e2c1b58bd5134e2c340148be902722d72014c02916b90156007805f00aa041625b82e480bf01540018051001e49dc2c887ab202e27ba02ac00300a2003c07c859500aa27dc20287a9201e1f0c02f8b9f076e07841ac82d724ce427457483cd215e041483a90e100ea067424285cb164e2c8c173405f80a2003c4fb84050f56405c205405580a2003c4fb84b70b161b8c02f853100a900a61e6835905ae42741d981e3215e0414870819d034605ec83a80810386051c91183030cc60e441158029164d044e1d980ff86b2136a007c0510b16003c07f8113096e16bc7958f3d09921aac228845d08d63ccc7908f1700fa364a089c0ff000603e42b685a50b2103fe00180ff01f215b41d881e10b221eac80b8a0102260d8c19a815304e60f24698920b07d61aec22b8655033e0c120a9c56d0b221eb41a981391751044e2b685910f5a0d4c0898179010204e40a981c906962f2a089c56d022605e60fa8b46822712dc2b685910f5e1c3c1d8808106b64cec15881130d1e02dc06f817920910d6e2b685910f56405c30785f482a7020409c8b03179605fc0a942f98ada07d2139cadb26722d4a09cc1810ce103fe0018139096e09cc2da80ff159a2a542b6925481ff03e407f873482270204161811284e704e427884b70ada163c3d587110d9a2a8a09cc003139617344fe400f80a2003c09c40578cda140a007c273001e015c1e482f906c60b3438242f9896e15bc92a81f516dd072617c81c880af003c13984b7000603e42b785d08037129403a90d92569003e02b8273000603e42b785910f52403c3e187ab202e003c0fa85870d762e4c955865506c6482c00d815c801f0ec499d82b1001e0cd61d8933b23d60d740f082d7033e206a007c3c9096e15bc2c887ab202e0ec42c3800f25560cd406f80810d1d0be60e3814702f60f0a153c3b12675015e00180f90ade16443d4900f0f861654573800301f215bc2c887ab202e16541d881e1078e0d7402b82d70d7642bc84e8655020a006c11b824d00ea06b2139c4b504e6000c07c856f0b221ea480787c313ea000c07c83b103c20d7499d91eb054e30ac16b82f913f6067c0a3869122790a9e2b781f513e504e602881390ade16443d59017054e12dc902908b137d0a9e02883710ade16443d4900f0f8604e4153856f24aa17e2153c5910f561c442db92550c76) (ReplayFast.packedGroup 6 0x28720eac00f1496293c2b684b50b1a1ea48078cf90ca2075212bc1a7073a003c7718a4a834f14a40014055879a0b5c1ab927c80a7014c02a40ed87661b4c07683851f5d03be815923f01960314077419989fa3c9a060c66d0f861e646274093988a4b2422b402b818200ac04989f307aa2a4c015809305162dba049c09301830e7c77184f08127095c3ac809313d2069c99a409384ae1d641ea82cf1526030425f809301f215b4844805907762dc2049c3650b4e066433f809307ee18c45b887c9153103061b280c084af0f5454982cf0b164aca0c6d2a31725030677f8717009b1a8c6c1923e8057003c4d783d5001e030425f8a41216e293c0268a3d09e200ac0c69088809b0f5406090b7149e4cd402c8739077615b419c8a43009a03e2117c6810631083e30a8635041d088e1de8832841b0e6c7aa86131c66470433d4097879e1a041af8193262101ae59c820d00d60b1c5bd406b80d60ac41a0809704462f4c5f1839f1901088e03582b10682025c1d286c10fda1da41c88bb0841b01ac15882830b5e083412b8b9b050616bc15882231eea08bc1f4834b003209843508f730cb6422c5de87e90e821d241768aa084c3026c294829284af38cc8e081c1238a0fa4127422f9eea0fa47b0420d850616bc1a086e3036e025c7e78369041a3dd41118bd317c6439c640420d845e47147198e771ffa37ac0dc82651d8a0c847c9416f81e20832035c3ed00d61b740b7424f84ae093c13182791b59093e7c782611bc5026e04d824f04da09bc6f1424f9b8e09c47e6416f838201aa04dcf611eda09e46d1406b80d6093c6868341012e06dc09086b505962ce4067829d019a0a4404d90790c0e005403a824b02de168c356831d0aae48ca04dc1b701363c8a127c06b0d6a0d040db812105960a741488299167230a412790e5063a0da2127ccb7049e3052149c11b024e039204dc3690d5a4992035c09b0682025c0358f0884af3f346e382651f0d026e03586af1e79025e20583d916b501ae35a806b0b5e0a7c149829b068206dc59c836901160f3c18e839705ba4994356821706720ac461481271a32025c66784b317f1025e04d8097004901ae07d85af05360d0422381b71672102c035917f0bb210bc312861f0d5613cc27b824b064a06bc7518eb11bee3a6412b8d770236116c70c8beb1d5501ae2d7844700d62ce2205c34b069a2f4a035c29b0816387403590e488170a6c23c4405827642e2201c05f0f321b2a200c1b513350fce0668ce4851f0a3c5d8421ba2f2027a0a2c2c71c1503be0eb85490a8e4204103838501de03ac10d814480bf15cc02f415985ba056426742b385662ce21ecc34916890b565a282d516a10e6e7cb91c51ea90e461ec83bf17890de6076809906f10e365f6818918150db61118b5086ab0d5c1aa434186822ec2114c0cf01d611940ca822886830db41a0437f81e200921b6c3bf06d9059e16b816681db1b4c4cd8387032206540eb80d301d90de64cd80f303220654069812886830d045d84371822e0494808434180322f141b8828f073e0de4680921f07da2b641a08b0086f335545784371877a0db6147906886b70254012435585ae468219bc58506310cd6261862e86330f3c83a90e11a961b620b2c4b321b5055e0ab816500490b9e261846c851f0b0459c421784fa03b210ac215042e0de213fc4970eb909ce4cd80f3146e40448ba914c847b468c845420d885a432a06ec6db01b907f60d78ea883f3160c2ae41ed858e067a0eaca430cda292a0e4c1c9068241620e4ca33068e29420e3d115220505e629a90fa82730ed4630815b044e07da097c4c501e604ba08eca1f14be054452940c1948a0b144d74019949a006406085af0dc23cf2060c0c1023a08c4512411d823a26bc8aa8a1c81831b8408e80c10836470c05b8a4f0aca07841d78f3d262a0a842548f4107e2190431f83c71e623cdc52184c10bb2457471a8a470c4a3c6c07c840708ee2922060c139143a45540604139943a455490389b90fc2404c2ef81771ebe26ca08ec6e102390306903831f0fc21fac060884520261ca49639299026e1f7a08ec2c7109a3bfc79e93151e82190431f8f311e6e131c96540b3835e428a00cca4d0032177c522839f0d821fb43b48a4325f20d045174019949e291409c8a4500320efc99a8a4d242228f200cca4f00320474522839f077e1b0483487e10fd60b04394865114360c7c0f680c1202603ec5128845258e04dc94c40198032298c52e83bb0165047608e8139877e349483482c11359006650e920700321f848078a4b0f86290a00cc0190a46298200cd2070fda1da400c8523230d04764da9155143d02ce83482c1147501561da86b507a2162402a910b24d21c5c3fb880311b6230c10980b301ba19cc66d4053a21608f438b819d044e0ba4075402b86b20b5c0f1802b00a609fc84e865f03a9015e3e1818100ad04161d691ea815b06040bf8afc80bf060433690308037196c995400f8006003c00d80ad07da017a056c01b00064f0437f8b290ae22bba02ac3b7019e02b2015c1e300a60d641398d3a8037006c02a810500aa003c015801b000603ec0e680d9096e03e42b6858f0f561c442d78caf0d9a2a4202ac00f003600ac02a93b90c6212dc41c807d85862cc202ac00f00560734007801b01f613c425b856d0b1e)) (q (ReplayFast.packedGroup 6 0x36c014805503be2bdc84587ed0ed2008c56b40c189762c12051c65b24524294271405983260562005c3c5042a002a014c533018200a40c281cd221635542c483d119ee064438b815d15260b3c2d7815f1efe3eec72e80a3048e1a5c3518dbb1f323cec2558fb8805304440148bbf0ade01645bb4111805206144fd4029805225940154029805204446088bb28223061407c816b005500a60c280550052061c07c9271077200ac5008db70221061e0c2856d254647d45008055005236dc8424185832a0302096c44d0f8503060968fbf030a030407c8b770ada27ec9368a9c830b06147df812c830b00ac060816b01f104b609681850056061c1d18bbe830f04b406089fa830b2a74096c12d263600aa096c12d030a304454d418580562594566816b9dea1cd2096c02b01fe0e641ea80c113824ba4088d02d07b903fe1df8aa281830fb4328811101821a9c3a8802b17762eb407f8ba30f8640243064111805603045648651155a04443a88ac482231f0c3fd87690c1a044207fcb8d17de0eec19d83a6818300ac07f92fd0e221d8c3d580c10e6a00ac0b5812d204a15ac2c8416ba4f200ac306877b175104b63068ba481ff1d4432880ff153d04463538ab481831a9c0608751175d03060ed856d0996044401581510ca2266c0bd80c1170607ac39087250e221e743c987ab08fa1632088c0551716443c5ea40ff933605ec55180c11531024e049828681c314a407c400ba58e002c94c40a383a2442a049cb2306090246117820480c706ec20c405585c6005a029c21303e101362d885ad0d190116261812c807f02641ad4035870a34b200bc02b002e2b9402a8045009a2e541d7803f006a05141638b9323fe38d436e8b9c806b005c4f9803f00aa01345ca836700562b942b88913036e12fc59487a90f56404c80b8c8f172645547d88a9706d61aec9258741119607fc5ce8b9705622cb401a8e150cee196432b820f250218cc27e851326923c0a01fc055002e01345ca8367008a0ebc0158ae5173213c40bb8145173a00fc5c9404d8056005c9de8ae4808b005c5b7802b06222b9200bc05500560114026806306ca005c2b7805301221dd4308844b02d62a6454f803f896a15bc2c9871f0e5a1ea418a8317007e1bcc770409180a6005c03183ad09e2024404980ff07f9024e71a915513e902462788e35078a162c6cd92930eae19e40bd80df0c62199c11b8a99012240aa029c0170ade018c0c2856f075a13c402985930f521eac80787c315ce028c07f8a70802f018c5798571002e112c55140178eea028c278801717510246104901080c703842ac8571012240ac0b09369016e018c1e28093095e4a4c3ab80df0d15024654880911545024e1e285710b2619dc3d4866720264b1c0bd85410a5208dc04940e195ba2bcc048c3a91eb90136151804580aa00ac022804d01c24ef404840179c6a062400b8a00812301340158055008a03840488af30ade04440c2c775089629c2088c56f073e16ec4e640e195d23f5c0cb80e10eea0b92070cbb3078a077448e83b306ca27dc278801d0e6a132c6f686790eae366c94987ab1bde0b5c334866b0c3a061c0c280e10f2203fc54d8c450caa044426e404d80aa00ac022818d277a063402687750ab22a6a026c18d09e201344fb8365097e1cb45cf8681066d0636574839f0a523b8c577404d82f606243328b9e808b011402a804d077a14a49e081a4808b00ac02a804515d20244574933515b901160c6804d077a14a40d28045212a19920d2d33516f1065e2998bac809b15c4026418d95d22b7484593350fd60eec3c58ae70e6a169c577416b954638d454c40458e6a366c3da81890089028e815854d02c207841b083ad078e0b5c46582970f61024e5bc8c8f16e101163b4804480ab069c02a802b001e28940018a4b0ae20d8c59487a92026323c52183c705ae43541518a4e80ab003c0158a250ae24eec522404d8dee0132029c4bf139901368458b72808b2e7c45f8b70805700ac022804d04da1a9c2948055173e2ebc1f68bb30ada12d41ff404d808a00ac0268b9513e630445cc856d00a60ebc1308b9d097e164c3d4900f0f860632029c02b008a01344f98b6f00a6322c54b4053805601140268257172901360498c1101f24adc0298197009a455450089f5269a1f0a026c04d00a6065c95b8c1101f20d8454c8aa30f861fcc80b86bb222605aa049c9f701262ecc0d280a304c906960d28b7284cb09a454d41a581262ecc2b7805913ed024e4fb81a50146024a022c02b04ca0112136c6a7172909963538264808b069c13683630006003c4d79155008a2872136c02b04cb003c52242618dba188a12bc367059a089a117c519037e06f471e42298e1a38cc33d422787921c12102cd811b9206ec6b9409386ca0f4438b8093163e198412193b883bf422c825873483ab0d64117405387920b3481d404d8792491c1b0902b0146151c02692aa808b0f2438283ad0b0e4aac840926901ea084c9b480450f62465a015c053005607541f68b9c83ab014c0ea802b03be065454b41df877e014c0ea802b25aa41a45b782b106f1075602981a7801e29020cac0f30b0e1b4c4cd837b0322065411383f90592077a076c205185e16ac0aa854b0451014e015805307da0d941ea858b0dc603b496d4053834e095c0ea8053001e) (ReplayFast.packedGroup 6 0x92c07f84470c0e36cc18e838d1d15013e04c8111051e14ec04b815906f200fc21781eb009e02e208cc099012e10bc01f853b009e04441bc8159017304a405b80b90cf6034e35581a0809f0ecc01480f1092a04640ab804f03b2009446d9177060e418c3528db281330ecc04b8379007e04442178029026204cc07880cd01a6055c00088db03b20c1c181819316460a541cb83d30b0a1a1c34982db0da1025e29d806b007e14a421780ff012e07ac02d802d0fb608ec14540978d5601ac01f842f01fe025c04c40b984ca09b410e83bd03dd026679b8f0f1b323c6c13c8441042d025e9658f3c80b30ab43528d3a807f00a401f8135013202e404a809d0a52044421781cd012e0b740c980590dc6104416c8197061e06dc1d98219060e0a3c35286931d523e9c7da83331f7a1c6c9408faa85b3025404e806b024e046c16c916522ea15420e6c0290132025404e842f039a01ac09381210766086446d80ff06060a6c04f418d896606320e6c0990172025404e8111085e00a40cb828f19d60ecc10c88db060e074434982ef0735044629486a702d604441cd82c7075e10bc1f583cb02b20814107866d04220734102436586ca065a217c42f06ca065c0acc5ab0172033c1db815903e10fce1bb86410c863fe20e3c257063a071c17c404f87660fcc11591d3009d10be1b2806a88330df433e40618dc6018414542db876611fc12182db06ca4a6a20bc0951c390c861908c8f06fd09fe2b1827e881715d40bf84d487ff0e1c98181c08007000c3db43fd800648d21c6c00307190b5600182d4851f000c14742b380060aca035c00300d500660018018864b000c192418f8006063a1fcc0030c890fde00192e487c7000c8c343dd800633b21ecc0031a250f3e0018a3e874f000c5bd43a3800629321cdc003174d0e660018ab08723000c5e4437f80062f9a1b6c00317e90dae0018a6a86b7000c5ff435780062ef21a0c003171d0c860018c02863b000c5894319800629f218bc00315f10c560018b0a8623000c53042f980062fe2176c00314ad0bae0018bdc85cf000c5e942e580062f8a167c00314b50b260018a228573000c570429f80062e2214ec00314710a5e0018b688527000c5a2428b80062ce2143c003165509b60018ad884d3000c5a8426580062d6a130c0031571095e0018ac0848f000c554422f80062db2112c00316cd08760018a8e842f000c5b1421180062a82107c003178108260018c06840b000c5e241f58006303a0f5c003176d00de0048015006e0b7a085c52b22f103de25985af1fb1038e07b80f301ea057408580e3076e3b7a0efcacb068a282a0e6d34d1249042677881091bf907061bd8e94835701b421641a78006455455040fd8a661d32016c0031b123c1c6518ca508864e9c2208f051e0200b40d387db184e3884245850b26da13ac831929d23124a243758ecb1e1637f40358e430b46076417580fd136100b69488ee11b123c1c2208f0108863c149d383230e7e328c652906120c63b2c01682111e120a0c83392ad0bc63df431484eb0012188428341a79b123c1c22193a7092a3c120d2c56518c1065e29c80c10a72000c550931b0323000c2998bbc831b185c907412d802603e4939812d24e106260018444830f000c5d8418580062e249428bd28307000c68840e1802603820bac00316a208f45b640138a72000c00980c113fe009e0018026802714e4009414fa3264204096c37b1a11004e001812d176205d468082e3265e27fc1d2814f00262dec15c922e825b000c3a08bbd24962f140ba812d174d05d6951814f829e14e40b5c00315e1053e0a785c3000614e44ff40238006008a0a7c539000604741d28bb10e82492c5de8bc524521f8480787c3174e000c46582b11672323430b853b176d047600189fe80470db45c2401d8006070200bc37b2101002e809800a801f38d407c4003802e003c00182f901f1000e001801d0045004e0a7815509f204740098484829f16ac0c18385076e07c410e83e0823b161c0af815509f2057416440ed823a15a402ac14b029e2ad2015c54703ed003e00b822501da003c01582f90006003c525402b80aa00ac51340ed82ea03b207fc5330b5103b60768023075e0b1c07f80b9019e07c42e381598252055408fc02906fd03fe01180ed058e121c25a801715464c742b7905681db008c07f80b901da033c3ba83b703e2416c2d5814702aa047c0ac857103ea15c40118029096a2ca401287af01e21bec09482e705622f343248617167d056657a83e3160d047e07f8023019e0edc0f881550b5602e408f839f00520094078812902560ac42579364823f03fc01180cf076e07c40a380ed002e008c82d815881ff2a6c0b5822501fe0fb453840ff81fe29c43a884b5023d05ae9de802b00aa29ca0accaed10f614a4577411f804600ac0768a9f0ada16343da8769023e2a0202bc57300ad051626285da82230ebc0a240c1802e2e6a014c0c7042d003e0db800e804714cc011857103ea005a011c1110a520304011802924963e8c0d540c180aa00a40608311035615b453d910f162d030618881df15ed008e01180c100522b7c2b880550c4d03060118029018212d492a85410ae202f44e840c1804600a42d784b51e560ea484593630fd61e2c26180c080470e7c5188023022300a456e40238a52)))) (q (q (q (ReplayFast.packedGroup 6 0x14b40c98159150e2b4c5ab802116b105661a1815883272a145a68b4f15a20086010840a82b305641ce8acf199a0f5a0acca8d02b229ba024c4c5234e012404690e90a4614d40c6810b00f204820c6c11b229a123480841219e4611e409084672596027a085c2990536086a024c0490d56048435784c5234e14d423c907d20c6027a024c6af098a469c02484c5234e1abc20e86ab1a42042c8314159873e088a079c6d307720dec328899b0052031c163815901e601ac0c68c2b185e033c02980ab0a7a130c51b418d87c6064a079c0c7003219444cd80f30b0e4844291852d098a14d4401909104e643ec2d0812b0d5e0a8407a4179831a04aa0acc2c7056205e43f785310a5a0be4132815904c105e606380190da60dec1c2865113360b1c0bc80cf0242033414c82a121220c241b480f482f3266c32880c70342200c0bc863103461314261853c834703cc4cd812b094e116487d41a18a460b1c0c34179818e006407983ed1336194416388030342068c26281790255068e1bf820908060d6a0d0c2c7175d067616382b104ca000c8344193a6f608420c6c3b3005230bc0f8821300da45320bdc0c7003105d65448ad516aa0ef4817416785ae0d643d8830502ae198c97141598c2e12cc0ac41658ca6059421f84311bad05966e784391fa505861ec818682bf152c2a940c78a7200fa05ac27d018e02d423d82aa82bb0ec41fd40f781ee0e9a09cc33f05c904061d6810081ef0aec0c340eb8d423be202bc05703d5026e1d483bb05761d7a049c2450afa1594194815f01d6246a047d067011d015e353853900ae148c1f6852d177e29245d68bbb012619445d14093877e0d0c3e187fb0ed20e841868a9d24222dda02bc09b00ae0fb42918539149613340498a9f24222de407b8ccd061903de1a18349174a14dc5cc40938a72292c31683430ca22e9202bc3ed0a72006404d86d306f619448fa84fb133614e440184d91892015c5d48b9d068618b4551856524760f8409c85350d561abc20881b500ee36d45dc40579892266c0bd86d306f60e1427d85390ca2200c26284cb09b2015c5c9815d1532484429a84110126101c07b415d89b207a40a690910d0e394a04dc65107da2e7c29c8a451766148c9698bae81272ed45d08bab0ae6132c3368503245500c60ed803081171b8439140658bc20c1201bc03700ca1a9c0b5406580ca084401b82c7074e01ac82087e1201e022c31886c905460812045c03700ca084416383a702ba41043f0900f20260f94049806b05460a2c045806b056208141e285770d8e199c0b08159095e05941cd87c3041e094404d41658aee0f14363866705ae472495c839482c315dc1e286c70cce0a2c30b81eb0986058416b91c9072a0cc406f84231a8d05862bb83c50d8e199c145839b234e1f0c88f8421041d0576049803700ca084414582c7074e022c1d4806b075a0ac408283ef07360e2c1dc83cb040a15dc63c90410c621f84809900f0f861b1c107866702ba056430b852703d50576257809b884212cc0f54093806e0d8c0354065806e01ac1b1828b006e01ac16385af02c20e8c008816b075a024c0f882e902b601941cd834502fa3abc6d2815c80cb00dc03583ad012607c40a381f70a9a0a2c16383a70b5e30ac1ab808b05620414229827b211601943f382210f2634ec32a818d09c207ac107809b024e046c170409b8d56026a049c28b006e01ac16383a70b5e05841d18c2b06ae00440b5808b07520eb415880b7024204940658117018a03d41098167078e0b5c84587e90e921e243d9809302ca09ec18081eb072e4d142128cfb094d059e145839b068a05f4757815da46e05720b0c2c7247e0d840b083550242032c906815da68a3d341274037823a00dc0c741598f8e481a0abcf2320f2439201bc037027b084409dd155023900de09d83a707ce0fa4070811d05160e8c040802701820d2c7848d89054200dc8f0413b85060b3209bc5a31aea06fc71c413598da30540dc8c8481ff1afc28f80f880571b7400e401187921b4c00882cd005502e61cd85d7018100460088c110032160c18d927904620e6c1ab85d70ba60302024c6ab1a4100ae11386af0365004635380f90026012498f87f7005604d41d885870bee00440f8402b80921a9c07c801307920ec405c880301a200ac84040b98d4e03e4009804904624c7c3fb811d076203fc09d8011017200aa07fc23101fe4da209ac0490d4e03e400983c90762200c74b85c9210101261e48e2b0d4e03e4009819d03461f9435380f9002606740d1801900924da424290f706ba04662d780f59e12364c0df8e4c80931a9c07c80130346449c0ce823101ea05741098049003a0d7414586ab1a423874223809a82230a5c0ba828680230f249558011210103fe07d80c9079203440fc80f900263a7c1e1854703e649a40d880ff052206cc11380fb01f2004c356906d25de0a3414540ff87920ec40f080ff255642040a08011072e153474f40ff87920ec42a38555027a3a7a05cc3c924fe121204cc3cd03e638aa04bc1af064a3a2412c8e7c809f012c83540318756481c9c8831f0fc200c4809821503fe04dc100403f812e05640cb853b012e00fc088842f051e013c0f5809902324a046d984f503a502661d9906302ce16a2027c111051e14ec04b8379007e14a40279281246e) (ReplayFast.packedGroup 6 0xd8c0458b1502fe2d940dac105174206bc96e401b83ea310c3928793003614b46044051836606d450b8a69039a1d8c0288b64839b30c450b41c7869a2d920dac1b314d2303402b8b1508aa3d3a0d9c53903e9012602481b31cce110c73441b3888210fc73740638b46018c09b41b183be27820d0c345178d05069408333065e01dc0a081ac82a305cc05e80191c86037606e834d06960b9a06ec26506920a4a05ec0bd05920bb40a8836a817b0ff405e8246816703745598257016629e40d08257016629e40da8abf03622b0c0e38a2123da2e843e187f3202e48a40d941c784ae06d455f8c49036714b455e41b181ba2acc12b80b314f230640da8abf07ea071c5108c4904fe2af2059c1b5157e0374559825703622e8471a8c8f15861cbc80b80b324a24c7455340b381ba2acc12b81fb036a2afc0d88ba11c6a2b0c36f80b28363037455982570dc20d740d88a2101ba2acc0828f0f154e0d2c54441b184ae177c56180dd15660d741e3924906fa0ebc86a92d7152106860458aa681bb037456183bf034206c206ec1a1138e0e7c12b82c5036629e406e863123ed071e29c8256834306d412b8057034106d6291825683670ef40d8cd25138d068e90880e0834314e40cec19d1452333422f8ad4833b0064660872f0ec63d3c47b8b60832307a414087de82af06741d1819100060f541d282e324521fb43b4815707b506760b585c1041e0bc428f8356827b067401f813c833b00fc0704193875e00dc99d402b854600aa0bdc39f07520a7a011c023072105e602e901f22a505d615c8011152105be18b8011048d059e296841082cb3bbc1298edc82b305640b28f5904ea3db20b2c26f04ce3eca0accf991f9a09ac7b04157851603041a3818681db03ec070405581da0154552414d8ac63b3a09acfff1fee18f47fe412186860d241c840b9874602e41ab411ba2aa045a05ec14d05d502ee05d80bd1521045e04d811c8217026c077c0270239026e04d86a7030d026e08b810b074e046c10880ef0746026c328839a8237042c1d3933502160e9c82087e90e920e7c35380f706ea490a08bc6a7021603dc2d7806b1df5042e35383ed0dc6008407ac28f1dfd03ce1cf86c10fda1da422f828a81e30bb41a3829c81ab008481e40318aee00c2063c26106b6027e0a6939080b71b8c2c281d480b33bcc371402f89de1012016c1c90c56294a010c059005a13142bc9211004203cc06380fb0a4614b429a809f01aa025c02d802f02360bf40c685a10d5e1a5c19980e5894a43ea017c173014a0a047228e4b1ac2391c01785f3215609c40858e3e814b059432986cf1135016e01684c501aa025c02c80c7242214b40b985350a4603cc940805b014a1abc874818d0032111c0788235094a01e2052c05b085600843419281005a016406392110a5a05cc29a852301e60ccc25280a50032111c07a405ba50200b426280d5012e027c01085350a5a148c02c921101e6031c163842d25e600240368235003203c402d83330d2e0392078c1730d5e30a42f340d5813e008401685df0a6a148c02c84c5242203cc06382c70b5a435c02d86af21d205bc808405b8a6a148c262805b250210b4979833301e21a5c2a2405b8a5a14d426285790562432c25380190b42046c07886ab1c3a4a440d4805b02e9027e010802d0bbe14d42968523098a15e407980c7013e16b486b85cf0822432c00484a50b4238743579260813f14d4296840e80b300b401083b305ae14b429a8359213a016420a916900960c2202cc02105ae0d6484e802d0a6a14b429183b3098a15e490880c700b20a6c18484470c4a44cc971842d2001016601684c500420b5c1ac83b32422031c04f86a300b20c1204fc01906b214d42968523098a43a40c680d501ca453408b809e81cb18248ba92f325c6024206ac371013d025e29a85790d56186c0af92a680f33a2c03c8d9280ff103409a407983723932030ce890372392a027d1790616178c02740499ace35ac21e8d6c805b0b1c010806b06b200b414580491de61b8c2844049805a01ac1d98021018e0124067829902cd0126010806b06b200b416b83b300920c1435290e480930b1c010802d00d64a041ac80490986418c8af805b03d501260958fa1093a1b8c7878d9904f23cda016c06b004203cc1638127023605ec0ce82fd06b23bcc3718f0f069a061a010c0f3004201ac0ce802d234e016406a804908de1ac40904049858e031c07980210092067401691a700d6016406a811b07c6346403085270966071a030c09701c9016614c829b021608b4115809f0a62104a016c0f3018e00640108049033a0b1c1f1806b024e049426181c700b241b404380611b121ac4831822b005a016a030c07902ad00b624880c701e6008403582c707c6012409381250986071c02c849320da00a446d802503ca0184016909d21fd018603582c70d3e1ac435786d107a60bcc0304059801201fc02c807708520c947408d751d061ac42208e8880ff0ecc94e92ad22c6418c63a405980b61ac49d14049804201ac1d982c701e6058401480c7056230ac9058c2f019e07c40ad80530a96047c02481270986156c29e842924b6016483482f880b30f8c02c86b10d5e112202cc3b31b6a4b2c03f80588093482c1d980cf03e2056c08f81788043031c00c80f3058e0ac490880490a46)) (q (ReplayFast.packedGroup 6 0xc0ab818680070844077806b0136061c1d5800302e20f6c3b1811301ee0ae41e782230681016e02d926481771934359409f806e0474806821d03f64a8c164809f04be047405d80d90205027e161821c8063026c08780310232027c5764119813606dc28f83248063026c08780fb02fa04641fb803106d904660db809b00d60c92038c0cf00e1043e1cc817d063104367d38fab02ee36f2084cf1d1e26055479441079bc205dc7f34103823a05bc0408d5b25de4bdc7198df3056a052a052c0a506fe0cfc173408f820e023c260810d020605d41f180fb0212389c6c4801901020b14132410981f603bc081818302ea0f8c083808f0562043c08c846b021104661f18277008600640a885a30a3a200a087c00901f60edc06891e10211040e086817507c6041c0478e21020611ac6c4410782ea0ac408c83e3021a3c14083810e823314d4047410d81f603c408c4107821a041c13b8e20823303bc1b4408f836614b408c81750032020c0fc82b1026a023c10041b382ea006404181f703f203ec07781b2821f3c140878d8883ef05d400c8083058a07fc0fb833903f214b494482c316ae08060288d8a83ff00b40d082bf0169068601681a116920cfc59f41a18c5606820fcc0fb02ea029a0fbc0f107c5004e00980f883df3ca40ea8f12824304846c58d9102aa363204bd14f012d05d60ba807d81f60b1403e4175a2b203c609e80f0826b0b0c15e82c5164904ae16a822f219209a2090c1211e2a05dc78f4121831607547884119858a0b0c5ab40978fb60cca046c5290b9d00860f785350dc2008426291fd0a4616bc0468175026a432a046c1ef004214d426286e1011a48ec8fe85230242046486b8097081e017c30484a1085a3ea409541198a72006436a82a30d3e05cc08c4135867a04d20bac4c5202247f207ed06d01fa4832042c08501060a720a5c14b02e905be8aa816e83eb004c29280f883e7000c99a41f18c1235720f7c03703b507ae79191d921c9073622381cc80fb01f44fb41e980d6062200dc61700350756220801a810b021400d41cf897a006a0e4c43f0035063621e801a831710ec00d41858872006a0bdc437003505de21a801a82ab10cc00d41278862006a092c4430035038616b80e08243049c0c6411f824a4402047d189011d014e1da805281270554049405d80ba454a017c1cf005d03ce1a680b586920d0c59e402d839200b451a403d8aca43d401e87b880d7148c035811d02ee047c16285270036132425e81db1ded029609080a480d701ac01f811f01e60062035c52902ee0a3c145806b0672061c04d800302ee05ec90f406b82ee0a3c05a806b03160c440c280dd0419062e04d80b502af055c06040db85660e9a05ac0db016a0d64291818b073e026c1ec91cc8317148c08fc177030d036e29180ee816b148c077867f01b625042c086d906f602d41c2868681b7148c04d8529016a13442c0817703aa076c12192d92052036c0c540b58a4e02d206dc28f07c63e5c30b80c784ca09b406d8286816b07a435581ef0a4614a40f48177016a03dc2d781f4816b05dc29185290cfe147c063816902b60ed437581eb099207bc00d84d1023e033c05a82f7004a42742148243227e43e41478db2818f006407980c683df05dc0ed41eb82ee076c0f781f109a2090c0f485290a4605dc0f581f283eb3e6402d83e283e7042c02d92170e1a016c147826502c241a20f5c5e500b607aa0f8c1ef0a52148c0bb84b103b60a3c1f18f9a83df1aac0f441eb851e0f8c7cc41e989a219fc27b9259070a0dec12192091a39076e165802105a1063e0c7811c83b314b42cd859722e1074e008852302ba06ba041c083003507361f98fb306ee18f47db405580aa0b040d441c78966006a0dac49f0261012600d80490faa2fc20cec651080205120c8c009001a0dcc0d6418b8a4e006a078c2bd05860a1a02ac1b700a903861ac9076810f021c00d40b381ba03c418840a5859e0cec176405f88e2029400d4051880e006e028801b1755015e1e28030803707ac00d819d01c2015c059808b00bd006e00d819d03d6038402b80b300bf14b40c8401b80be0a8c0c5801a80bf07ac07086e10032071c0828ba123621cc437c817d039a03841b1818b176a06d402f8b5e839b14b40f541c7833a07ac0708057016628a4407852d161d067602b90bb0165062e29181ea81c314e4070803723fd038637081ea80af07ac02b86e100a22eaa02bc051175603841bd91bf2476015c0c580a91e7a4c547a08eff0c7e1ac479b40e1a47603841d891c307e2062e16682a11e790386028923b14223cf42d7900705423bfc1618b5480af014420d8baa80a301440ce8bb901c2015c57540e193f207ac0e38a4701c202cc82391ed204e062a0e3c9f9036e07ac1ea82d11666029c36d850e838b0c9c0d9c3691b1106761578051077e34944f140578b8627e2028c1eb0a7207ac02b85230339006e0fa852d036629a46068c09003631245ed401b981a06cc534801b016601445fd839f03ea0ed40e282d706b214dc58a8f4f0e5e405c0e3814718d20c1a0e3c1c70c7107161da839f03ea15945d0818106860f840a381c506a61d9497c4051981a06cc534801b016607d42b280111d3e057458a814717421e8c2ba83c10c6e0d145b2401b836629a460681f500a22fec370801b17b6) (ReplayFast.packedGroup 6 0x129a05ac0af00060474010810106c603ac05440b1804602bc00181ed023902be01180710006047401f821107c60eac9028763002205841ed818680e3000c08e8021076e01c204fc05b0dc5008e3558003023a008404f80230d623e7a04fc28b056e0e9a011c0230422027c01980af0d560ce48dc8003023a4cfc0588ed10c823dd48958f768163099c1438285063d02be2d780332372000c08e80211d92008c108809f00223eec7bf86a10d2a1b7412a8fb91e7609b411785d50c9617f418983ab18f218cc11f4023813e00cc8dc8003023a00841d885af267602bc19c80a90e0a1a8434a8ef91e7602c47648f7f0626008a058c1f7051502be2d78033237202bc05a86ad1f2602c47ba40b59ec23e1c058c253051502be001811d00423eec3568f988157021419281af0d5a3a9204fc0332372000c08e802101ee3b2400880c7013e09543558f82813f000c07b811d0042023c3568ef08137009c0358211013604f41d3409b802241043f0901301360c8418a409b80220f6499a403380660a2a01cc0b7019e0c7c108403380060474010803301a5009e023802707c60a3c01c8186811f000c08e80211dfd02160088003023a008419281fc81031f54004919a808f000c023407b8b5e046c2998248808f047401f8021011d009e008807a8027008402080468023045c001c0030032004409e80f1010a4b42008c1e901f6000c00c8013034d000e00181fb0101000e0088187004e004466881b7014a0d2400183168103004407d809b031200460d3802701f6063c04f80f9036e004401b80ab064a06bc0578e7f05861b740958081073502be008816a813f027c0d381e9015700dc153409f804e06dc28f80b8810338d409c4037813e00dc04280fb0102157a04fc535006d021629c80368103027c07d808500260064041808101f214c4077829318920892042c527013e14a4042409f81f602d40fa8018813704740d3811d07ba047401380ed003201ac07c8187029617fc18b4093899616f2047c6e301b101f60938106808f011c099407b87ee0fe418a4069804202a2033c0510449005e02883568007005c95180670136063c00186e280cf026c008813b013d013e36e86db051d007e3ed8108801f007c08e91dd02da00441d6804f0a461b848f58a0d001e2752027c04f0a6a0472027c11d0ab601443708f1a803f0474929801923ba05b48e1841b0022275c50c852323e6074c29a80f90ab601440bf8bd91d71005e00f804f034615f42b2812d012643d41f080cb018a075c00b404f803e03b40ca811c803f007c085801f034a01ec00f81a502d2056c29b83b5237e0064057804f00d212140cd8067002201d403e808f01463b844ed825d1b11028e56581b080fb019c6c380b5014501a6057801f034a05a429b83b5237e159400881e1152601a406b85f7194202c4286404f803e00440578067009e2a4c29f404f834a0bec17a82ff02d2056c61583b5237e15f424285e92016013c29a92cb024201dc0cd407b804202ac0ce401f8032007c03d807d016b14d404140af80220b4203ec0fb00ce004403e8d87015e15ec16940af86d2362404cc0f3034101ee00c801101ba007c03e807b06d2076c778407b829e01ec06880c9013101ee008801f00fa03ec29f401f829e006400880db003e008403d80dd028d01ee0678a590196008400880e7015e01ec1b480b51de1007e06d814f0022007c068853e803f0474033856501b6053c00c8011015e0da405192df00d2433400f820b02c6434c1f040a3823a004405181df03d60a6477840db829e006400880e301b604742b2819713c227740e280af13be2a4c1db80c907c209041e889e7182603fc4f241c58022036c0a780d11525065e29a808681b7038c03d82b1029e033c0a280da81c7053c00c8197019e039c06dc0db01c5039e0678a59019600442b280af01ce0da46c480b583d602d40d041978032004408e8067032e0edc2bd81c5159606820cbc0111525053e008814f032e401c5498197200e053c008853e832f053c00c801101ba047403e81890e2e01ac06f80f9032e31240e5856705be14fa0cbc0dd0526065c17341cb844a0d6c0cbc08109721bf20a7c1970135051e778865106d1039e13b820b2326072c1f040698aca15f40a7406780ce01a4344911921e9019e2be91932102019c1bd91e081c700440c340a38346006490883b7064e277c80380c901a215941f0824107a2279c0a381f913fa039c8c985d30a422774071921113ca014405141f98d7e4b4c4ee8c2b13c907de12d82671ea1041e0838fda83df0dec8f241b38b3e040a0cbc021025d060e6b6817b1ad105d67248e4b024a35820b8c17502e207240c68dc482eb3f046e181d51f9105c66df81251f8501867948061030a144478f416f9d76072475b415180a23c4a0a5cf4f073e404c3b09304824f052c09381851ba5052e6ed81c91fa9046608c8fca826b366478d81771e4d046e6f58fed02ee3f8208ccdc703923f12010c02103b502f60f78d8e814302f40e388710142363a05ec087035102860db80bd0b3e02844388d98814306dc05e8083098a0282089cf1b1e62049c793410f804245ca084c32d0a2e0932081c10902063c540938f1e820706340bd8f1081b316bc07b8fba80b7000c02d868106be0cda02dc1970007016c05982110236))) (q (q (ReplayFast.packedGroup 6 0x378a033c067024a06147f440679fde062c7f2406180723cf202ec0471e41015e01980590ac202d41ef85b1081d004e0198077018603140db8012808f3cf401c8d93008e072479540538d56008a023c079008e353469485dd043d011e03c8cbb008e122c78b80671976031c831849509261f6c2e780810112023402e4047808e021c03c8fdd20f63ae40168019037a1ac408c4047809e021c03c8cbb00ae011c04a86eb0492018402940479976173c02384e50ac1015e83180790936126402b87db0b9e020404484ed22c601767b68e371ff23e3c7fd8e7300ba40840744057810e01e421392f300ae458c02982491ce606e4760408780f237446f185dd081e104c00480570fa901e604380791ba1031e628804f0916139a046c04f091613a203cc0790c261f6c6d68c371976418c8b185cf1b4602246b7804709da1394027849f1bd215846af80e909321cdc0bc8de6810f32ec0928f1700a6021c03c87db20c6458c2e7804709da1394062808d1ce10316027848b016102360928f8d1da23fd40748737203e0c8a03cc0530a22458c03c40538032014c04640c380660164879848b0162006402990b28183060c6b540bf80424432049c029014d014602880928173062c0bd8d6a816f3fac0928dda816702cc7fe40b5808e016427280b081673ffc31f8fba815f02bc7f58fd503aa376a057c0af02aa062c6e940b180561582057cde502ee3f7a03fc07f003102ae7828f07031a3c02052cd7d1af206346bf403d8c0a08e4006803c8027050c24a85150fc9000e001801300e700b40534013838e00e400886ab20ce02f2001c0290042111c0018027085a01b403981308007004c35580028027004c8b5409f8042461419e8130800706cc001409d83a6000a01ec03d0005026e0ec8002813304bc0014095829a000a047c1670005022e0458002810b0574001407b82be000a038c145000501be2a7800280d7106c0014067a6da000a032d1c30005016e87a800280b3165c00140578a36000a029c52f0005013e2bc8002808f158c00140458dc2000a01fc5a1000500e62cf8002806b167400140338b36000a018c565000500b629c80028057000c29a832a8053131400140278a46000a011d0e90005007630c8002803702640164017a00e000a008c52d0005002e29a800380360044001816b040a002c02b82108017007400b800b004606dc001811d0a0a1fbc05c401d830e005c00881568037005c008815700060474005801b02a6061a00dc00b00060474010819f00d6008c0db8017014a00440d7832500060474010828f06d23a9200bc023036e0044001811d004200cc014828f0036005c1f1802700d60c9475240178036005c33280751de5006e00b8003023a002c01884090052033c015917900660a3c00e80210dc63ed47d380450036019a00bc003023a002c01880cf002e014a013c033004606dc008802700d606ba014c6af06b200cc1478029004d00c60198023036e0044001811d004200d4371809f006201ac0278482806b00cc147808e80670d8c001811d004240340058101007207040198385213a44cc01a8023007e05f41cd403f803a000c08e80211cfe3a2431f8e8c8073000c08e800b019e00840808385213a403401a8023003a00e40188e811cfa3a24131828a8073000c08e800b004240340668101003a33ac8368dab066a104c090403586c6002c001811d0042040401a81c1070e0ecc15286250c4244cc1c2900d004606dc00880a9007204a403786868073008c0db801121e206bc001811d069e43e201ac003023a00e40054033802205aa015c00b0766000c08e802105521064032836e805301ac01181b724ca021200bc00b000600a408e400b8066061c1d3801102d600ac102800b002e0842005c3a903ba008c0019041063e4e443f080bf0292002a00bc3a70006047401083b10b5e4cec00b85010409005e001908b0fc2404c011801102d60e6c0be83a9036e007408e802118f208f41018631041e037c2cc851f002e02e42ad8fa50c7e3f72019c3a7002207ca011c0190006047401f80030b5e04740108efb01ee00cc00c8003023a0d9c01084870a520ec4001811d027a00847058023022100ce0198019006a016c02340358422000c08e810f027a0e9c06090410fd21d240618289051500ce00c83650006047401f809b05160074001811d004247fc01982290cf60eb481d809d012a0e1489286868067092c07e85ad075a40ec351803480470074001811d0042008c125906d0b5a3df4004823302b1008e00e8003023a0084386867b013a414c00d8f8f1f66096c7e6401d8046181c001811d004200cc02c8d4700e21aac00e407190461a5411b4059a3b2008a019c03300b202cc3588003023a008414786ab1f3d016601186070006047401091d9268638749408d470cca1b8c19a80230c0e000c08e8021051e186c2ee810c806714a401186070006047420b853b0fb600fc355807a8047008c01980710706000c08e802106c61aac0544023806601c41c18003023a008401180ab00b203d2055c01100060474010802707c60a3c03580aa804704f40114071804601c405780b100b61b8c0478165051502c60578193004502be05780b501621ab400e40b1816a02c401180af075e00cc001811d004203541ff81ef0246045426992cb08b6) (ReplayFast.packedGroup 5 0x448b1801b003a007a017c1991d25007e00c887100c5007625284108037007c02c801b001600741e690810fba00ac2478056803b00b4005801f005201640179163004e00744018063003100be02085ea803f002c008806f00160044124802d0016004400e80410096019a00ec00b011d006e00d81e507120e3c0f18027005a007c0d68075003a0cba00fc389071e0cc400ec6971991006e005801122d200b43b78381071e0c0c007801b1945003e0058027002200bc2e7801d008a01a40218037001e002c00f8086803b00bc0228069008600dc007802d004e006400580110faa012400e92e2803f01140348043006e4c7c007802d004e006400580f9003e070c04181cf1bc1007e0058027005e01140348043006e003c01680190022021400f81730093071c502402f808a01a4021800f001601f40228069008600dc0168019005e118c048402f801600448b4804500d2010c01b800f005a009c00c802f0096408c20a86b300920214035804c809305cc85c83ad22dd010e0058072806f0114016800b006e02a401080a6806f00b404e800f0016004401b817300b9003e022802901524d1c0078045004e00b41f791eb079206ba01bc045004e00b40458105035d003e014802d0016029c0228011005a002c00c80a90052018c0248065006e010c0079329023e011a024c00b008a004401680270032018c375802b02e60eb41f7838900921a9432f809b091602ba024c045005a0064031801102e60eb41f78385001602a499e92e1247a011a009c02b081a004a017c02f009228140dc81bf030a3aaa024c02f00f228140dd8d7f02f635ea002c027000900be06080551cda0614737400580be07c40029145005e1abc040402f802200148c48011005a0014024802f228a016c033c019251202840ba405f805a00440028049005e451402f86af00bb00640e3805d1b1d017e00880050b9e01ec02784a2805f45a40178393076a038202ac0c1017204947354049804e0014008802d0077200c208400580220234010803b00be144428b8d5d21e607c403b87db009e01c400285ad2166022401690d90322012404c8c3b0d5e0d7411a8067003201546ce81a88133008403881410716026401a81b48133008404ac4470165022601d805f0a2202340108071011100ee046802103a243e401d809903a203942888102811b42f40e380bc811300b40d74087814a05bc0ea81251d69020604380b7010206146f240879fe23f9c0c58de0810305ec05b40799b8637040bd8dc480cf00a4018803e80bb39240df8f04808f01740308047030a3caa023c0470d5637aa023c061008e019c6ec8ddf02f6)) (q (ReplayFast.packedGroup 4 0x1abc01683590032028472940038036002c0168019003e0014001800f006600d400e802100da449405581bb1c8a3cdc0c68f30801f00ac0028003003e00b400c800f0016009c0088013006e008c01c8030806f006401480f9030205fc0368097007a12548c08aed015a014453a403180260014001801f005a006403180370047328c0de8c148027004c34b80228027014c009800b000a006c0168019000600860b881bd038e363a009c00b004e007c3ed80050666014c0158003005a006400d8011006200fc0108012807f01b48ba81cd035500c60d585b9009e078c103899b093e12049aa401381f205fc0e18aed039e0542002c00b003e00b4009907b0009000e00f802d0032002c0138011000646143ea801d005600fc0f092e3026d00760058027003e1f6c34d83330faa46140168019001e0044018803325c6027c2d1801d140900fe00186ab009e00fc01cc01f0016009c8c2802d0032018c24580408007007c01680190036002c001808700c6321401bc02b0066016401c80270022122c062809b027e193c05d4003801600b404980370016000c75f818d1d85000e00580031d7a0634744403780363a0a00fc01b0016007c01b80390269010620f809a806f00b40058092803f006c00581030d56044a00ec1cf0145006e0058027005a) (q (ReplayFast.packedGroup 3 0x4401680270016000c002800f0066000400480610542472c2238017085a4b8c00a807f000d00260018005005a002c0088027001e16bc0234001804e002c00280010006005421684930d5e1ac404a4001804e00440058033000a00b4001800f00b2000400480c509ae16fc2d884930d5e1ac431280b28013079c0f081e500fe4b8c0124001891600340048ac7000202c2007c033005202fc0d586050b7200341a8800789ae0312002c02900061ac400580050086458c0904005800a000c34f800700521abc013802f01f1001601480030d62002c013802d0022010c090803b0052004400580030d62010c090918900b6) (ReplayFast.packedGroup 1 0x100061abc358800b004e00440028f311e6e06340928f1b089e3662002c00100061abc358800b1e623cdc0bd8f268003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28536 : (runProg 6 (evenMask 217) (s28536,get4 s28536 0) p28536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 58] [12] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h16 h23 h38 h56 h62 h64 h80 h84 h87 h102 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u62 (R u45 (R u38 Z2337 38) 45) 62)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u62 (R u56 (R u38 Z2748 38) 56) 62)
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have good : Claims4 f s28536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3975,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),(R (R Z4825 u23 23) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5737,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2602 113),(R (R (R Z6941 u16 16) u54 54) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z158,(R (R Z4136 u23 23) u87 87),Z158,Z158⟩,⟨(R Z1091 u87 87),(R (R (R Z5074 u23 23) u84 84) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R (R (R u38 Z1945 38) u46 46) u54 54),Z6218,(R (R (R u38 Z1945 38) u46 46) u54 54),(R (R (R u38 Z1945 38) u46 46) u54 54)⟩,⟨(R u124 Z3032 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z357,Z4326,Z357,Z357⟩,⟨Z1353,Z5253,Z1353,Z1353⟩,⟨(R Z2211 u44 44),Z6462,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3351,(R (R Z7434 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨Z522,Z4536,Z522,Z522⟩,⟨(R u93 Z1487 93),Z5442,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2420 109),(R Z6778 u64 64),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3656,Z7576,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4027,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z883,Z4911,Z883,Z883⟩,⟨(R u103 Z1796 103),Z5984,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2713 113),(R (R Z7071 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z189,Z4188,Z189,Z189⟩,⟨Z1137,(R (R Z5110 u23 23) u87 87),Z1137,Z1137⟩,⟨(R u103 Z2022 103),(R (R Z6304 u16 16) u80 80),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u124 Z3089 124),Z7320,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z391,(R (R Z4379 u23 23) u87 87),Z391,Z391⟩,⟨Z1394,(R (R (R Z5313 u23 23) u84 84) u87 87),Z1394,Z1394⟩,⟨(R u108 Z2273 108),Z6538,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3451,(R (R (R Z7456 u16 16) u54 54) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z554,Z4675,Z554,Z554⟩,⟨(R u29 Z1505 29),(R (R Z5522 u23 23) u87 87),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2485 u80 80),Z6800,(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3737,Z7643,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4062,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z959 u23 23),(R (R Z4966 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1834,Z6038,Z1834,Z1834⟩,⟨(R u56 Z2850 56),(R (R Z7189 u16 16) u80 80),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u38 Z265 38),Z4215,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u56 Z1219 56),Z5152,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u103 Z2061 103),(R (R Z6338 u16 16) u80 80),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R Z7383 u54 54),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3182 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z446 65),Z4424,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1418,(R Z5342 u84 84),Z1418,Z1418⟩,⟨(R u45 Z2303 45),Z6593,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3501,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4754 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z5572 u23 23) u87 87),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2516 113),Z6830,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3800,Z7689,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4095,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z997,Z5007,Z997,Z997⟩,⟨Z1857,Z6130,Z1857,Z1857⟩,⟨(R u124 Z2987 124),Z7245,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z302,(R Z4268 u84 84),Z302,Z302⟩,⟨Z1304,Z5217,Z1304,Z1304⟩,⟨(R (R Z2159 u44 44) u46 46),Z6392,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u124 Z3309 124),(R (R Z7412 u16 16) u80 80),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩,⟨⟨Z497,Z4472,Z497,Z497⟩,⟨Z1451,(R Z5376 u84 84),Z1451,Z1451⟩,⟨(R u109 Z2328 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3614,(R Z7517 u54 54),Z3614,Z3614⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4788 u84 84),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1632 u16 16) u64 64),Z5642,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R Z6862 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3873,(R (R Z7762 u54 54) u64 64),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3983,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z773 u80 80),Z4837,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u38 Z1729 38),Z5773,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2613 113),Z6947,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z162,Z4146,Z162,Z162⟩,⟨(R Z1118 u54 54),(R Z5078 u84 84),(R Z1118 u54 54),(R Z1118 u54 54)⟩,⟨(R (R (R u38 Z1950 38) u46 46) u54 54),Z6242,(R (R (R u38 Z1950 38) u46 46) u54 54),(R (R (R u38 Z1950 38) u46 46) u54 54)⟩,⟨Z3043,(R (R Z7301 u16 16) u80 80),Z3043,Z3043⟩⟩,⟨⟨Z365,Z4343,Z365,Z365⟩,⟨Z1357,Z5262,Z1357,Z1357⟩,⟨(R u108 Z2219 108),(R Z6490 u64 64),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3359,(R (R (R Z7439 u16 16) u54 54) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z531,Z4563,Z531,Z531⟩,⟨(R u93 Z1491 93),Z5459,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2424 109),(R (R Z6782 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3675,Z7585,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4046,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z908,Z4927,Z908,Z908⟩,⟨(R u103 Z1809 103),Z5992,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R (R Z2783 u102 102) u120 120),Z7084,(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨(R Z193 u84 84),Z4195,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1144,Z5122,Z1144,Z1144⟩,⟨(R u103 Z2027 103),(R (R Z6310 u16 16) u80 80),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z7342 u64 64),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨(R Z400 u80 80),(R (R Z4383 u23 23) u87 87),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1403,(R Z5320 u84 84),Z1403,Z1403⟩,⟨(R u124 (R u108 Z2278 108) 124),(R Z6552 u54 54),(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3456,(R (R Z7462 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z558,Z4707,Z558,Z558⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R Z5531 u23 23) u87 87),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u49 Z2498 49),Z6807,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3758,Z7654,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4070,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z4972 u23 23) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1845,Z6054,Z1845,Z1845⟩,⟨(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R Z7194 u16 16) u80 80),(R (R u56 (R Z2866 u54 54) 56) u64 64),(R (R u56 (R Z2866 u54 54) 56) u64 64)⟩⟩,⟨⟨Z281,Z4231,Z281,Z281⟩,⟨(R (R Z1248 u84 84) u87 87),Z5177,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7399 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z460,Z4431,Z460,Z460⟩,⟨Z1425,(R Z5352 u84 84),Z1425,Z1425⟩,⟨(R u109 Z2314 109),Z6608,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3531,Z7489,Z3531,Z3531⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4761,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1582 93),Z5593,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2520 113),(R Z6838 u64 64),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3829,Z7706,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4118,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,Z5020,Z1001,Z1001⟩,⟨(R u108 Z1861 108),Z6156,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨Z3011,Z7251,Z3011,Z3011⟩⟩,⟨⟨(R (R Z325 u23 23) u39 39),(R Z4275 u84 84),(R (R Z325 u23 23) u39 39),(R (R Z325 u23 23) u39 39)⟩,⟨Z1323,(R (R Z5224 u23 23) u87 87),Z1323,Z1323⟩,⟨Z2171,Z6406,Z2171,Z2171⟩,⟨Z3319,(R (R Z7417 u16 16) u80 80),Z3319,Z3319⟩⟩,⟨⟨Z502,Z4487,Z502,Z502⟩,⟨(R Z1460 u84 84),(R Z5403 u84 84),(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R Z2381 u102 102) u126 126),Z6755,(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,⟨Z3619,Z7529,Z3619,Z3619⟩⟩,⟨⟨Z671,(R (R Z4799 u23 23) u87 87),Z671,Z671⟩,⟨Z1650,Z5662,Z1650,Z1650⟩,⟨(R u113 Z2557 113),(R Z6875 u54 54),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3877,(R Z7782 u54 54),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3991,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4849,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1760 u102 102),Z5954,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2617 113),Z6953,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z166,Z4152,Z166,Z166⟩,⟨Z1124,(R (R Z5088 u23 23) u87 87),Z1124,Z1124⟩,⟨(R u103 Z2008 103),Z6262,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u124 Z3080 124),(R (R Z7305 u16 16) u80 80),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z378 u16 16),Z4367,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1368,Z5271,Z1368,Z1368⟩,⟨(R u108 Z2224 108),Z6502,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3397,(R (R Z7444 u16 16) u80 80),Z3397,Z3397⟩⟩,⟨⟨Z539,Z4588,Z539,Z539⟩,⟨(R u93 Z1495 93),Z5498,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R Z6787 u16 16) u80 80),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3708,(R Z7622 u64 64),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4051,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z931 u84 84),(R Z4939 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1819,Z6000,Z1819,Z1819⟩,⟨Z2787,(R Z7090 u54 54),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z227 65),Z4202,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1201,Z5133,Z1201,Z1201⟩,⟨(R u38 Z2041 38),(R (R Z6316 u16 16) u80 80),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7349,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4398 u23 23) u87 87),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1409,(R (R (R Z5329 u23 23) u84 84) u87 87),Z1409,Z1409⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6570,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3463,(R (R (R Z7467 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z562,Z4738,Z562,Z562⟩,⟨(R u93 Z1529 93),(R (R Z5537 u23 23) u87 87),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2508 113),Z6818,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3762,Z7665,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z88,Z4075,Z88,Z88⟩,⟨(R Z988 u87 87),Z4979,(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u108 Z1849 108),Z6070,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2934 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z290,Z4251,Z290,Z290⟩,⟨(R (R (R Z1252 u84 84) u87 87) u120 120),(R Z5196 u84 84),(R (R (R Z1252 u84 84) u87 87) u120 120),(R (R (R Z1252 u84 84) u87 87) u120 120)⟩,⟨(R u109 Z2121 109),Z6358,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3258,(R (R Z7403 u16 16) u80 80),Z3258,Z3258⟩⟩,⟨⟨Z478,Z4447,Z478,Z478⟩,⟨(R Z1437 u60 60),(R Z5358 u84 84),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u109 Z2318 109),(R Z6680 u54 54),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3575,(R Z7496 u54 54),Z3575,Z3575⟩⟩,⟨⟨(R u108 Z600 108),Z4773,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u93 Z1595 93),Z5602,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2526 49),(R Z6843 u54 54),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3852,Z7733,Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4124,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1005,(R (R Z5059 u23 23) u87 87),Z1005,Z1005⟩,⟨Z1867,Z6178,Z1867,Z1867⟩,⟨(R Z3020 u60 60),(R Z7267 u54 54),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u103 Z333 103),(R Z4290 u84 84),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1330,(R (R Z5230 u23 23) u87 87),Z1330,Z1330⟩,⟨(R u108 Z2178 108),Z6426,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3325,(R (R Z7423 u16 16) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z507,Z4510,Z507,Z507⟩,⟨(R u29 Z1471 29),(R (R Z5419 u23 23) u87 87),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2386 45),Z6761,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3642,(R Z7556 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R Z718 u80 80),Z4812,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R Z1656 u80 80),Z5693,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u49 Z2577 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3881,(R Z7807 u64 64),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4011,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4888,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,Z5974,Z1765,Z1765⟩,⟨(R Z2652 u60 60),Z7057,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z178,Z4167,Z178,Z178⟩,⟨Z1133,(R (R Z5103 u23 23) u87 87),Z1133,Z1133⟩,⟨(R u103 Z2015 103),(R (R Z6296 u16 16) u80 80),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u124 Z3085 124),Z7309,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨Z383,(R (R Z4374 u23 23) u87 87),Z383,Z383⟩,⟨Z1381,Z5297,Z1381,Z1381⟩,⟨Z2241,Z6518,Z2241,Z2241⟩,⟨Z3422,(R (R Z7451 u16 16) u80 80),Z3422,Z3422⟩⟩,⟨⟨Z545,Z4655,Z545,Z545⟩,⟨(R u29 Z1501 29),(R (R Z5515 u23 23) u87 87),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u108 Z2467 108),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3719,(R Z7638 u54 54),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4056,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z944,(R Z4947 u84 84),Z944,Z944⟩,⟨Z1825,Z6014,Z1825,Z1825⟩,⟨(R u103 Z2830 103),(R (R Z7173 u16 16) u80 80),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z261,Z4207,Z261,Z261⟩,⟨Z1215,Z5143,Z1215,Z1215⟩,⟨(R u56 (R u38 Z2046 38) 56),(R (R Z6328 u16 16) u80 80),(R u56 (R u38 Z2046 38) 56),(R u56 (R u38 Z2046 38) 56)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z7357 u54 54),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z429,(R (R Z4404 u23 23) u87 87),Z429,Z429⟩,⟨Z1413,(R (R (R Z5335 u23 23) u84 84) u87 87),Z1413,Z1413⟩,⟨(R u124 (R u108 Z2287 108) 124),(R Z6584 u54 54),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3489,(R (R (R Z7480 u16 16) u54 54) u80 80),Z3489,Z3489⟩⟩,⟨⟨Z567,Z4750,Z567,Z567⟩,⟨Z1553,(R (R Z5550 u23 23) u87 87),Z1553,Z1553⟩,⟨(R u113 Z2512 113),Z6823,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3774,(R Z7679 u54 54),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4080,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z993,Z4991,Z993,Z993⟩,⟨(R u108 Z1853 108),Z6106,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u62 Z2963 62),Z7216,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨(R Z297 u102 102),(R (R (R Z4258 u23 23) u84 84) u87 87),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u93 Z1286 93),(R Z5203 u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2136,Z6368,Z2136,Z2136⟩,⟨Z3263,(R (R Z7408 u16 16) u80 80),Z3263,Z3263⟩⟩,⟨⟨Z489,Z4466,Z489,Z489⟩,⟨(R u124 Z1443 124),(R Z5367 u84 84),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2322 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3585,(R Z7507 u54 54),Z3585,Z3585⟩⟩,⟨⟨(R Z612 u80 80),(R Z4784 u84 84),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1628 u64 64),Z5611,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u113 Z2549 113),(R Z6851 u54 54),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3857,(R Z7743 u54 54),Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4130,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1009,Z5063,Z1009,Z1009⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6194,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u124 Z3026 124),(R Z7291 u64 64),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4310 u84 84),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1344,Z5242,Z1344,Z1344⟩,⟨Z2187,Z6450,Z2187,Z2187⟩,⟨Z3333,(R (R Z7428 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨Z511,Z4527,Z511,Z511⟩,⟨(R (R u29 Z1483 29) u61 61),(R (R Z5425 u23 23) u87 87),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6769,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3649,Z7567,Z3649,Z3649⟩⟩,⟨⟨Z722,(R (R Z4816 u23 23) u87 87),Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5712,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2588 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3885,(R Z7833 u54 54),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3978,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z750,Z4827,Z750,Z750⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5738,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2603 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z159,Z4138,Z159,Z159⟩,⟨Z1095,(R Z5075 u84 84),Z1095,Z1095⟩,⟨(R (R u38 Z1946 38) u46 46),Z6224,(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨(R u124 Z3034 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z359,Z4327,Z359,Z359⟩,⟨Z1354,Z5257,Z1354,Z1354⟩,⟨(R Z2212 u44 44),Z6470,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3352,(R (R Z7435 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨Z524,Z4549,Z524,Z524⟩,⟨(R u93 Z1488 93),Z5443,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2421 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3671,(R Z7577 u64 64),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4028,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z894,Z4916,Z894,Z894⟩,⟨(R u103 Z1797 103),Z5986,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2720 113),(R (R Z7074 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4190 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1140,(R (R Z5114 u23 23) u87 87),Z1140,Z1140⟩,⟨(R u103 Z2024 103),(R (R Z6306 u16 16) u80 80),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u124 (R u108 Z3090 108) 124),Z7321,(R u124 (R u108 Z3090 108) 124),(R u124 (R u108 Z3090 108) 124)⟩⟩,⟨⟨Z392,(R (R Z4380 u23 23) u87 87),Z392,Z392⟩,⟨Z1395,(R Z5314 u84 84),Z1395,Z1395⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6540,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3452,(R (R Z7458 u16 16) u80 80),Z3452,Z3452⟩⟩,⟨⟨Z555,Z4690,Z555,Z555⟩,⟨(R u29 Z1506 29),(R (R Z5525 u23 23) u87 87),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2490 49),(R Z6801 u54 54),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3738,Z7646,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4064,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z960,(R (R Z4967 u23 23) u87 87),Z960,Z960⟩,⟨Z1837,(R (R Z6042 u16 16) u80 80),Z1837,Z1837⟩,⟨(R u56 Z2859 56),(R (R Z7191 u16 16) u80 80),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R u38 Z267 38),Z4216,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u56 Z1220 56),Z5156,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u103 Z2063 103),(R (R Z6340 u16 16) u80 80),(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R Z7387 u64 64),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62),(R u62 (R (R (R Z3183 u46 46) u54 54) u61 61) 62)⟩⟩,⟨⟨(R u65 Z447 65),Z4426,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1419,(R Z5345 u84 84),Z1419,Z1419⟩,⟨(R u45 Z2306 45),Z6596,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3505,(R (R Z7486 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4755,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u29 Z1566 29),(R (R Z5576 u23 23) u87 87),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2517 113),Z6831,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3823,Z7691,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4100,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z998,Z5011,Z998,Z998⟩,⟨(R u108 Z1858 108),Z6134,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u124 Z2988 124),(R Z7247 u64 64),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4270 u84 84),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨(R (R Z2162 u44 44) u46 46),Z6396,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R Z3314 u120 120) u126 126),(R (R Z7413 u16 16) u80 80),(R (R Z3314 u120 120) u126 126),(R (R Z3314 u120 120) u126 126)⟩⟩,⟨⟨Z498,Z4475,Z498,Z498⟩,⟨(R u124 Z1452 124),(R Z5377 u84 84),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2356 109),Z6750,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3615,(R Z7521 u64 64),Z3615,Z3615⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4789 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1637,Z5646,Z1637,Z1637⟩,⟨(R u113 Z2554 113),(R Z6869 u54 54),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3874,Z7770,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3984,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z774 u80 80),Z4838,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u38 Z1730 38),Z5774,(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2614 113),Z6948,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z163,Z4147,Z163,Z163⟩,⟨(R Z1119 u54 54),(R Z5081 u84 84),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u103 Z2004 103),Z6246,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z3044,(R (R (R Z7302 u16 16) u54 54) u80 80),Z3044,Z3044⟩⟩,⟨⟨Z366,Z4346,Z366,Z366⟩,⟨Z1358,Z5263,Z1358,Z1358⟩,⟨(R u108 Z2220 108),Z6494,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3382,(R (R Z7441 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z535,Z4567,Z535,Z535⟩,⟨(R u93 Z1492 93),Z5463,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨Z2435,(R (R Z6783 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3677,(R Z7587 u64 64),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4047,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z926,Z4932,Z926,Z926⟩,⟨(R u103 Z1810 103),Z5994,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),Z7085,(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z194,Z4196,Z194,Z194⟩,⟨Z1145,Z5127,Z1145,Z1145⟩,⟨(R u103 Z2028 103),(R (R Z6312 u16 16) u80 80),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u124 (R u108 Z3095 108) 124),Z7344,(R u124 (R u108 Z3095 108) 124),(R u124 (R u108 Z3095 108) 124)⟩⟩,⟨⟨(R Z401 u80 80),(R (R Z4384 u23 23) u87 87),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1406,(R Z5322 u84 84),Z1406,Z1406⟩,⟨(R u108 Z2279 108),Z6554,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3458,(R (R (R Z7463 u16 16) u54 54) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z559,Z4733,Z559,Z559⟩,⟨(R u62 (R u29 Z1510 29) 62),(R (R Z5532 u23 23) u87 87),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u49 Z2505 49),Z6812,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3759,(R Z7659 u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4071,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z4973 u23 23) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R u108 Z1846 108),Z6058,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u49 Z2895 49),(R (R Z7196 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z284,Z4232,Z284,Z284⟩,⟨(R (R (R Z1249 u84 84) u87 87) u120 120),Z5178,(R (R (R Z1249 u84 84) u87 87) u120 120),(R (R (R Z1249 u84 84) u87 87) u120 120)⟩,⟨(R u45 Z2084 45),(R (R (R Z6348 u16 16) u64 64) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R Z3237 u61 61),(R (R Z7400 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z471,Z4442,Z471,Z471⟩,⟨Z1427,(R Z5353 u84 84),Z1427,Z1427⟩,⟨(R u109 Z2315 109),Z6614,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3534,Z7490,Z3534,Z3534⟩⟩,⟨⟨Z593,Z4767,Z593,Z593⟩,⟨(R u93 Z1583 93),Z5597,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2521 113),Z6839,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3830,(R Z7707 u54 54),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4119,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1002,Z5037,Z1002,Z1002⟩,⟨(R u108 Z1862 108),(R (R Z6173 u16 16) u80 80),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z3016,Z7257,Z3016,Z3016⟩⟩,⟨⟨Z328,(R Z4276 u84 84),Z328,Z328⟩,⟨Z1327,(R (R Z5225 u23 23) u87 87),Z1327,Z1327⟩,⟨(R u108 Z2173 108),Z6410,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3320,(R (R (R Z7418 u16 16) u54 54) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z503,Z4490,Z503,Z503⟩,⟨(R u29 Z1468 29),(R Z5407 u84 84),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2382,Z6756,Z2382,Z2382⟩,⟨Z3620,Z7533,Z3620,Z3620⟩⟩,⟨⟨(R Z692 u16 16),Z4800,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1653 u80 80),Z5666,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2558 113),(R (R Z6877 u54 54) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3878,(R Z7786 u64 64),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3994 u23 23) u87 87),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4852,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1761 u102 102),Z5964,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2628,(R Z6958 u64 64),Z2628,Z2628⟩⟩,⟨⟨Z167,Z4162,Z167,Z167⟩,⟨Z1125,Z5097,Z1125,Z1125⟩,⟨(R u103 Z2009 103),Z6278,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u124 (R u108 Z3081 108) 124),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u124 (R u108 Z3081 108) 124),(R u124 (R u108 Z3081 108) 124)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4369 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1369,Z5272,Z1369,Z1369⟩,⟨(R u108 Z2225 108),Z6510,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3399,(R (R Z7445 u16 16) u80 80),Z3399,Z3399⟩⟩,⟨⟨Z541,Z4650,Z541,Z541⟩,⟨(R u93 Z1496 93),(R (R Z5509 u23 23) u87 87),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z6788 u16 16) u54 54) u80 80),(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3710,(R (R Z7626 u54 54) u64 64),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4052,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z932 u84 84),(R Z4940 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1821,Z6006,Z1821,Z1821⟩,⟨(R u56 Z2789 56),Z7093,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4203,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1212,Z5138,Z1212,Z1212⟩,⟨(R u56 (R u38 Z2042 38) 56),(R (R Z6318 u16 16) u80 80),(R u56 (R u38 Z2042 38) 56),(R u56 (R u38 Z2042 38) 56)⟩,⟨(R u124 Z3100 124),(R Z7352 u64 64),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4400 u23 23) u87 87),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1410,(R (R (R Z5330 u23 23) u84 84) u87 87),Z1410,Z1410⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6572,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3465,(R (R (R Z7474 u16 16) u54 54) u80 80),Z3465,Z3465⟩⟩,⟨⟨Z563,Z4739,Z563,Z563⟩,⟨(R u93 Z1531 93),(R (R Z5541 u23 23) u87 87),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2509 113),Z6819,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3763,(R Z7673 u54 54),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4076,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z990,Z4980,Z990,Z990⟩,⟨Z1850,Z6078,Z1850,Z1850⟩,⟨Z2942,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z294,Z4252,Z294,Z294⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5197 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u109 Z2122 109),Z6360,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3259,(R (R Z7405 u16 16) u80 80),Z3259,Z3259⟩⟩,⟨⟨Z483,Z4450,Z483,Z483⟩,⟨(R Z1438 u60 60),(R Z5362 u84 84),(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u109 Z2319 109),(R (R Z6688 u54 54) u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3578,(R Z7500 u64 64),Z3578,Z3578⟩⟩,⟨⟨(R u108 Z601 108),Z4774,(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R Z1604 u87 87),Z5603,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨(R u49 Z2530 49),(R Z6847 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3854,Z7735,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4126 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1006,Z5060,Z1006,Z1006⟩,⟨(R u45 (R u38 Z1879 38) 45),Z6180,(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R Z3022 u60 60),(R Z7278 u54 54),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨(R u103 Z335 103),(R Z4292 u84 84),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1335,(R (R Z5234 u23 23) u87 87),Z1335,Z1335⟩,⟨Z2179,(R Z6432 u54 54),Z2179,Z2179⟩,⟨Z3326,(R (R Z7424 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨Z508,Z4511,Z508,Z508⟩,⟨(R u29 Z1473 29),(R (R Z5420 u23 23) u87 87),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2394 45),(R Z6763 u64 64),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3644,(R Z7558 u54 54),Z3644,Z3644⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4813 u23 23) u87 87),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R Z1657 u80 80),Z5697,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u49 Z2578 49),Z6905,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3882,(R Z7808 u54 54),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4012,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4905 u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1788 u39 39),Z5976,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2677 u84 84) u120 120),(R (R Z7068 u16 16) u80 80),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z180,Z4168,Z180,Z180⟩,⟨Z1134,(R (R Z5104 u23 23) u87 87),Z1134,Z1134⟩,⟨(R u103 Z2016 103),(R (R Z6298 u16 16) u80 80),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u124 (R u108 Z3086 108) 124),Z7310,(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z385,(R (R Z4376 u23 23) u87 87),Z385,Z385⟩,⟨Z1383,Z5298,Z1383,Z1383⟩,⟨(R u108 Z2269 108),Z6524,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3427,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3427,Z3427⟩⟩,⟨⟨Z548,Z4656,Z548,Z548⟩,⟨(R u29 Z1502 29),(R (R Z5516 u23 23) u87 87),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u108 Z2472 108),Z6793,(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨Z3722,Z7639,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4058 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z945,(R Z4951 u84 84),Z945,Z945⟩,⟨Z1828,(R Z6026 u64 64),Z1828,Z1828⟩,⟨(R (R Z2835 u87 87) u120 120),Z7180,(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u38 Z262 38),Z4208,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u56 Z1216 56),Z5147,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u56 Z2047 56),(R (R (R Z6330 u16 16) u54 54) u80 80),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),Z7371,(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3179 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4418 u23 23) u87 87),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1414,(R (R (R Z5339 u23 23) u84 84) u87 87),Z1414,Z1414⟩,⟨(R u124 (R u108 Z2288 108) 124),Z6586,(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3495,(R (R (R Z7481 u16 16) u54 54) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z568,Z4751,Z568,Z568⟩,⟨(R u29 Z1554 29),(R (R Z5566 u23 23) u87 87),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2513 113),(R Z6824 u54 54),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3793,(R (R Z7681 u54 54) u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4082,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z994,Z4997,Z994,Z994⟩,⟨Z1854,(R (R Z6110 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u62 Z2965 62),Z7224,(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4260 u23 23) u84 84) u87 87),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u93 Z1287 93),(R Z5207 u84 84),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,Z6378,Z2156,Z2156⟩,⟨(R u124 Z3296 124),(R (R Z7409 u16 16) u80 80),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨Z491,Z4467,Z491,Z491⟩,⟨Z1445,(R Z5368 u84 84),Z1445,Z1445⟩,⟨(R u109 Z2324 109),Z6719,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3587,(R Z7511 u64 64),Z3587,Z3587⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R (R Z4785 u23 23) u84 84) u87 87),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5616,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2550 113),(R Z6855 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3861,(R Z7747 u64 64),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z141,Z4132,Z141,Z141⟩,⟨Z1042,Z5067,Z1042,Z1042⟩,⟨(R u109 Z1917 109),Z6198,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u124 Z3028 124),(R (R Z7293 u16 16) u80 80),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z353,(R Z4312 u84 84),Z353,Z353⟩,⟨Z1347,Z5246,Z1347,Z1347⟩,⟨Z2189,Z6452,Z2189,Z2189⟩,⟨Z3335,(R (R (R Z7429 u16 16) u54 54) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z512,Z4528,Z512,Z512⟩,⟨(R u93 Z1484 93),(R (R Z5426 u23 23) u87 87),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2411 109),Z6770,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3651,Z7570,Z3651,Z3651⟩⟩,⟨⟨Z724,(R (R Z4819 u23 23) u87 87),Z724,Z724⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5716,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2589 49),(R (R Z6934 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3886,(R Z7834 u54 54),Z3886,Z3886⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3979,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z771 u80 80),Z4828,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5742,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2604 113),(R (R (R Z6945 u16 16) u64 64) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z160,Z4139,Z160,Z160⟩,⟨Z1107,(R Z5076 u84 84),Z1107,Z1107⟩,⟨(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R Z6234 u16 16) u80 80),(R (R (R u38 Z1948 38) u46 46) u54 54),(R (R (R u38 Z1948 38) u46 46) u54 54)⟩,⟨(R u124 Z3035 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z360,Z4331,Z360,Z360⟩,⟨Z1355,Z5258,Z1355,Z1355⟩,⟨(R Z2213 u44 44),Z6472,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3355,(R (R Z7436 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z525,Z4551,Z525,Z525⟩,⟨(R u93 Z1489 93),Z5449,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z6780 u16 16) u80 80),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3672,Z7582,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4031,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z906,(R (R Z4923 u23 23) u87 87),Z906,Z906⟩,⟨(R u103 Z1798 103),Z5988,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R Z7080 u16 16) u80 80),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4191 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1142,Z5116,Z1142,Z1142⟩,⟨(R u103 Z2025 103),(R (R Z6308 u16 16) u80 80),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 (R u108 Z3092 108) 124),Z7332,(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z395,(R (R Z4381 u23 23) u87 87),Z395,Z395⟩,⟨Z1396,(R Z5316 u84 84),Z1396,Z1396⟩,⟨(R u108 Z2275 108),Z6546,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3454,(R (R Z7459 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z556,Z4691,Z556,Z556⟩,⟨(R u62 (R u29 Z1507 29) 62),(R (R Z5526 u23 23) u87 87),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2496 49),(R Z6805 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3739,(R Z7647 u54 54),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4065 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z962 u23 23),(R (R Z4968 u23 23) u87 87),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R Z1840 u44 44),Z6046,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R Z7192 u16 16) u80 80),(R (R u56 (R Z2862 u54 54) 56) u64 64),(R (R u56 (R Z2862 u54 54) 56) u64 64)⟩⟩,⟨⟨Z275,Z4226,Z275,Z275⟩,⟨(R u56 Z1221 56),Z5172,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨(R u103 Z2065 103),(R (R Z6342 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z3211,(R (R Z7391 u54 54) u64 64),Z3211,Z3211⟩⟩,⟨⟨Z455,Z4427,Z455,Z455⟩,⟨Z1421,(R Z5347 u84 84),Z1421,Z1421⟩,⟨(R (R (R u45 Z2312 45) u46 46) u61 61),(R Z6597 u64 64),(R (R (R u45 Z2312 45) u46 46) u61 61),(R (R (R u45 Z2312 45) u46 46) u61 61)⟩,⟨Z3506,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3506,Z3506⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4757,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1569 29),(R (R Z5580 u23 23) u87 87),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2518 113),Z6833,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3826,(R Z7692 u54 54),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4103,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z999,Z5014,Z999,Z999⟩,⟨(R u108 Z1859 108),Z6138,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2997 u126 126),Z7248,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4272 u84 84),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1321,(R (R Z5222 u23 23) u87 87),Z1321,Z1321⟩,⟨(R u108 Z2164 108),(R Z6398 u64 64),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3317,(R (R Z7414 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨Z499,Z4476,Z499,Z499⟩,⟨(R u124 Z1455 124),(R Z5381 u84 84),(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2359 109),Z6753,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3616,Z7522,Z3616,Z3616⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4792 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1641,Z5657,Z1641,Z1641⟩,⟨(R u113 Z2555 113),(R Z6873 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3875,(R Z7771 u54 54),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3986 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z776,Z4842,Z776,Z776⟩,⟨Z1736,Z5778,Z1736,Z1736⟩,⟨(R u113 Z2615 113),Z6949,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z164,Z4148,Z164,Z164⟩,⟨(R Z1121 u54 54),(R Z5082 u84 84),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u103 Z2006 103),Z6254,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z3051,(R (R Z7303 u16 16) u80 80),Z3051,Z3051⟩⟩,⟨⟨Z369,Z4351,Z369,Z369⟩,⟨Z1359,Z5267,Z1359,Z1359⟩,⟨(R u108 Z2222 108),Z6498,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3385,(R (R Z7442 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨Z536,Z4571,Z536,Z536⟩,⟨(R u93 Z1493 93),Z5493,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R Z6784 u16 16) u80 80),(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3679,(R Z7607 u54 54),Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4048,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z927,Z4936,Z927,Z927⟩,⟨Z1815,Z5996,Z1815,Z1815⟩,⟨(R (R Z2785 u102 102) u126 126),Z7086,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4198 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1146,Z5131,Z1146,Z1146⟩,⟨(R u103 Z2029 103),(R (R Z6313 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u124 Z3096 124),Z7345,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z402,(R (R Z4394 u23 23) u87 87),Z402,Z402⟩,⟨Z1407,(R (R (R Z5327 u23 23) u84 84) u87 87),Z1407,Z1407⟩,⟨(R u124 (R u108 Z2280 108) 124),Z6558,(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3460,(R (R Z7465 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z560,(R Z4735 u84 84),Z560,Z560⟩,⟨(R u93 Z1527 93),(R (R Z5535 u23 23) u87 87),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2506 113),(R Z6813 u54 54),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3760,(R Z7662 u54 54),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4072,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R Z4974 u23 23) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1847,Z6062,Z1847,Z1847⟩,⟨(R u113 Z2927 113),(R (R (R Z7197 u16 16) u54 54) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z285,Z4235,Z285,Z285⟩,⟨(R (R (R Z1250 u84 84) u87 87) u120 120),Z5182,(R (R (R Z1250 u84 84) u87 87) u120 120),(R (R (R Z1250 u84 84) u87 87) u120 120)⟩,⟨(R u109 Z2110 109),Z6350,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3242,(R (R Z7401 u16 16) u80 80),Z3242,Z3242⟩⟩,⟨⟨Z472,Z4443,Z472,Z472⟩,⟨Z1430,(R Z5356 u84 84),Z1430,Z1430⟩,⟨(R u109 Z2316 109),(R Z6656 u54 54),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3566,Z7491,Z3566,Z3566⟩⟩,⟨⟨Z594,(R (R Z4770 u23 23) u87 87),Z594,Z594⟩,⟨(R u93 Z1591 93),Z5598,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2524 49),Z6840,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3843,(R Z7718 u54 54),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4120,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1003,Z5042,Z1003,Z1003⟩,⟨Z1863,(R (R Z6174 u16 16) u80 80),Z1863,Z1863⟩,⟨Z3018,Z7259,Z3018,Z3018⟩⟩,⟨⟨(R u103 Z330 103),(R Z4286 u84 84),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1328,(R (R Z5228 u23 23) u87 87),Z1328,Z1328⟩,⟨(R u108 Z2176 108),Z6414,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3321,(R (R Z7421 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨Z504,Z4492,Z504,Z504⟩,⟨(R u29 Z1469 29),(R Z5411 u84 84),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2383 45),Z6758,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3633,(R Z7552 u54 54),Z3633,Z3633⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),Z4801,(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨Z1654,Z5667,Z1654,Z1654⟩,⟨Z2575,(R (R Z6886 u16 16) u80 80),Z2575,Z2575⟩,⟨Z3879,(R (R Z7790 u54 54) u64 64),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4858,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1762,(R (R Z5970 u16 16) u80 80),Z1762,Z1762⟩,⟨(R u56 Z2635 56),(R (R Z7053 u16 16) u80 80),(R u56 Z2635 56),(R u56 Z2635 56)⟩⟩,⟨⟨Z172,Z4163,Z172,Z172⟩,⟨Z1127,Z5101,Z1127,Z1127⟩,⟨(R u103 Z2010 103),Z6286,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u124 Z3083 124),Z7307,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z380,(R (R Z4370 u23 23) u87 87),Z380,Z380⟩,⟨Z1370,Z5276,Z1370,Z1370⟩,⟨Z2230,Z6512,Z2230,Z2230⟩,⟨Z3403,(R (R Z7447 u16 16) u80 80),Z3403,Z3403⟩⟩,⟨⟨Z543,Z4651,Z543,Z543⟩,⟨(R u93 Z1497 93),(R (R Z5510 u23 23) u87 87),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z6790 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3716,Z7635,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4054,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z933 u84 84),(R Z4941 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1822,Z6008,Z1822,Z1822⟩,⟨(R u56 Z2792 56),(R Z7094 u64 64),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z244,Z4204,Z244,Z244⟩,⟨Z1213,Z5141,Z1213,Z1213⟩,⟨(R u56 (R u38 Z2044 38) 56),(R (R Z6320 u16 16) u80 80),(R u56 (R u38 Z2044 38) 56),(R u56 (R u38 Z2044 38) 56)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z7354,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z406,(R (R Z4402 u23 23) u87 87),Z406,Z406⟩,⟨Z1411,(R (R (R Z5333 u23 23) u84 84) u87 87),Z1411,Z1411⟩,⟨(R u124 (R u108 Z2285 108) 124),Z6578,(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3467,(R (R Z7477 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨Z564,Z4740,Z564,Z564⟩,⟨(R u93 Z1532 93),(R (R Z5545 u23 23) u87 87),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2510 113),Z6820,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3764,(R Z7677 u64 64),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4078,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z991,Z4981,Z991,Z991⟩,⟨Z1851,Z6086,Z1851,Z1851⟩,⟨Z2946,Z7209,Z2946,Z2946⟩⟩,⟨⟨(R Z295 u102 102),(R Z4254 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u29 Z1255 29),(R Z5198 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2128 109),Z6362,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3260,(R (R (R Z7406 u16 16) u54 54) u80 80),Z3260,Z3260⟩⟩,⟨⟨Z486,Z4451,Z486,Z486⟩,⟨Z1440,(R Z5363 u84 84),Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z6690,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3581,Z7501,Z3581,Z3581⟩⟩,⟨⟨(R u108 Z606 108),Z4777,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1606,Z5607,Z1606,Z1606⟩,⟨(R u49 Z2531 49),Z6848,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3855,(R Z7740 u64 64),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4127 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1007,Z5061,Z1007,Z1007⟩,⟨(R u45 (R u38 Z1880 38) 45),Z6186,(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R Z3023 u60 60),Z7280,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u103 Z341 103),(R Z4294 u84 84),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1336,Z5236,Z1336,Z1336⟩,⟨Z2180,Z6434,Z2180,Z2180⟩,⟨Z3327,(R (R Z7425 u16 16) u80 80),Z3327,Z3327⟩⟩,⟨⟨Z509,Z4516,Z509,Z509⟩,⟨(R u29 Z1474 29),(R (R Z5421 u23 23) u87 87),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2395 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3645,(R (R Z7560 u54 54) u64 64),Z3645,Z3645⟩⟩,⟨⟨(R Z720 u80 80),(R (R Z4814 u23 23) u87 87),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R Z1658 u80 80),Z5701,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u49 Z2579 49),(R (R Z6917 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3883,(R Z7809 u54 54),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4022,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4907 u23 23) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1789,Z5978,Z1789,Z1789⟩,⟨(R u49 Z2693 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z185,Z4171,Z185,Z185⟩,⟨Z1135,(R (R Z5108 u23 23) u87 87),Z1135,Z1135⟩,⟨(R u103 Z2019 103),(R (R Z6300 u16 16) u80 80),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u124 Z3087 124),Z7311,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z386,(R (R Z4377 u23 23) u87 87),Z386,Z386⟩,⟨Z1388,Z5302,Z1388,Z1388⟩,⟨(R u108 Z2270 108),Z6534,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3430,(R (R Z7453 u16 16) u80 80),Z3430,Z3430⟩⟩,⟨⟨Z550,Z4670,Z550,Z550⟩,⟨(R u29 Z1503 29),(R (R Z5520 u23 23) u87 87),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u108 Z2473 108),Z6794,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3733,Z7641,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4059 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z957 u23 23),(R (R Z4952 u23 23) u87 87),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1830,Z6030,Z1830,Z1830⟩,⟨(R u56 Z2846 56),(R Z7187 u64 64),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u38 Z263 38),Z4211,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨(R u56 Z1217 56),Z5150,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u56 Z2049 56),(R (R (R Z6332 u16 16) u54 54) u80 80),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R Z7372 u54 54),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64),(R (R u62 (R (R Z3180 u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4420 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1415,(R Z5340 u84 84),Z1415,Z1415⟩,⟨(R u108 Z2290 108),Z6590,(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3498,(R (R (R (R Z7482 u16 16) u54 54) u64 64) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z573,(R Z4752 u84 84),Z573,Z573⟩,⟨(R u29 Z1556 29),(R (R Z5567 u23 23) u87 87),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2514 113),(R Z6828 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3794,(R Z7687 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4083,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z995,Z5001,Z995,Z995⟩,⟨(R u108 Z1855 108),Z6114,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2970 u60 60),(R Z7233 u54 54),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4262 u84 84),(R Z299 u102 102),(R Z299 u102 102)⟩,⟨(R u93 Z1292 93),(R (R Z5208 u23 23) u87 87),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6384 u54 54),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u124 Z3297 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩,⟨⟨Z492,Z4470,Z492,Z492⟩,⟨(R u124 Z1446 124),(R Z5372 u84 84),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2325 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3589,Z7512,Z3589,Z3589⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4786 u84 84),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5633,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2551 113),Z6857,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3866,(R Z7754 u54 54),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z146,(R (R Z4134 u23 23) u87 87),Z146,Z146⟩,⟨(R u93 Z1076 93),Z5068,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 Z1925 38),Z6200,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u124 Z3029 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z354,(R (R Z4314 u23 23) u87 87),Z354,Z354⟩,⟨Z1348,Z5247,Z1348,Z1348⟩,⟨Z2209,Z6454,Z2209,Z2209⟩,⟨Z3337,(R (R Z7432 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z518,Z4531,Z518,Z518⟩,⟨(R u93 Z1485 93),(R (R Z5430 u23 23) u87 87),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2412 109),Z6771,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3652,Z7572,Z3652,Z3652⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4820 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5732,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2590 49),(R (R Z6935 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3923,(R (R Z7836 u54 54) u64 64),Z3923,Z3923⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3982,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z772 u80 80),Z4831,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u38 Z1723 38),Z5746,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2605 113),Z6946,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z161,Z4143,Z161,Z161⟩,⟨(R Z1117 u54 54),(R Z5077 u84 84),(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R Z6236 u16 16) u80 80),(R (R (R u38 Z1949 38) u46 46) u54 54),(R (R (R u38 Z1949 38) u46 46) u54 54)⟩,⟨Z3038,(R (R Z7299 u16 16) u80 80),Z3038,Z3038⟩⟩,⟨⟨Z363,Z4332,Z363,Z363⟩,⟨Z1356,Z5261,Z1356,Z1356⟩,⟨(R u108 Z2217 108),Z6478,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3357,(R (R Z7438 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z530,Z4562,Z530,Z530⟩,⟨(R u93 Z1490 93),Z5458,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6781 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3674,(R Z7583 u54 54),Z3674,Z3674⟩⟩⟩,⟨⟨⟨Z35,Z4032,Z35,Z35⟩,⟨Z907,Z4924,Z907,Z907⟩,⟨(R u103 Z1808 103),Z5990,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2782 u120 120) u126 126),Z7082,(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨(R Z192 u84 84),(R Z4192 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1143,Z5117,Z1143,Z1143⟩,⟨(R u103 Z2026 103),(R (R Z6309 u16 16) u80 80),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z3093 124),Z7341,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z398,(R (R Z4382 u23 23) u87 87),Z398,Z398⟩,⟨Z1400,(R Z5317 u84 84),Z1400,Z1400⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6548,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3455,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3455,Z3455⟩⟩,⟨⟨Z557,Z4692,Z557,Z557⟩,⟨(R u29 Z1508 29),(R (R Z5527 u23 23) u87 87),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2497 49),Z6806,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3756,(R Z7651 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4068 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z982,(R (R Z4969 u23 23) u87 87),Z982,Z982⟩,⟨(R Z1844 u44 44),Z6050,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R Z7193 u16 16) u80 80),(R (R u56 (R Z2864 u54 54) 56) u64 64),(R (R u56 (R Z2864 u54 54) 56) u64 64)⟩⟩,⟨⟨Z276,Z4227,Z276,Z276⟩,⟨Z1241,Z5173,Z1241,Z1241⟩,⟨Z2074,(R (R Z6344 u16 16) u80 80),Z2074,Z2074⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7398 u16 16) u80 80),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z459,Z4430,Z459,Z459⟩,⟨Z1424,(R Z5351 u84 84),Z1424,Z1424⟩,⟨(R u109 Z2313 109),Z6606,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3528,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3528,Z3528⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4758,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1580 93),Z5587,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2519 113),(R Z6834 u54 54),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3827,Z7699,Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4104,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1000,Z5015,Z1000,Z1000⟩,⟨Z1860,Z6154,Z1860,Z1860⟩,⟨Z2999,Z7249,Z2999,Z2999⟩⟩,⟨⟨(R (R Z323 u23 23) u39 39),(R Z4274 u84 84),(R (R Z323 u23 23) u39 39),(R (R Z323 u23 23) u39 39)⟩,⟨Z1322,(R (R Z5223 u23 23) u87 87),Z1322,Z1322⟩,⟨Z2170,Z6402,Z2170,Z2170⟩,⟨Z3318,(R (R Z7415 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨Z501,Z4486,Z501,Z501⟩,⟨(R u124 Z1458 124),(R Z5398 u84 84),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2362 109),Z6754,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3618,Z7525,Z3618,Z3618⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4798 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1647,Z5658,Z1647,Z1647⟩,⟨(R u113 Z2556 113),(R Z6874 u54 54),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3876,(R Z7775 u64 64),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3988 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z830,Z4848,Z830,Z830⟩,⟨(R Z1759 u102 102),Z5782,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2616 113),Z6950,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z165,Z4151,Z165,Z165⟩,⟨Z1122,(R Z5083 u84 84),Z1122,Z1122⟩,⟨(R u103 Z2007 103),Z6258,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u124 Z3079 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨Z372,Z4366,Z372,Z372⟩,⟨Z1360,Z5270,Z1360,Z1360⟩,⟨(R u108 Z2223 108),Z6500,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3395,(R (R (R Z7443 u16 16) u64 64) u80 80),Z3395,Z3395⟩⟩,⟨⟨Z537,Z4587,Z537,Z537⟩,⟨(R u93 Z1494 93),Z5494,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z6785 u16 16) u80 80),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3707,(R Z7618 u54 54),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4050,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z930 u84 84),(R (R (R Z4938 u23 23) u84 84) u87 87),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1818,Z5998,Z1818,Z1818⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),Z7089,(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4200 u23 23) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1147,Z5132,Z1147,Z1147⟩,⟨Z2030,(R (R Z6314 u16 16) u80 80),Z2030,Z2030⟩,⟨(R u124 (R u108 Z3097 108) 124),(R Z7348 u54 54),(R u124 (R u108 Z3097 108) 124),(R u124 (R u108 Z3097 108) 124)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4396 u23 23) u87 87),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1408,(R (R (R Z5328 u23 23) u84 84) u87 87),Z1408,Z1408⟩,⟨(R u108 Z2281 108),Z6561,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3462,(R (R Z7466 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z561,(R (R Z4737 u23 23) u87 87),Z561,Z561⟩,⟨(R u93 Z1528 93),(R (R Z5536 u23 23) u87 87),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2507 113),(R Z6817 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3761,Z7664,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z87,Z4074,Z87,Z87⟩,⟨(R Z986 u84 84),(R (R Z4978 u23 23) u87 87),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1848,Z6066,Z1848,Z1848⟩,⟨(R u113 Z2933 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z287,Z4250,Z287,Z287⟩,⟨(R (R Z1251 u87 87) u120 120),(R (R (R Z5194 u23 23) u84 84) u87 87),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u109 Z2116 109),Z6354,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3246,(R (R Z7402 u16 16) u80 80),Z3246,Z3246⟩⟩,⟨⟨Z475,Z4446,Z475,Z475⟩,⟨(R Z1436 u60 60),(R Z5357 u84 84),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u109 Z2317 109),Z6658,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3572,Z7495,Z3572,Z3572⟩⟩,⟨⟨(R u108 Z595 108),Z4772,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u93 Z1592 93),Z5601,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2525 49),Z6842,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3848,(R (R Z7726 u54 54) u64 64),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4123,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1004,(R Z5057 u84 84),Z1004,Z1004⟩,⟨(R u108 Z1864 108),(R (R Z6176 u16 16) u80 80),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z3019,Z7266,Z3019,Z3019⟩⟩,⟨⟨Z331,(R Z4288 u84 84),Z331,Z331⟩,⟨Z1329,(R (R Z5229 u23 23) u87 87),Z1329,Z1329⟩,⟨(R u108 Z2177 108),Z6418,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3323,(R (R (R Z7422 u16 16) u64 64) u80 80),Z3323,Z3323⟩⟩,⟨⟨Z506,Z4495,Z506,Z506⟩,⟨(R u29 Z1470 29),(R (R Z5418 u23 23) u87 87),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2385 45),(R Z6759 u54 54),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3639,Z7555,Z3639,Z3639⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),Z4802,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R Z1655 u80 80),Z5692,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2576 49),Z6887,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3880,(R Z7803 u54 54),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4002,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4867,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1763 u102 102),(R (R Z5972 u16 16) u80 80),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2647 56),Z7054,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z174,Z4164,Z174,Z174⟩,⟨Z1132,(R (R Z5102 u23 23) u87 87),Z1132,Z1132⟩,⟨(R u103 Z2013 103),(R (R Z6294 u16 16) u80 80),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u124 (R u108 Z3084 108) 124),Z7308,(R u124 (R u108 Z3084 108) 124),(R u124 (R u108 Z3084 108) 124)⟩⟩,⟨⟨Z382,(R (R Z4372 u23 23) u87 87),Z382,Z382⟩,⟨Z1380,Z5292,Z1380,Z1380⟩,⟨Z2235,(R Z6516 u54 54),Z2235,Z2235⟩,⟨Z3417,(R (R (R Z7448 u16 16) u54 54) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z544,Z4654,Z544,Z544⟩,⟨(R u93 Z1499 93),(R (R Z5514 u23 23) u87 87),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u108 Z2466 108),(R (R Z6791 u16 16) u80 80),(R u108 Z2466 108),(R u108 Z2466 108)⟩,⟨Z3718,Z7637,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4055,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z934,(R Z4942 u84 84),Z934,Z934⟩,⟨Z1824,(R Z6012 u54 54),Z1824,Z1824⟩,⟨(R u103 Z2827 103),(R Z7158 u54 54),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z247,Z4206,Z247,Z247⟩,⟨(R u56 Z1214 56),Z5142,(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u38 Z2045 38),(R (R Z6326 u16 16) u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7356,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4403 u23 23) u87 87),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1412,(R (R (R Z5334 u23 23) u84 84) u87 87),Z1412,Z1412⟩,⟨(R u108 Z2286 108),Z6580,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3488,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z565,Z4744,Z565,Z565⟩,⟨(R u93 Z1534 93),(R (R Z5546 u23 23) u87 87),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2511 113),Z6821,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3773,(R Z7678 u54 54),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4079,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z992,Z4986,Z992,Z992⟩,⟨(R u108 Z1852 108),Z6090,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u62 Z2952 62),Z7212,(R u62 Z2952 62),(R u62 Z2952 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4256 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u93 Z1281 93),(R Z5202 u84 84),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2133,Z6366,Z2133,Z2133⟩,⟨Z3261,(R (R Z7407 u16 16) u80 80),Z3261,Z3261⟩⟩,⟨⟨Z488,Z4452,Z488,Z488⟩,⟨Z1442,(R Z5366 u84 84),Z1442,Z1442⟩,⟨(R u109 Z2321 109),Z6704,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3582,Z7506,Z3582,Z3582⟩⟩,⟨⟨(R u108 Z611 108),Z4783,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R Z1627 u16 16),Z5610,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u49 Z2532 49),Z6850,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3856,Z7742,Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4128 u84 84),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1008,Z5062,Z1008,Z1008⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6192,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R Z3024 u60 60),(R (R Z7286 u54 54) u64 64),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4296 u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1341,Z5241,Z1341,Z1341⟩,⟨Z2182,(R Z6446 u64 64),Z2182,Z2182⟩,⟨Z3331,(R (R Z7426 u16 16) u80 80),Z3331,Z3331⟩⟩,⟨⟨Z510,Z4526,Z510,Z510⟩,⟨(R u29 Z1475 29),(R (R Z5424 u23 23) u87 87),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2398 45),Z6768,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3647,(R Z7563 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R Z721 u80 80),(R (R Z4815 u23 23) u87 87),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5711,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2587 49),Z6921,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3884,(R (R Z7811 u54 54) u64 64),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4026,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4910,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1791 u39 39),Z5982,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2708 113),(R (R Z7070 u16 16) u80 80),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z188 u84 84),Z4187,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1136,(R (R Z5109 u23 23) u87 87),Z1136,Z1136⟩,⟨(R u103 Z2021 103),(R (R Z6302 u16 16) u80 80),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u124 (R u108 Z3088 108) 124),Z7314,(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z389,(R (R Z4378 u23 23) u87 87),Z389,Z389⟩,⟨Z1391,Z5306,Z1391,Z1391⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6536,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3434,(R (R Z7455 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z551,Z4671,Z551,Z551⟩,⟨(R u62 (R u29 Z1504 29) 62),(R (R Z5521 u23 23) u87 87),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u108 Z2478 108),Z6795,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3735,(R Z7642 u64 64),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4060 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z958 u23 23),Z4961,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1831,Z6034,Z1831,Z1831⟩,⟨(R u56 Z2847 56),(R (R Z7188 u16 16) u80 80),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z264,Z4212,Z264,Z264⟩,⟨Z1218,Z5151,Z1218,Z1218⟩,⟨(R u56 Z2050 56),(R (R Z6334 u16 16) u80 80),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R Z7376 u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u65 Z441 65),Z4422,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1416,(R Z5341 u84 84),Z1416,Z1416⟩,⟨(R u45 Z2302 45),Z6592,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3500,(R (R Z7484 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z579,Z4753,Z579,Z579⟩,⟨(R u29 Z1557 29),(R (R Z5571 u23 23) u87 87),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2515 113),Z6829,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3799,Z7688,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4094,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z996,Z5005,Z996,Z996⟩,⟨Z1856,Z6118,Z1856,Z1856⟩,⟨(R u124 Z2976 124),Z7240,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z300,(R Z4266 u84 84),Z300,Z300⟩,⟨(R u93 Z1299 93),Z5211,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2158 u44 44) u46 46),Z6386,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3300,(R (R Z7411 u16 16) u80 80),Z3300,Z3300⟩⟩,⟨⟨Z496,Z4471,Z496,Z496⟩,⟨(R u124 Z1449 124),(R Z5375 u84 84),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2326 109),(R Z6743 u54 54),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3613,Z7516,Z3613,Z3613⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4787 u84 84),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5638,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u113 Z2552 113),(R Z6858 u54 54),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3868,(R Z7758 u64 64),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z147,(R (R Z4135 u23 23) u87 87),Z147,Z147⟩,⟨(R u93 Z1077 93),Z5072,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u38 Z1937 38),Z6202,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u124 Z3031 124),(R (R Z7295 u16 16) u80 80),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z356,Z4319,Z356,Z356⟩,⟨Z1349,Z5248,Z1349,Z1349⟩,⟨(R Z2210 u44 44),Z6458,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3339,(R (R (R Z7433 u16 16) u64 64) u80 80),Z3339,Z3339⟩⟩,⟨⟨Z519,Z4535,Z519,Z519⟩,⟨(R u93 Z1486 93),Z5432,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6773,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3654,(R Z7573 u54 54),Z3654,Z3654⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4821 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5733,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2591 49),(R (R Z6938 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3974,(R (R Z7845 u54 54) u64 64),Z3974,Z3974⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28536 ok28536)
