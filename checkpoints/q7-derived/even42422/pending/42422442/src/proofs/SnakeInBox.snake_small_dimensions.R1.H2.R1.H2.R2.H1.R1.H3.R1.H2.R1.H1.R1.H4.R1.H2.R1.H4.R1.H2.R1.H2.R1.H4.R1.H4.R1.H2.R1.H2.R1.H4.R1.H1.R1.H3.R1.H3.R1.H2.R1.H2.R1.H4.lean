import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s24592 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553499082876) (lf 57349) (lf 57349)) (node (lf 1369155862660497452) (lf 1130493675819008012) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 17114603743) (lf 101166211039270) (lf 17114603743) (lf 17114603743)) (lf 115457101795695841518534718)) (node (node (lf 11476770955) (lf 1117024659587334174) (lf 11476770955) (lf 11476770955)) (node (lf 1116998273120780468) (lf 138005219278966) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 16040927463) (lf 127550328799280) (lf 16040927463) (lf 16040927463)) (lf 3326245)) (node (node (lf 963870385950048390) (lf 9371810779537410097204) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1441187619047702576) (lf 10402529328) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 9298240007368016167084) (lf 3375485)) (node (node (lf 15637880997) (lf 136355549610096) (lf 15637880997) (lf 15637880997)) (node (lf 130305886822541) (lf 1062977065811017832) (lf 130305886822541) (lf 130305886822541)) (lf 139104664461493) (lf 864790095440904244))) (node (node (node (lf 1089541) (lf 1008900885134540830) (lf 1089541) (lf 1089541)) (node (lf 1387172460931489828) (lf 1130533258238197772) (lf 1387172460931489828) (lf 1387172460931489828)) (node (lf 106994141370981130044981282) (lf 140753327259756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 141304358904033)) (node (node (lf 25840603750411) (lf 1116998272247398444) (lf 25840603750411) (lf 25840603750411)) (node (lf 2056371) (lf 747687708499165220) (lf 2056371) (lf 2056371)) (node (lf 197919610052710) (lf 17181376592) (lf 197919610052710) (lf 197919610052710)) (lf 3408183)) (node (node (lf 10671546511) (lf 123158725574710) (lf 10671546511) (lf 10671546511)) (node (lf 1728707) (lf 138001998348358) (lf 1728707) (lf 1728707)) (lf 17114734831) (lf 819744752982736926)) (node (node (lf 15771984011) (lf 16644833494) (lf 15771984011) (lf 15771984011)) (node (lf 130856783528078) (lf 140754334679156) (lf 130856783528078) (lf 130856783528078)) (lf 136905775308983) (lf 1135007172595253302))) (node (node (node (lf 13221798021) (lf 9297969747952281223198) (lf 13221798021) (lf 13221798021)) (node (lf 30239992635415) (lf 1130512367651176462) (lf 30239992635415) (lf 30239992635415)) (node (lf 1876069) (lf 140747555340310) (lf 1876069) (lf 1876069)) (lf 9482770504547611443392)) (node (node (lf 11745353871) (lf 1144037462198173740) (lf 11745353871) (lf 11745353871)) (node (lf 12953559221) (lf 1071946881670430756) (lf 12953559221) (lf 12953559221)) (node (lf 7449960491) (lf 140753326932048) (lf 7449960491) (lf 7449960491)) (lf 3293509)) (node (node (lf 29140078338053) (lf 1080973874617516096) (lf 29140078338053) (lf 29140078338053)) (node (lf 14430052551) (lf 1044942876092203076) (lf 14430052551) (lf 14430052551)) (lf 62129856913457) (lf 878297596391964716)) (node (node (lf 846771849111306380) (lf 698136016694919176) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 135804116164759) (lf 1153030365385375752) (lf 135804116164759) (lf 135804116164759)) (lf 141303956300009) (lf 1144019866924638272))) (node (node (node (lf 10134610055) (lf 123158725378078) (lf 10134610055) (lf 10134610055)) (node (lf 7010591510958326464662) (lf 10403086384) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15906676901) (lf 1044925280483409956) (lf 15906676901) (lf 15906676901)) (lf 3424537)) (node (node (lf 12080816260) (lf 136352865042478) (lf 12080816260) (lf 12080816260)) (node (lf 8523341871) (lf 1044926383417786406) (lf 8523341871) (lf 8523341871)) (lf 132507057873101) (lf 3309923)) (node (node (lf 10847144907794593103878) (lf 1135030264285593664) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127556839309448) (lf 1071965573368102982) (lf 127556839309448) (lf 127556839309448)) (lf 7986913395) (lf 819750800632234030)) (node (node (lf 91276186993368266130636814) (lf 137997836746760) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 1827019) (lf 101165003030542) (lf 1827019) (lf 1827019)) (lf 2056435) (lf 1144026466477916236)))) (node (node (node (node (lf 1204357) (lf 136355549306992) (lf 1204357) (lf 1204357)) (node (lf 7717953587) (lf 137998104920076) (lf 7717953587) (lf 7717953587)) (node (lf 2089183) (lf 134150351650864) (lf 2089183) (lf 2089183)) (lf 9445881521099734106334)) (node (node (lf 5167489035) (lf 900815594528817196) (lf 5167489035) (lf 5167489035)) (node (lf 11585104751533025017898) (lf 85222217875478) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 16577847527) (lf 1062977062656868400) (lf 16577847527) (lf 16577847527)) (lf 3326247)) (node (node (lf 1302683) (lf 123159665082420) (lf 1302683) (lf 1302683)) (node (lf 17248559295) (lf 129752774836272) (lf 17248559295) (lf 17248559295)) (lf 9298240007367613317292) (lf 3473789)) (node (node (lf 127555698213028) (lf 139654621364350) (lf 127555698213028) (lf 127555698213028)) (node (lf 1062970472097464460) (lf 1130537662458789992) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1117027414004498612) (lf 123158390014004))) (node (node (node (lf 2483134469) (lf 9371720695450234617886) (lf 2483134469) (lf 2483134469)) (node (lf 101716973625493) (lf 1130537656284774412) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876163) (lf 738672805482364950) (lf 1876163) (lf 1876163)) (lf 141304224751841)) (node (node (lf 10671480971) (lf 1080973873275338796) (lf 10671480971) (lf 10671480971)) (node (lf 9224227824150015983770) (lf 101166076878884) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16712016103) (lf 1108015263054217324) (lf 16712016103) (lf 16712016103)) (lf 3473723)) (node (node (lf 1581215) (lf 123159665098806) (lf 1581215) (lf 1581215)) (node (lf 112713432342661) (lf 138004280049768) (lf 112713432342661) (lf 112713432342661)) (lf 140203773485231) (lf 109961766527006)) (node (node (lf 59926403964941) (lf 139654621479038) (lf 59926403964941) (lf 59926403964941)) (node (lf 184725470322764) (lf 81372987654152) (lf 184725470322764) (lf 184725470322764)) (lf 140204310323415) (lf 109964250579008))) (node (node (node (lf 1543577607) (lf 8855256897381701435422) (lf 1543577607) (lf 1543577607)) (node (lf 11437260579116744491030) (lf 1130531059349127182) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 7047258149) (lf 9003083047152732979222) (lf 7047258149) (lf 7047258149)) (lf 3350935)) (node (node (lf 1155209) (lf 1008906383766503470) (lf 1155209) (lf 1155209)) (node (lf 16980091061) (lf 1130538757407031332) (lf 16980091061) (lf 16980091061)) (node (lf 16040943787) (lf 1153051262549065832) (lf 16040943787) (lf 16040943787)) (lf 3293511)) (node (node (lf 12148121765) (lf 963882483328843840) (lf 12148121765) (lf 12148121765)) (node (lf 118210990497927) (lf 1071964473856475204) (lf 118210990497927) (lf 118210990497927)) (lf 62129722499121) (lf 109962706837548)) (node (node (lf 8707709974640019669132) (lf 1130493675550572552) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1108007568553951382) (lf 1153052355618258952) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141303956283577) (lf 15034023971))) (node (node (node (lf 13355901063) (lf 1144024267119116318) (lf 13355901063) (lf 13355901063)) (node (lf 9076653869361651826838) (lf 12349243515) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003074085041038983332) (lf 1107975676206120996) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473693)) (node (node (lf 3691241495) (lf 8855355985369596788782) (lf 3691241495) (lf 3691241495)) (node (lf 12953575583) (lf 1071947981182058534) (lf 12953575583) (lf 12953575583)) (lf 130307900154029) (lf 3309929)) (node (node (lf 15503581351) (lf 1144050657679884352) (lf 15503581351) (lf 15503581351)) (node (lf 1925323) (lf 1130538759688732742) (lf 1925323) (lf 1925323)) (lf 16577880275) (lf 918829992434565166)) (node (node (lf 105015105872015) (lf 1130533257969762312) (lf 105015105872015) (lf 105015105872015)) (node (lf 2056403) (lf 828753600431046670) (lf 2056403) (lf 2056403)) (lf 1711436586065690684) (lf 16644751523)))) (node (node (node (node (lf 1204359) (lf 139654621061246) (lf 1204359) (lf 1204359)) (node (lf 12282388627) (lf 1130511268005314572) (lf 12282388627) (lf 12282388627)) (node (lf 17248821469) (lf 129754721321068) (lf 17248821469) (lf 17248821469)) (lf 9408965512754617893054)) (node (node (lf 11610988683) (lf 900818893063749676) (lf 11610988683) (lf 11610988683)) (node (lf 1548443) (lf 1130512368188047382) (lf 1548443) (lf 1548443)) (node (lf 16577781927) (lf 1108015258624950320) (lf 16577781927) (lf 16577781927)) (lf 3359023)) (node (node (lf 2326540) (lf 136354475704372) (lf 2326540) (lf 2326540)) (node (lf 1153027620231151800) (lf 134150821412912) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 69826438291503) (lf 3383707)) (node (node (lf 1400875) (lf 136353804812364) (lf 1400875) (lf 1400875)) (node (lf 13624729743) (lf 1130534364192292972) (lf 13624729743) (lf 13624729743)) (lf 140204444672243) (lf 109963377926198))) (node (node (node (lf 10000343173) (lf 1008901984646184990) (lf 10000343173) (lf 10000343173)) (node (lf 134702322458773) (lf 738675560569667598) (lf 134702322458773) (lf 134702322458773)) (node (lf 1892547) (lf 1153012774138593302) (lf 1892547) (lf 1892547)) (lf 141304224555201)) (node (node (lf 1171591) (lf 1008918478260371500) (lf 1171591) (lf 1171591)) (node (lf 532541) (lf 891802896575283236) (lf 532541) (lf 532541)) (node (lf 16712016101) (lf 9076861041537218084932) (lf 16712016101) (lf 16712016101)) (lf 3375425)) (node (node (lf 303139) (lf 1080987068085960758) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 138004682702958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040911023) (lf 123158389833758)) (node (node (lf 59926672416781) (lf 1144046261780856944) (lf 59926672416781) (lf 59926672416781)) (node (lf 16309215443) (lf 140747421581320) (lf 16309215443) (lf 16309215443)) (lf 9372063017957968363702) (lf 123158187761728))) (node (node (node (lf 4764852231) (lf 900825489194090526) (lf 4764852231) (lf 4764852231)) (node (lf 11437512784544503480342) (lf 1130534357884059662) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7852564517) (lf 101166076002340) (lf 7852564517) (lf 7852564517)) (lf 3211529)) (node (node (lf 14161191059) (lf 1008911881324724270) (lf 14161191059) (lf 14161191059)) (node (lf 4362592311) (lf 137999849750566) (lf 4362592311) (lf 4362592311)) (lf 68727060930637) (lf 3391829)) (node (node (lf 15369412773) (lf 9371864829330008408128) (lf 15369412773) (lf 15369412773)) (node (lf 110514274869385) (lf 140750642962500) (lf 110514274869385) (lf 110514274869385)) (lf 141303419363561) (lf 123156846370860)) (node (node (lf 26941189349391) (lf 137997836484616) (lf 26941189349391) (lf 26941189349391)) (node (lf 1007711) (lf 738667310071709708) (lf 1007711) (lf 1007711)) (lf 9445854497302812360888) (lf 131954818703472))) (node (node (node (lf 1122439) (lf 123159664902174) (lf 1122439) (lf 1122439)) (node (lf 136901614297269) (lf 138001998053446) (lf 136901614297269) (lf 136901614297269)) (node (lf 7047274567) (lf 101166210220070) (lf 7047274567) (lf 7047274567)) (lf 3408159)) (node (node (lf 118209782145171) (lf 1080987067549089838) (lf 118209782145171) (lf 118209782145171)) (node (lf 17114325175) (lf 140754334040102) (lf 17114325175) (lf 17114325175)) (lf 139104396091597) (lf 3309933)) (node (node (lf 8486322024707295297670) (lf 1080976074177642572) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 138004279394384) (lf 42336231399437) (lf 42336231399437)) (lf 68727329415221) (lf 123156979802158)) (node (node (lf 1071961176664260774) (lf 1130537656016338952) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9224371956932425629850) (lf 1071957875914293262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445872513900345131228) (lf 131956429054064)))) (node (node (node (node (lf 1335435) (lf 6420241643651337650206) (lf 1335435) (lf 1335435)) (node (lf 64324987412517) (lf 137998105182220) (lf 64324987412517) (lf 64324987412517)) (node (lf 827427) (lf 140750777122886) (lf 827427) (lf 827427)) (lf 141304359002305)) (node (node (lf 13758734477) (lf 7527136367765052981292) (lf 13758734477) (lf 13758734477)) (node (lf 1564827) (lf 1071941933532561430) (lf 1564827) (lf 1564827)) (node (lf 1621357445551800420) (lf 1062957276547874884) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3244337)) (node (node (lf 1302559) (lf 963875885587890230) (lf 1302559) (lf 1302559)) (node (lf 680003) (lf 17181925424) (lf 680003) (lf 680003)) (lf 132507192090799) (lf 3539327)) (node (node (lf 11611234443) (lf 1144037464345657420) (lf 11611234443) (lf 11611234443)) (node (lf 16040648847) (lf 140754334613612) (lf 16040648847) (lf 16040648847)) (lf 140204444672215) (lf 123157516673078))) (node (node (node (lf 11074117765) (lf 900818892124225566) (lf 11074117765) (lf 11074117765)) (node (lf 9002839869819446395028) (lf 138001058480142) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1925283) (lf 140749837615126) (lf 1925283) (lf 1925283)) (lf 9482770506747171700960)) (node (node (lf 10671480971) (lf 136353804550188) (lf 10671480971) (lf 10671480971)) (node (lf 8389107765) (lf 1044925283906158628) (lf 8389107765) (lf 8389107765)) (node (lf 16175145161) (lf 1071984262045827152) (lf 16175145161) (lf 16175145161)) (lf 3547567)) (node (node (lf 1368227) (lf 9372080996614564446262) (lf 1368227) (lf 1368227)) (node (lf 179227241013314) (lf 891820488761327684) (lf 179227241013314) (lf 179227241013314)) (lf 62129856946281) (lf 1134996726899245086)) (node (node (lf 90673421238059478307651596) (lf 10402881584) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7852417093) (lf 738665111048454152) (lf 7852417093) (lf 7852417093)) (lf 9372058511608756486326) (lf 136352327295040))) (node (node (node (lf 9597689991) (lf 8855301933377975222302) (lf 9597689991) (lf 9597689991)) (node (lf 135801968418967) (lf 90170356564004) (lf 135801968418967) (lf 135801968418967)) (node (lf 15638241477) (lf 1062950678135930916) (lf 15638241477) (lf 15638241477)) (lf 3244301)) (node (node (lf 10000416900) (lf 918844286823923758) (lf 10000416900) (lf 10000416900)) (node (lf 4228309039) (lf 1130511269750145062) (lf 4228309039) (lf 4228309039)) (lf 59930162339885) (lf 3318163)) (node (node (lf 125905692565637) (lf 1135024766727454784) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514207752328) (lf 1044943975603830854) (lf 110514207752328) (lf 110514207752328)) (lf 132507124990184) (lf 136350985904172)) (node (node (lf 25841409253391) (lf 1130511267736879112) (lf 25841409253391) (lf 25841409253391)) (node (lf 1810635) (lf 882806691430170636) (lf 1810635) (lf 1810635)) (lf 1024123) (lf 123158993141827))) (node (node (node (lf 1138699) (lf 1080987066475347998) (lf 1138699) (lf 1138699)) (node (lf 12953526453) (lf 129752775164012) (lf 12953526453) (lf 12953526453)) (node (lf 7449927719) (lf 129754720993328) (lf 7449927719) (lf 7449927719)) (lf 3178789)) (node (node (lf 118209782145159) (lf 1008906384169156660) (lf 118209782145159) (lf 118209782145159)) (node (lf 1581121) (lf 107762541953072) (lf 1581121) (lf 1581121)) (lf 139104127590573) (lf 3252619)) (node (node (lf 12416508041) (lf 131956429357168) (lf 12416508041) (lf 12416508041)) (node (lf 59928551661581) (lf 138004682096720) (lf 59928551661581) (lf 59928551661581)) (lf 139104664576181) (lf 136351120121902)) (node (node (lf 35737416622125) (lf 698136016963354636) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826911) (lf 101165137297430) (lf 1826911) (lf 1826911)) (lf 9335178535360133824700) (lf 16644833475))))) (node (node (node (node (node (lf 90119) (lf 139653010448510) (lf 90119) (lf 90119)) (node (lf 1466419) (lf 747682759690207244) (lf 1466419) (lf 1466419)) (node (lf 1827031) (lf 140748629639206) (lf 1827031) (lf 1827031)) (lf 141304358953199)) (node (node (lf 11476787339) (lf 9372026940224896368670) (lf 11476787339) (lf 11476787339)) (node (lf 516157) (lf 17181925524) (lf 516157) (lf 516157)) (node (lf 16577798375) (lf 129749620490288) (lf 16577798375) (lf 16577798375)) (lf 3162407)) (node (node (lf 963870386419851398) (lf 123158725558324) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 175926223028272) (lf 16844980272) (lf 175926223028272) (lf 175926223028272)) (lf 8855504637150434525356) (lf 3391869)) (node (node (lf 15637717129) (lf 1135039060915486832) (lf 15637717129) (lf 15637717129)) (node (lf 1062970472097464516) (lf 1130533264412213352) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 1135043461982863588) (lf 109963243708468))) (node (node (node (lf 872488965) (lf 8855211861385427648542) (lf 872488965) (lf 872488965)) (node (lf 101716973740181) (lf 1071941932861472780) (lf 101716973740181) (lf 101716973740181)) (node (lf 1892581) (lf 140753461477486) (lf 1892581) (lf 1892581)) (lf 141304358904001)) (node (node (lf 25840603750407) (lf 918844286689706028) (lf 25840603750407) (lf 25840603750407)) (node (lf 1400987) (lf 1130494776941264932) (lf 1400987) (lf 1400987)) (node (lf 197919610052708) (lf 1062977067757174888) (lf 197919610052708) (lf 197919610052708)) (lf 3424567)) (node (node (lf 12819095703) (lf 1080973873946427446) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 12349300816) (lf 1613893) (lf 1613893)) (lf 140203907735727) (lf 819741998096760862)) (node (node (lf 8633859947400709554314) (lf 138553499238524) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130856783495310) (lf 140753998405750) (lf 130856783495310) (lf 130856783495310)) (lf 140204310421719) (lf 1144014371850010678))) (node (node (node (lf 7231862348606289805445) (lf 7084369466302363254814) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 65424633258023) (lf 85221681266702) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315726437) (lf 1153049058022850582) (lf 7315726437) (lf 7315726437)) (lf 9482761497348356702400)) (node (node (lf 9597722761) (lf 900818893197967406) (lf 9597722761) (lf 9597722761)) (node (lf 12953559213) (lf 1130534359360454692) (lf 12953559213) (lf 12953559213)) (node (lf 16040960235) (lf 140753461166160) (lf 16040960235) (lf 16040960235)) (lf 3342661)) (node (node (lf 10773132750418740527108) (lf 136352865189952) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15503794375) (lf 1130531062973005892) (lf 15503794375) (lf 15503794375)) (lf 62129856716849) (lf 810742501865848876)) (node (node (lf 1062952877763674276) (lf 1130481580922486792) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 135804116066455) (lf 140746615816200) (lf 135804116066455) (lf 135804116066455)) (lf 141303956299961) (lf 112163609141324))) (node (node (node (lf 11208351879) (lf 1080973872335814686) (lf 11208351879) (lf 11208351879)) (node (lf 9076653869361651925158) (lf 9933119536) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16443547845) (lf 1062939679261327396) (lf 16443547845) (lf 16443547845)) (lf 3375389)) (node (node (lf 1237015) (lf 1135017068938100782) (lf 1237015) (lf 1237015)) (node (lf 8523341855) (lf 1130531060959739942) (lf 8523341855) (lf 8523341855)) (lf 132507057873069) (lf 3178857)) (node (node (lf 10847144912192639614982) (lf 1144037463540351040) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1679563) (lf 1130534361642156102) (lf 1679563) (lf 1679563)) (lf 16577896691) (lf 864786796906020910)) (node (node (lf 91277957943850287122169894) (lf 1044920334828765192) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 2056415) (lf 828744804337893390) (lf 2056415) (lf 2056415)) (lf 2056427) (lf 15034138691)))) (node (node (node (node (lf 1335429) (lf 1144046257687216240) (lf 1335429) (lf 1335429)) (node (lf 12282405043) (lf 101165472776204) (lf 12282405043) (lf 12282405043)) (node (lf 1826975) (lf 17181081648) (lf 1826975) (lf 1826975)) (lf 9445881521099734106302)) (node (node (lf 5167489029) (lf 7527055302971760164908) (lf 5167489029) (lf 5167489029)) (node (lf 1564861) (lf 137998776008726) (lf 1564861) (lf 1564861)) (node (lf 16040911047) (lf 1071984262045827120) (lf 16040911047) (lf 16040911047)) (lf 3244331)) (node (node (lf 1269907) (lf 136353804615732) (lf 1269907) (lf 1269907)) (node (lf 12953559225) (lf 138004547862576) (lf 12953559225) (lf 12953559225)) (lf 1957999) (lf 3506557)) (node (node (lf 127554490237064) (lf 1144052857240010876) (lf 127554490237064) (lf 127554490237064)) (node (lf 8707854107422429315212) (lf 1130538761970434152) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1135041812513980596) (lf 136351522775092))) (node (node (node (lf 4630618117) (lf 7084333437505344225310) (lf 4630618117) (lf 4630618117)) (node (lf 134702591025317) (lf 1107970729880502284) (lf 134702591025317) (lf 134702591025317)) (node (lf 1876131) (lf 828752501456273430) (lf 1876131) (lf 1876131)) (lf 141304224751809)) (node (node (lf 11745222795) (lf 136352865026092) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 138001058660388) (lf 1548349) (lf 1548349)) (node (lf 15638257865) (lf 140753327554668) (lf 15638257865) (lf 15638257865)) (lf 3506491)) (node (node (lf 1843359) (lf 136353804632118) (lf 1843359) (lf 1843359)) (node (lf 125907571875973) (lf 129754721378412) (lf 125907571875973) (lf 125907571875973)) (lf 16040943791) (lf 109964250300446)) (node (node (lf 33538393350181) (lf 1144052858179534972) (lf 33538393350181) (lf 33538393350181)) (node (lf 184725470322764) (lf 101165002981384) (lf 184725470322764) (lf 184725470322764)) (lf 140204310323383) (lf 918839888039215168))) (node (node (node (lf 2617319431) (lf 1116992773749653534) (lf 2617319431) (lf 2617319431)) (node (lf 11437512784544503578662) (lf 1062934733740933134) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7315693637) (lf 1153055655092715542) (lf 7315693637) (lf 7315693637)) (lf 3514795)) (node (node (lf 9530605704) (lf 1116992774823395374) (lf 9530605704) (lf 9530605704)) (node (lf 16980091053) (lf 140748495478820) (lf 16980091053) (lf 16980091053)) (node (lf 9224444023324234301610) (lf 9076870070726705397868) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3342663)) (node (node (lf 11611185285) (lf 1008918479602548800) (lf 11611185285) (lf 11611185285)) (node (lf 14430036103) (lf 1130534361507938372) (lf 14430036103) (lf 14430036103)) (lf 62129454063665) (lf 109964250415148)) (node (node (lf 1062952877763625100) (lf 747682759421771784) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1108003719927611542) (lf 675621317361451020) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 136905641238713) (lf 15034024099))) (node (node (node (lf 13356032135) (lf 1008918477320847390) (lf 13356032135) (lf 13356032135)) (node (lf 9076653868811560468630) (lf 16845832340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892455) (lf 140748494864420) (lf 1892455) (lf 1892455)) (lf 3490077)) (node (node (lf 30238650327059) (lf 1117004869451481134) (lf 30238650327059) (lf 30238650327059)) (node (lf 17114341567) (lf 1098969578946330662) (lf 17114341567) (lf 17114341567)) (lf 139104396091621) (lf 3342697)) (node (node (lf 15503646887) (lf 9372081002112122585152) (lf 15503646887) (lf 15503646887)) (node (lf 1663115) (lf 140750777180230) (lf 1663115) (lf 1663115)) (lf 16577880243) (lf 918841538044854318)) (node (node (lf 131404458746023) (lf 1071941932593037320) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728667) (lf 1153012773601722382) (lf 1728667) (lf 1728667)) (lf 14020088513050675347516) (lf 16644751427)))) (node (node (node (node (lf 1335431) (lf 139654620758083) (lf 1335431) (lf 1335431)) (node (lf 16308953267) (lf 891797947766325260) (lf 16308953267) (lf 16308953267)) (node (lf 140752589668572) (lf 130854232948846) (lf 140752589668572) (lf 140752589668572)) (lf 141304359002361)) (node (node (lf 13758472331) (lf 1008905284120641580) (lf 13758472331) (lf 13758472331)) (node (lf 2056381) (lf 85222218137622) (lf 2056381) (lf 2056381)) (node (lf 15503777959) (lf 140753326932016) (lf 15503777959) (lf 15503777959)) (lf 3408175)) (node (node (lf 2326588) (lf 1135030263480287284) (lf 2326588) (lf 2326588)) (node (lf 565315) (lf 138005084799024) (lf 565315) (lf 565315)) (lf 13503521126143666995246) (lf 3408255)) (node (node (lf 3154485291) (lf 1080987069562355788) (lf 3154485291) (lf 3154485291)) (node (lf 16040681615) (lf 1130537662727225452) (lf 16040681615) (lf 16040681615)) (lf 136905775538391) (lf 918834390481076278))) (node (node (node (lf 11074084997) (lf 8855220868584682405918) (lf 11074084997) (lf 11074084997)) (node (lf 6936804533563976614036) (lf 747682759824424974) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1892515) (lf 101165136478230) (lf 1892515) (lf 1892515)) (lf 141303956250849)) (node (node (lf 11745353871) (lf 8855355984270085161004) (lf 11745353871) (lf 11745353871)) (node (lf 8389140541) (lf 1130512369127571492) (lf 8389140541) (lf 8389140541)) (node (lf 15638241481) (lf 140750776565830) (lf 15638241481) (lf 15638241481)) (lf 3408193)) (node (node (lf 319523) (lf 136354475720758) (lf 319523) (lf 319523)) (node (lf 1026930679425286276) (lf 17181376667) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 17114718383) (lf 1080953531370700830)) (node (node (lf 59926403915789) (lf 138555109933180) (lf 59926403915789) (lf 59926403915789)) (node (lf 14430134419) (lf 828744803935240200) (lf 14430134419) (lf 14430134419)) (lf 9372063017957968232630) (lf 123158390112320))) (node (node (node (lf 2617434119) (lf 7527136360068471586846) (lf 2617434119) (lf 2617434119)) (node (lf 101717107859607) (lf 140754333843470) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778560549) (lf 90165322580004) (lf 6778560549) (lf 6778560549)) (lf 3227913)) (node (node (lf 14161207443) (lf 1116998272381616174) (lf 14161207443) (lf 14161207443)) (node (lf 4362592303) (lf 101166211096614) (lf 4362592303) (lf 4362592303)) (lf 68727060930605) (lf 3359067)) (node (node (lf 15369281669) (lf 123159665180736) (lf 15369281669) (lf 15369281669)) (node (lf 128106595147913) (lf 140754334285892) (lf 128106595147913) (lf 128106595147913)) (lf 141303419347177) (lf 123156845584428)) (node (node (lf 26941189316623) (lf 101165472743432) (lf 26941189316623) (lf 26941189316623)) (node (lf 1558312547588390986) (lf 1153011673955860492) (lf 1558312547588390986) (lf 1558312547588390986)) (lf 1153058410315284664) (lf 16644636835))) (node (node (node (lf 1122437) (lf 136353804435486) (lf 1122437) (lf 1122437)) (node (lf 12953526455) (lf 10403086416) (lf 12953526455) (lf 12953526455)) (node (lf 7047274535) (lf 140748628820006) (lf 7047274535) (lf 7047274535)) (lf 3440927)) (node (node (lf 100615985488007) (lf 136354475655214) (lf 100615985488007) (lf 100615985488007)) (node (lf 12819226783) (lf 12349300784) (lf 12819226783) (lf 12819226783)) (lf 139104396091565) (lf 3162479)) (node (node (lf 12416508069) (lf 15034138824) (lf 12416508069) (lf 12416508069)) (node (lf 59928820162629) (lf 129752774836304) (lf 59928820162629) (lf 59928820162629)) (lf 8389566517) (lf 123158389964846)) (node (node (lf 1071952929991475342) (lf 1107970729612066824) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 15101305037) (lf 9076861011850404134926) (lf 15101305037) (lf 15101305037)) (lf 9445872513900345131196) (lf 131956428636227)))) (node (node (node (node (lf 1335443) (lf 7084324430306089467934) (lf 1335443) (lf 1335443)) (node (lf 1387141674136125476) (lf 1044920335097200652) (lf 1387141674136125476) (lf 1387141674136125476)) (node (lf 876647) (lf 134150351650896) (lf 876647) (lf 876647)) (lf 141304358969585)) (node (node (lf 112711552835717) (lf 963875884916801580) (lf 112711552835717) (lf 112711552835717)) (node (lf 2056383) (lf 1130534358420930582) (lf 2056383) (lf 2056383)) (node (lf 1621357445551800420) (lf 127555697705040) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3391797)) (node (node (lf 1288063580368977934) (lf 1008911881861595190) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1614019) (lf 107764488822852) (lf 1614019) (lf 1614019)) (lf 140203907735783) (lf 774708756708950046)) (node (node (lf 15772000427) (lf 1117024662674341964) (lf 15772000427) (lf 15772000427)) (node (lf 130856783528134) (lf 1108016360619688046) (lf 130856783528134) (lf 130856783528134)) (lf 140204444672183) (lf 123158390030390))) (node (node (node (lf 13221601413) (lf 7527082316872943042590) (lf 13221601413) (lf 13221601413)) (node (lf 9002857884217955877012) (lf 882790748645785614) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990851) (lf 8781532967083465801750) (lf 1990851) (lf 1990851)) (lf 9482770506747171700928)) (node (node (lf 11745222795) (lf 1080987067414872108) (lf 11745222795) (lf 11745222795)) (node (lf 499757) (lf 1130531060825522212) (lf 499757) (lf 499757)) (node (lf 16712016073) (lf 140753058463824) (lf 16712016073) (lf 16712016073)) (lf 3178821)) (node (node (lf 1400995) (lf 918844288031883328) (lf 1400995) (lf 1400995)) (node (lf 179225160597510) (lf 1130512371275055172) (lf 179225160597510) (lf 179225160597510)) (lf 62129856946257) (lf 1144003926154002462)) (node (node (lf 90673421238057828838834188) (lf 129752774959212) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 958533) (lf 1153012773199069192) (lf 958533) (lf 958533)) (lf 141303956300021) (lf 1135012670153392192))) (node (node (node (lf 10134560903) (lf 1116998271307874334) (lf 10134560903) (lf 10134560903)) (node (lf 105015642742935) (lf 137999716352036) (lf 105015642742935) (lf 105015642742935)) (node (lf 15638241445) (lf 1107986674409717796) (lf 15638241445) (lf 15638241445)) (lf 3162383)) (node (node (lf 12080816274) (lf 117661167370286) (lf 12080816274) (lf 12080816274)) (node (lf 4228309023) (lf 891803996086911014) (lf 4228309023) (lf 4228309023)) (lf 68726792233005) (lf 3514795)) (node (node (lf 8412526040113556504708) (lf 1144031965982212160) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1044945627757707400) (lf 1130531063107223622) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140753663541484) (lf 1135001675037114412)) (node (node (lf 61026049810447) (lf 891797947497889800) (lf 61026049810447) (lf 61026049810447)) (node (lf 2056413) (lf 101164465651724) (lf 2056413) (lf 2056413)) (lf 1040507) (lf 123158994116684))) (node (node (node (lf 1006739467) (lf 136354475524126) (lf 1006739467) (lf 1006739467)) (node (lf 136902151184565) (lf 129752305197164) (lf 136902151184565) (lf 136902151184565)) (node (lf 7986798663) (lf 134152767569968) (lf 7986798663) (lf 7986798663)) (lf 3195173)) (node (node (lf 819742003734659206) (lf 900825490670485556) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1441187619047702576) (lf 138001863180336) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 130307497500845) (lf 3449251)) (node (node (lf 15637880999) (lf 16644833480) (lf 15637880999) (lf 15637880999)) (node (lf 112713566560397) (lf 134150821412944) (lf 112713566560397) (lf 112713566560397)) (lf 139104933028069) (lf 136351119335470)) (node (node (lf 62125695688749) (lf 85222084411404) (lf 62125695688749) (lf 62125695688749)) (node (lf 8523603999) (lf 82473304850454) (lf 8523603999) (lf 8523603999)) (lf 14093884496544902529086) (lf 138553498501155))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139653010145347) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691421747) (lf 1130494775330652172) (lf 3691421747) (lf 3691421747)) (node (lf 17114587351) (lf 12349243440) (lf 17114587351) (lf 17114587351)) (lf 141304358953183)) (node (node (lf 7453250302387237781643) (lf 1144050655398182942) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 516147) (lf 738675561106538518) (lf 516147) (lf 516147)) (node (lf 15638257863) (lf 130849266335792) (lf 15638257863) (lf 15638257863)) (lf 3227943)) (node (node (lf 188425) (lf 1144024268595511348) (lf 188425) (lf 188425)) (node (lf 175926223011888) (lf 127553751547952) (lf 175926223011888) (lf 175926223011888)) (lf 9298240007368015970476) (lf 3416479)) (node (node (lf 15637880969) (lf 1144046260170244208) (lf 15637880969) (lf 15637880969)) (node (lf 990904631520952460) (lf 1071984265065775208) (lf 990904631520952460) (lf 990904631520952460)) (lf 9298276040563618513076) (lf 123157383241780))) (node (node (node (lf 2483101701) (lf 1116987276191432734) (lf 2483101701) (lf 2483101701)) (node (lf 99517816152213) (lf 1130534357749841932) (lf 99517816152213) (lf 99517816152213)) (node (lf 1925349) (lf 140753864130676) (lf 1925349) (lf 1925349)) (lf 141304358772929)) (node (node (lf 9961448981879698046982) (lf 117661167353900) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 2056363) (lf 90170355744804) (lf 2056363) (lf 2056363)) (node (lf 136905372803303) (lf 1071984267011932264) (lf 136905372803303) (lf 136905372803303)) (lf 3359035)) (node (node (lf 12819095695) (lf 1008918478931460150) (lf 12819095695) (lf 12819095695)) (node (lf 11953940561512599404548) (lf 16845832272) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 16175194287) (lf 864780749256523806)) (node (node (lf 1417261) (lf 139653010866302) (lf 1417261) (lf 1417261)) (node (lf 1071978770662473870) (lf 140754334695542) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 140204310421687) (lf 1144014369366499382))) (node (node (node (lf 1105927) (lf 900819991635869726) (lf 1105927) (lf 1105927)) (node (lf 65424633258007) (lf 137998239399950) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852597349) (lf 9076861016248450646038) (lf 7852597349) (lf 7852597349)) (lf 3162371)) (node (node (lf 1171597) (lf 1008905284254859310) (lf 1171597) (lf 1171597)) (node (lf 16980123837) (lf 1130537657895387172) (lf 16980123837) (lf 16980123837)) (node (lf 15906726059) (lf 8781713156148537688168) (lf 15906726059) (lf 15906726059)) (lf 3162439)) (node (node (lf 10773348923200854310916) (lf 1135017070146060352) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 13490512007) (lf 1062957274601717828) (lf 13490512007) (lf 13490512007)) (lf 62129722695761) (lf 819749701120606252)) (node (node (lf 1062944631225090188) (lf 85222084378632) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1108007568553951430) (lf 9076861008551869251592) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 136905775456441) (lf 112163609403468))) (node (node (node (lf 13355835527) (lf 136352864911390) (lf 13355835527) (lf 13355835527)) (node (lf 9076653869361651925142) (lf 16845537328) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16443547813) (lf 1071946878650286116) (lf 16443547813) (lf 16443547813)) (lf 3391773)) (node (node (lf 2080563219) (lf 1144024268192858158) (lf 2080563219) (lf 2080563219)) (node (lf 12953575607) (lf 1062940781927301158) (lf 12953575607) (lf 12953575607)) (lf 139104127639757) (lf 3211625)) (node (node (lf 12282355879) (lf 9372026958916594040896) (lf 12282355879) (lf 12282355879)) (node (lf 15772262603) (lf 1098987171132375110) (lf 15772262603) (lf 15772262603)) (lf 16443662547) (lf 109962841055278)) (node (node (lf 91277957943850287122169870) (lf 1130531058946473992) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1826971) (lf 1153003977508569102) (lf 1826971) (lf 1826971)) (lf 2072701) (lf 15034138819)))) (node (node (node (node (lf 1597573) (lf 138555109433468) (lf 1597573) (lf 1597573)) (node (lf 12148170899) (lf 138001058463756) (lf 12148170899) (lf 12148170899)) (node (lf 17114587295) (lf 107764488765508) (lf 17114587295) (lf 17114587295)) (lf 9445881521099733975230)) (node (node (lf 5167751181) (lf 1008901985585709100) (lf 5167751181) (lf 5167751181)) (node (lf 1548467) (lf 138001058545686) (lf 1548467) (lf 1548467)) (node (lf 16040911015) (lf 140753058463792) (lf 16040911015) (lf 16040911015)) (lf 3375405)) (node (node (lf 1269899) (lf 1144031965176905780) (lf 1269899) (lf 1269899)) (node (lf 17248559293) (lf 130852286480432) (lf 17248559293) (lf 17248559293)) (lf 69826572574767) (lf 3539325)) (node (node (lf 127555698213000) (lf 123159665279052) (lf 127555698213000) (lf 127555698213000)) (node (lf 1062970472097415308) (lf 140754334580840) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 1135043461982748852) (lf 1135006073083625524))) (node (node (node (lf 4630814725) (lf 900815593589293086) (lf 4630814725) (lf 4630814725)) (node (lf 134702591025301) (lf 1130538755796418572) (lf 134702591025301) (lf 134702591025301)) (node (lf 1925351) (lf 738672807629848598) (lf 1925351) (lf 1925351)) (lf 141304224686305)) (node (node (lf 1171595) (lf 1135017068803883052) (lf 1171595) (lf 1171595)) (node (lf 4362575925) (lf 882795697320525860) (lf 4362575925) (lf 4362575925)) (node (lf 136905372803301) (lf 140753461772398) (lf 136905372803301) (lf 136905372803301)) (lf 3522875)) (node (node (lf 1843393) (lf 1135024766056366134) (lf 1843393) (lf 1843393)) (node (lf 1026932878649893058) (lf 138004548485228) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 17114718439) (lf 123156242350110)) (node (node (lf 26941055082509) (lf 136355549806704) (lf 26941055082509) (lf 26941055082509)) (node (lf 22549495889) (lf 81372987916296) (lf 22549495889) (lf 22549495889)) (lf 140204310192311) (lf 117660629622848))) (node (node (node (lf 4764803079) (lf 9297978755151535980574) (lf 4764803079) (lf 4764803079)) (node (lf 11437512784544503578646) (lf 1130533258372415502) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7315693605) (lf 747687701318516772) (lf 7315693605) (lf 7315693605)) (lf 3547567)) (node (node (lf 10134659219) (lf 900825490267832366) (lf 10134659219) (lf 10134659219)) (node (lf 1135012671898681516) (lf 140754334023716) (lf 1135012671898681516) (lf 1135012671898681516)) (lf 1941613) (lf 3178833)) (node (node (lf 15369347237) (lf 8855355995265201438784) (lf 15369347237) (lf 15369347237)) (node (lf 8486466154191170060422) (lf 1130537660042870852) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507192107241) (lf 918828892922937388)) (node (node (lf 1433647) (lf 1130494775062216712) (lf 1433647) (lf 1433647)) (node (lf 1108007568553853078) (lf 1153003977374351372) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 141303956185273) (lf 15034024131))) (node (node (node (lf 1122313) (lf 8855355976573503766558) (lf 1122313) (lf 1122313)) (node (lf 106115288719541) (lf 107762542608452) (lf 106115288719541) (lf 106115288719541)) (node (lf 7449944167) (lf 8707908128071660404772) (lf 7449944167) (lf 7449944167)) (lf 3522845)) (node (node (lf 100615985488019) (lf 123159665033262) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819292335) (lf 1130537658029604902) (lf 12819292335) (lf 12819292335)) (lf 132507057823949) (lf 3195245)) (node (node (lf 100617059360903) (lf 117661436018764) (lf 100617059360903) (lf 100617059360903)) (node (lf 15772246155) (lf 140754334302278) (lf 15772246155) (lf 15772246155)) (lf 9224480056519836713138) (lf 117659421663278)) (node (node (lf 131403384938639) (lf 1130534357481406472) (lf 131403384938639) (lf 131403384938639)) (node (lf 2056395) (lf 101164599607310) (lf 2056395) (lf 2056395)) (lf 141304224719085) (lf 138552827412547)))) (node (node (node (node (lf 1597575) (lf 1144052854756982908) (lf 1597575) (lf 1597575)) (node (lf 16308920467) (lf 1130512367516958732) (lf 16308920467) (lf 16308920467)) (node (lf 843877) (lf 134152767832180) (lf 843877) (lf 843877)) (lf 141304359002353)) (node (node (lf 11610988677) (lf 1008906383632285740) (lf 11610988677) (lf 11610988677)) (node (lf 1564851) (lf 1130531059885998102) (lf 1564851) (lf 1564851)) (node (lf 9076870068535266164902) (lf 140753461166128) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3457327)) (node (node (lf 19059408908) (lf 1144037462735044660) (lf 19059408908) (lf 19059408908)) (node (lf 581699) (lf 138005219033136) (lf 581699) (lf 581699)) (lf 140203907735787) (lf 3473791)) (node (node (lf 90068884478223274941366282) (lf 136354475901004) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040845511) (lf 1108015261108060268) (lf 16040845511) (lf 16040845511)) (lf 136905775538359) (lf 117659958534198))) (node (node (node (lf 13221568645) (lf 9297942726354516951070) (lf 13221568645) (lf 13221568645)) (node (lf 9002857885867424759972) (lf 85221681004558) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1990891) (lf 140747555078166) (lf 1990891) (lf 1990891)) (lf 141303956250817)) (node (node (lf 1302671) (lf 9371864818334892130348) (lf 1302671) (lf 1302671)) (node (lf 4094074925) (lf 90170356006948) (lf 4094074925) (lf 4094074925)) (node (lf 136905372803273) (lf 9076861042636729712710) (lf 136905372803273) (lf 136905372803273)) (lf 3440961)) (node (node (lf 352291) (lf 1135030263614505014) (lf 352291) (lf 352291)) (node (lf 1026932878448541828) (lf 17181376635) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 9372026984762366017710) (lf 136350381883422)) (node (node (lf 90671650296583557193433100) (lf 139654621560958) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16309182611) (lf 1153003977105915912) (lf 16309182611) (lf 16309182611)) (lf 9150697582724241866934) (lf 1080969474624847936))) (node (node (node (lf 4764917767) (lf 963875883977277470) (lf 4764917767) (lf 4764917767)) (node (lf 135802102669479) (lf 85222218694678) (lf 135802102669479) (lf 135802102669479)) (node (lf 15906709733) (lf 140748494602276) (lf 15906709733) (lf 15906709733)) (lf 3293449)) (node (node (lf 7748434236364146507923) (lf 9298023799943902789678) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362592287) (lf 138001058676774) (lf 4362592287) (lf 4362592287)) (lf 62129722466349) (lf 3391835)) (node (node (lf 99517413499013) (lf 1080981571198910528) (lf 99517413499013) (lf 99517413499013)) (node (lf 128106595131529) (lf 108862053679174) (lf 128106595131529) (lf 128106595131529)) (lf 1153054011731837160) (lf 123158389948460)) (node (node (lf 61026184060967) (lf 138001058430984) (lf 61026184060967) (lf 61026184060967)) (node (lf 1827037) (lf 101164465389580) (lf 1827037) (lf 1827037)) (lf 1153058410315186360) (lf 16644636867))) (node (node (node (lf 13490004101) (lf 1135024764445753374) (lf 13490004101) (lf 13490004101)) (node (lf 136902151184567) (lf 127553751908456) (lf 136902151184567) (lf 136902151184567)) (node (lf 7986864231) (lf 140748629082150) (lf 7986864231) (lf 7986864231)) (lf 3490079)) (node (node (lf 118208171532423) (lf 1135030263077634094) (lf 118208171532423) (lf 118208171532423)) (node (lf 17114325167) (lf 12349038640) (lf 17114325167) (lf 17114325167)) (lf 132507057627309) (lf 3342703)) (node (node (lf 11208532105) (lf 131955758268528) (lf 11208532105) (lf 11208532105)) (node (lf 44535388872717) (lf 138004547862608) (lf 44535388872717) (lf 44535388872717)) (lf 139104933028083) (lf 1080959579020197934)) (node (node (lf 1071961176664260750) (lf 140747891343368) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16980386013) (lf 747680011448008726) (lf 16980386013) (lf 16980386013)) (lf 9445872513900345000124) (lf 131956429316208)))) (node (node (node (node (lf 1597587) (lf 900814494077648926) (lf 1597587) (lf 1597587)) (node (lf 11363716799950764785700) (lf 1130531059214909452) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 843843) (lf 1099005862360285288) (lf 843843) (lf 843843)) (lf 141304358969569)) (node (node (lf 918828891447050372) (lf 1008911881190506540) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466539) (lf 1098963531296833558) (lf 1466539) (lf 1466539)) (node (lf 1621357445551800420) (lf 129754720993360) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3424565)) (node (node (lf 1288081174635470870) (lf 9298023804341949300790) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 1630403) (lf 138001864130628) (lf 1630403) (lf 1630403)) (lf 16175194343) (lf 783715955963707422)) (node (node (lf 11745452171) (lf 9372026965513663807564) (lf 11745452171) (lf 11745452171)) (node (lf 122059348295822) (lf 1130538762373087342) (lf 122059348295822) (lf 122059348295822)) (lf 136905775440087) (lf 1080963977066709046))) (node (node (node (lf 11074183301) (lf 1008905283181117470) (lf 11074183301) (lf 11074183301)) (node (lf 9002857885867424645268) (lf 1130511268139532302) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1990819) (lf 1153029266813255702) (lf 1990819) (lf 1990819)) (lf 9482770506747171569856)) (node (node (lf 10671480967) (lf 136354475638828) (lf 10671480967) (lf 10671480967)) (node (lf 8389107757) (lf 1062939682415673380) (lf 8389107757) (lf 8389107757)) (node (lf 9150666052579048063176) (lf 1071986461069115472) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3195205)) (node (node (lf 1466531) (lf 117661167517760) (lf 1466531) (lf 1466531)) (node (lf 1468229558381068294) (lf 107762542051396) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 62129856946225) (lf 1144001175226966046)) (node (node (lf 130303739125901) (lf 698134917183275016) (lf 130303739125901) (lf 130303739125901)) (node (lf 186924762021956) (lf 140746615554056) (lf 186924762021956) (lf 186924762021956)) (lf 136905775554793) (lf 1135012667535679552))) (node (node (node (lf 11208302727) (lf 9298023791147809767454) (lf 11208302727) (lf 11208302727)) (node (lf 135802505322647) (lf 91269868191782) (lf 135802505322647) (lf 135802505322647)) (node (lf 16443613413) (lf 882795692287361060) (lf 16443613413) (lf 16443613413)) (lf 3244303)) (node (node (lf 98966046916740) (lf 123158725509166) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341879) (lf 91269867634726) (lf 8523341879) (lf 8523341879)) (lf 110016382146554406048989228) (lf 3195235)) (node (node (lf 1368103) (lf 1080987068757049408) (lf 1368103) (lf 1368103)) (node (lf 1044945627757707400) (lf 1062958374113345606) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 140753663541480) (lf 1144008874291871788)) (node (node (lf 34637770711055) (lf 1130512367248523272) (lf 34637770711055) (lf 34637770711055)) (node (lf 1810587) (lf 1062950676525318156) (lf 1810587) (lf 1810587)) (lf 2072827) (lf 1080976073842098252))) (node (node (node (lf 2885804043) (lf 1135030262003892254) (lf 2885804043) (lf 2885804043)) (node (lf 16711622837) (lf 130852286791790) (lf 16711622837) (lf 16711622837)) (node (lf 7986798631) (lf 135252279214128) (lf 7986798631) (lf 7986798631)) (lf 3227941)) (node (node (lf 963857191810515078) (lf 1008911881727377460) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1441187619047702576) (lf 108862053597232) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 139104127393965) (lf 3187075)) (node (node (lf 15637733513) (lf 138553499123836) (lf 15637733513) (lf 15637733513)) (node (lf 130306960629957) (lf 138005084799056) (lf 130306960629957) (lf 130306960629957)) (lf 139104933028021) (lf 1144009973803499566)) (node (node (lf 62126769446959) (lf 698140415009931276) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101321431) (lf 140747555897366) (lf 15101321431) (lf 15101321431)) (lf 14093884496544902398014) (lf 138553498820732))))) (node (node (node (node (node (lf 1106053) (lf 139653010710654) (lf 1106053) (lf 1106053)) (node (lf 3557187603) (lf 85221546786828) (lf 3557187603) (lf 3557187603)) (node (lf 14967038111) (lf 130851816718384) (lf 14967038111) (lf 14967038111)) (lf 140204310388927)) (node (node (lf 1155085) (lf 9372080983420424912926) (lf 1155085) (lf 1155085)) (node (lf 417835) (lf 1130494776001740822) (lf 417835) (lf 417835)) (node (lf 15638257831) (lf 17180524592) (lf 15638257831) (lf 15638257831)) (lf 3309863)) (node (node (lf 18790662152) (lf 1008918478797242420) (lf 18790662152) (lf 18790662152)) (node (lf 12953575609) (lf 138004279394352) (lf 12953575609) (lf 12953575609)) (lf 9298226494919463764140) (lf 3441021)) (node (node (lf 101166211170440) (lf 138555109736572) (lf 101166211170440) (lf 101166211170440)) (node (lf 1062962225558880396) (lf 1130534363923857512) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 1135043461982863540) (lf 123157382455348))) (node (node (node (lf 4630585349) (lf 9297933719155262193694) (lf 4630585349) (lf 4630585349)) (node (lf 103916265447573) (lf 1098963530625744908) (lf 103916265447573) (lf 103916265447573)) (node (lf 1990885) (lf 6125057705276382412822) (lf 1990885) (lf 1990885)) (lf 141304224751857)) (node (node (lf 1215997189164187654) (lf 123158725492780) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 2056347) (lf 137999715532836) (lf 2056347) (lf 2056347)) (node (lf 16175145191) (lf 1071986466035187820) (lf 16175145191) (lf 16175145191)) (lf 3391803)) (node (node (lf 8191210140077751713934) (lf 8855355989767643299894) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907840344261) (lf 127555698122856) (lf 125907840344261) (lf 125907840344261)) (lf 17114718443) (lf 864777994370547742)) (node (node (lf 26941055131685) (lf 136355549724784) (lf 26941055131685) (lf 26941055131685)) (node (lf 184725470322764) (lf 666609719791681544) (lf 184725470322764) (lf 184725470322764)) (lf 135805995245751) (lf 109964048228416))) (node (node (node (lf 1006706695) (lf 1008906382692761630) (lf 1006706695) (lf 1006706695)) (node (lf 65424633159703) (lf 1044920335231418382) (lf 65424633159703) (lf 65424633159703)) (node (lf 7047258181) (lf 1153051257046138902) (lf 7047258181) (lf 7047258181)) (lf 3293443)) (node (node (lf 1171593) (lf 900819992709611566) (lf 1171593) (lf 1171593)) (node (lf 12685058221) (lf 1107975678689460260) (lf 12685058221) (lf 12685058221)) (node (lf 16040943819) (lf 9076861061328427384936) (lf 16040943819) (lf 16040943819)) (lf 3227975)) (node (node (lf 10773348927598900822020) (lf 1144024269400817728) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023060679) (lf 1130533261996294212) (lf 127008023060679) (lf 127008023060679)) (lf 62129722695729) (lf 864785697394393132)) (node (node (lf 1062952877763674252) (lf 738675560167014408) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 999917328870719638) (lf 1153051256106614792) (lf 999917328870719638) (lf 999917328870719638)) (lf 141303956283625) (lf 14362935491))) (node (node (node (lf 11208417415) (lf 1135017067864358942) (lf 11208417415) (lf 11208417415)) (node (lf 9076626847213796245654) (lf 12349300884) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15369543845) (lf 1098968476817162276) (lf 15369543845) (lf 15369543845)) (lf 3440925)) (node (node (lf 2080563207) (lf 1008918478394589230) (lf 2080563207) (lf 2080563207)) (node (lf 12953575599) (lf 1130533259983028262) (lf 12953575599) (lf 12953575599)) (lf 139104127639725) (lf 3228009)) (node (node (lf 11745419399) (lf 1135043458425126976) (lf 11745419399) (lf 11745419399)) (node (lf 13758980235) (lf 1107994370387132486) (lf 13758980235) (lf 13758980235)) (lf 16443662515) (lf 109964250431534)) (node (node (lf 131403384971431) (lf 1062934733338279944) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728715) (lf 738668409583337486) (lf 1728715) (lf 1728715)) (lf 1711436586065756220) (lf 131955757547587)))) (node (node (node (node (lf 1138823) (lf 138555109113923) (lf 1138823) (lf 1138823)) (node (lf 16308936883) (lf 882790748511567884) (lf 16308936883) (lf 16308936883)) (node (lf 17248821471) (lf 12349243472) (lf 17248821471) (lf 17248821471)) (lf 9445881521099197104318)) (node (node (lf 9887797121270128132100) (lf 8855220876281263800364) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1548459) (lf 891797948437413910) (lf 1548459) (lf 1548459)) (node (lf 16577781959) (lf 1071986461069115440) (lf 16577781959) (lf 16577781959)) (lf 3457325)) (node (node (lf 19059408908) (lf 1080987067951743028) (lf 19059408908) (lf 19059408908)) (node (lf 17248559289) (lf 138004682096688) (lf 17248559289) (lf 17248559289)) (lf 69826438324271) (lf 3359103)) (node (node (lf 127555698196616) (lf 1080981572004216908) (lf 127555698196616) (lf 127555698196616)) (node (lf 16040681671) (lf 1071986464089030764) (lf 16040681671) (lf 16040681671)) (lf 2023543) (lf 1144013272338382900))) (node (node (node (lf 9463472261) (lf 963865988372480030) (lf 9463472261) (lf 9463472261)) (node (lf 103915996881045) (lf 140754333827084) (lf 103915996881045) (lf 103915996881045)) (node (lf 1990887) (lf 1153011674626949142) (lf 1990887) (lf 1990887)) (lf 141304224686273)) (node (node (lf 11745222791) (lf 1144024268058640428) (lf 11745222791) (lf 11745222791)) (node (lf 4362575917) (lf 1130511269615927332) (lf 4362575917) (lf 4362575917)) (node (lf 16175145189) (lf 140753864425588) (lf 16175145189) (lf 16175145189)) (lf 3350935)) (node (node (lf 15033958558) (lf 1144031965311123510) (lf 15033958558) (lf 15033958558)) (node (lf 918844288368394372) (lf 130854233006190) (lf 918844288368394372) (lf 918844288368394372)) (lf 140203773452463) (lf 123155906060318)) (node (node (lf 59926672416805) (lf 1135039062526099568) (lf 59926672416805) (lf 59926672416805)) (node (lf 184725470322764) (lf 1062930885047582728) (lf 184725470322764) (lf 184725470322764)) (lf 9372063017957968363734) (lf 123158188548160))) (node (node (node (lf 2617368583) (lf 9371765731446508404766) (lf 2617368583) (lf 2617368583)) (node (lf 11437512780695877238806) (lf 1071941932995690510) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 7852564549) (lf 747687703466000420) (lf 7852564549) (lf 7852564549)) (lf 3178761)) (node (node (lf 12013707411) (lf 963875885051019310) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 91269867372582) (lf 1564735) (lf 1564735)) (lf 68726792478797) (lf 3244369)) (node (node (lf 12148056197) (lf 1117004870659440704) (lf 12148056197) (lf 12148056197)) (node (lf 128106595147973) (lf 1107993270875504708) (lf 128106595147973) (lf 128106595147973)) (lf 141303419363565) (lf 918841537910636588)) (node (node (lf 26941189349415) (lf 85221278351368) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076798001593970114710) (lf 828752500785184780) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1153058410315284712) (lf 131954818023491))) (node (node (node (lf 145136138895364) (lf 1117004868377739294) (lf 145136138895364) (lf 145136138895364)) (node (lf 12416639157) (lf 108862054236230) (lf 12416639157) (lf 12416639157)) (node (lf 7986815079) (lf 9076861023945032040484) (lf 7986815079) (lf 7986815079)) (lf 3359007)) (node (node (lf 118208171532435) (lf 136353804566574) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819292319) (lf 140748629696550) (lf 12819292319) (lf 12819292319)) (lf 132507057823917) (lf 3244397)) (node (node (lf 127005875364007) (lf 123158994157644) (lf 127005875364007) (lf 127005875364007)) (node (lf 1679437) (lf 127553751547984) (lf 1679437) (lf 1679437)) (lf 2007157) (lf 123156980588590)) (node (node (lf 855780147877691534) (lf 1098963530357309448) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1663131) (lf 140747018207246) (lf 1663131) (lf 1663131)) (lf 139104664527069) (lf 139652339056707)))) (node (node (node (node (lf 1204363) (lf 1144052852273938499) (lf 1204363) (lf 1204363)) (node (lf 1482805) (lf 85221547048972) (lf 1482805) (lf 1482805)) (node (lf 876645) (lf 17181376660) (lf 876645) (lf 876645)) (lf 141304359002337)) (node (node (lf 13758472325) (lf 900825490133614636) (lf 13758472325) (lf 13758472325)) (node (lf 1564843) (lf 1062934734277804054) (lf 1564843) (lf 1564843)) (node (lf 1908841) (lf 107764488208452) (lf 1908841) (lf 1908841)) (lf 3178801)) (node (node (lf 19059408908) (lf 900825490804703286) (lf 19059408908) (lf 19059408908)) (node (lf 614467) (lf 17181138992) (lf 614467) (lf 614467)) (lf 16175194347) (lf 3506559)) (node (node (lf 11745468587) (lf 1135030265090900044) (lf 11745468587) (lf 11745468587)) (node (lf 14966907023) (lf 140753327317100) (lf 14966907023) (lf 14966907023)) (lf 140204444672231) (lf 123157517459510))) (node (node (node (lf 10000375941) (lf 9371729702649489375262) (lf 10000375941) (lf 10000375941)) (node (lf 9002857885867424759956) (lf 137998239137806) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1925315) (lf 101165136740374) (lf 1925315) (lf 1925315)) (lf 141303956119745)) (node (node (lf 1433743) (lf 123159665016876) (lf 1433743) (lf 1433743)) (node (lf 499765) (lf 137999715794980) (lf 499765) (lf 499765)) (node (lf 16712081641) (lf 1062977062656868432) (lf 16712081641) (lf 16712081641)) (lf 3522881)) (node (node (lf 1351843) (lf 1144037462869262390) (lf 1351843) (lf 1351843)) (node (lf 1630279) (lf 17181925560) (lf 1630279) (lf 1630279)) (lf 1974385) (lf 136350045593630)) (node (node (lf 90673421238059478307651620) (lf 1144052858850623612) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1089988771729391762) (lf 828752500516749320) (lf 1089988771729391762) (lf 1089988771729391762)) (lf 9372063017957162926262) (lf 136352328081472))) (node (node (node (lf 4765048839) (lf 1008911880250982430) (lf 4765048839) (lf 4765048839)) (node (lf 135802102669463) (lf 82473305202710) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443580645) (lf 101166076264484) (lf 16443580645) (lf 16443580645)) (lf 3326217)) (node (node (lf 98966046916740) (lf 9371810776238875213870) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523358271) (lf 882796796832153638) (lf 8523358271) (lf 8523358271)) (lf 68726792429645) (lf 3539291)) (node (node (lf 125906229502117) (lf 136353804714048) (lf 125906229502117) (lf 125906229502117)) (node (lf 127556839325892) (lf 138001997496390) (lf 127556839325892) (lf 127556839325892)) (lf 1153054011731837160) (lf 1080958479508570156)) (node (node (lf 61026184060943) (lf 882790748243132424) (lf 61026184060943) (lf 61026184060943)) (node (lf 1810643) (lf 140746883989516) (lf 1810643) (lf 1810643)) (lf 1153058410180968632) (lf 138551888470140))) (node (node (node (lf 1646729) (lf 1144031963700510750) (lf 1646729) (lf 1646729)) (node (lf 16711622839) (lf 138004279754856) (lf 16711622839) (lf 16711622839)) (node (lf 7449927751) (lf 9076861025044543668262) (lf 7449927751) (lf 7449927751)) (lf 3522847)) (node (node (lf 118209782210711) (lf 1144037462332391470) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325151) (lf 16845832240) (lf 17114325151) (lf 17114325151)) (lf 139104127590605) (lf 3482023)) (node (node (lf 15637733541) (lf 139652339662974) (lf 15637733541) (lf 15637733541)) (node (lf 59928820162573) (lf 130852286480464) (lf 59928820162573) (lf 59928820162573)) (lf 136905641320629) (lf 1080971124630487086)) (node (node (lf 1071961176664227982) (lf 140754333794312) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16980353229) (lf 82473304588310) (lf 16980353229) (lf 16980353229)) (lf 9445872513899808129212) (lf 16644833347)))) (node (node (node (node (lf 7158066364012550996100) (lf 7527046288075924013086) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1387172460931489842) (lf 1062934733606715404) (lf 1387172460931489842) (lf 1387172460931489842)) (node (lf 876579) (lf 1108015260638298220) (lf 876579) (lf 876579)) (lf 141304358969537)) (node (node (lf 1171471) (lf 8855301941074556616748) (lf 1171471) (lf 1171471)) (node (lf 1466523) (lf 140754333909014) (lf 1466523) (lf 1466523)) (node (lf 197919140266084) (lf 130854232637520) (lf 197919140266084) (lf 197919140266084)) (lf 3359031)) (node (node (lf 1288081174635470862) (lf 117661167435830) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1663171) (lf 108864000450630) (lf 1663171) (lf 1663171)) (lf 132507192058031) (lf 810737553727979550)) (node (node (lf 15772016811) (lf 131956429471856) (lf 15772016811) (lf 15772016811)) (node (lf 130855441318030) (lf 140753461534830) (lf 130855441318030) (lf 130855441318030)) (lf 136905775440055) (lf 136351656992822))) (node (node (node (lf 13221666949) (lf 8855247890182446678046) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 891797947900542990) (lf 1499191) (lf 1499191)) (node (lf 8929278100447367282850) (lf 1153030366324899862) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 9482770506746634698944)) (node (node (lf 11745222791) (lf 1135030262943416364) (lf 11745222791) (lf 11745222791)) (node (lf 1024061) (lf 1130533259848810532) (lf 1024061) (lf 1024061)) (node (lf 7449976939) (lf 1108015258624950352) (lf 7449976939) (lf 7449976939)) (lf 3227973)) (node (node (lf 1351717) (lf 123158725656640) (lf 1351717) (lf 1351717)) (node (lf 1468229558381068294) (lf 138001863278660) (lf 1468229558381068294) (lf 1468229558381068294)) (lf 62129856913489) (lf 783720904101576748)) (node (node (lf 130303739076749) (lf 1130480481410842632) (lf 130303739076749) (lf 130303739076749)) (node (lf 118211661586583) (lf 140749837500424) (lf 118211661586583) (lf 118211661586583)) (lf 136905775554745) (lf 1144019869408149568))) (node (node (node (lf 13355786375) (lf 918844285750181918) (lf 13355786375) (lf 13355786375)) (node (lf 135801968320663) (lf 137999850569766) (lf 135801968320663) (lf 135801968320663)) (node (lf 15906676933) (lf 891802891542118436) (lf 15906676933) (lf 15906676933)) (lf 3408153)) (node (node (lf 98966046916740) (lf 1080973873409556526) (lf 98966046916740) (lf 98966046916740)) (node (lf 4228243487) (lf 137999850012710) (lf 4228243487) (lf 4228243487)) (lf 139104396091627) (lf 3228003)) (node (node (lf 10846928735012479320070) (lf 136354475802688) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127556839325832) (lf 1130533262130511942) (lf 127556839325832) (lf 127556839325832)) (lf 140753663525096) (lf 810743601377476654)) (node (node (lf 61026049777679) (lf 85221278613512) (lf 61026049777679) (lf 61026049777679)) (node (lf 1827027) (lf 9076861010750892507148) (lf 1827027) (lf 1827027)) (lf 2089211) (lf 136353133387852))) (node (node (node (lf 9597722763) (lf 1144037461258649630) (lf 9597722763) (lf 9597722763)) (node (lf 16711688377) (lf 138004682408046) (lf 16711688377) (lf 16711688377)) (node (lf 6912794663) (lf 17181376560) (lf 6912794663) (lf 6912794663)) (lf 3309861)) (node (node (lf 963870386419851410) (lf 8855301945472603127860) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 175926223028284) (lf 138001997414448) (lf 175926223028284) (lf 175926223028284)) (lf 9298240007368016167116) (lf 3219847)) (node (node (lf 12416491657) (lf 139653010751614) (lf 12416491657) (lf 12416491657)) (node (lf 121509793800333) (lf 138005219033168) (lf 121509793800333) (lf 121509793800333)) (lf 136905641205941) (lf 819754099167117364)) (node (node (lf 62126769446957) (lf 738675560435449868) (lf 62126769446957) (lf 62126769446957)) (node (lf 1843423) (lf 90169886244900) (lf 1843423) (lf 1843423)) (lf 14093884496544365527102) (lf 138553498501187))))))
set_option maxRecDepth 524288 in
private def p24592 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x371e18d803b1b8d37761b183a09bb712fc26e4dd9845a036a111c315048e088c6e88dc19b821b226e5c31d08aa00ec1a78dc787020cc21bfc37f06f60fc220cc4591b950c4e6308419062535966b286888cab164421f44198832105432a8dc69b9b10546b54dc798be01346e68dc700dd373620a8dac8cab19540258dcd189d19566f086550db21a1c6e68de3189d1b7603781050042315c6168bff045a32122dbc6ff0dba108220fc22d0b11106e00b809c86273184189841f0836315c2e28c6902f6313c099804b08fa378432a86d90d0e058c0b08105047e30b45ff8d1b0242376a20dc41b18d2315c0bd8c4f0266012c23e8de10caa1b643438de28837121422a8dcd189e012c6f086570caa1abc36c86f50d0e315c2db8c5d069e12f429b854d18ca314c23c841b03aa144a6e5c34f0979371e0828dc69b5f11fc6b546bd9b5e13fa192c5630bda160a189cc6118c6107c6e68c4f0096315c6f08dd90caa1b6434386510dfe1af46ef8313009604cc242831d069a314c1928c6908fa05846ee81d518c90c961e18dca86270d3c62e8313004e0c941dd85b706f2319c5ff8c6917a208b41238037190a30b26f1c1611bba31940ea8c529bc30c740378021004e31741a784590665377e02581330caa1b64343816302be11e46ee8c648b6f0eec2db8c67045a2ffa6eec3991bb72f9c0e98c529bb317346354dd78cca19c26eac19f055135d66ba86bc8b6f0eec63384570b6d374e099847d048e058a20fc41f18c13746099847f02c5373e0e98160883f372c62f8dcd189e01346e7841e9b8f00846e34dcf8cae1abc3658d829b9b05ec62b4dcb820a30b26e4cdab0d11371e6168d4b17fd371611680dc9b87001c00880d89b831b643434dbf8912180c6c58dbd886a14d220fc41f00dd36ee221849e9b7336d424f4db7867a36d66ab86e2883f2ffc066802101b1106e20f841b1b6707540b04db18a0236be21a85829b5b195c6b2c6af0d960cf219dc31506750f3618e83511ac90f2e1e583df0799335e18d8cd69b4b091c6d24dab8d5e1bac24d447b804a008c5e8422388f60cfa040c037002e020411182a884d31b6432a426784ce0a541344da5826636926d4c009000e03ea6d3c00701f93696239805302c5368e2b185bf0b6908f62cc859b01fd08e611e828d04713686668811c9a2b100c1a083c48e13102429086088b1b0bd468a410387b60f54178860c81ff040c00880fe8b0f166c698450986c60e72282c58d084e161a212c509084a141237bc7090d1f1bdc3474d9f88e2127a6cec46702b5366e26185349b330bb41304d97887a007a64fc0cd01f9326e21184250a6914e664d8c9f0a7232726cac6af0dd5364e37e8d918d8a0cf20a2c131005206cc0a24c85819a0372641c4c30a0d18f62ef85dd0c7916de2b185888b6716cc21785b69903320c64285391901357e1448d5f0e01363e09c8171892205c26c6c31b07e60cd2356c71905121ae435646a38df61a8a6c5c4890c0616c26c4c31b08ce0cd2111c22301ad361e09d8199003d361630185349ad701346b54d8388fe0cf618a833c9b03082c1544d7f807e03626bec139091a10fa6bdc6b70c9d35e61ff839c9aef01bc33dc67b1aeb1bfc3284d738dce1a6637c86989ae312746b7c1611adb1adc37146978dfa1a5a366cd570d9935ae18a833d1ad301bc36286fd0c9d359e0cb81ee9acb00d41994d63887e17842b483f09ac30a243588d5f8e221a926aec2d305f9356e15882fe9ab30c4c1924d578dfa1b126aac3dd07de0e126a9c1310289353e2f08d4e9aa30c4c22383249a9f15941f84d4d888e127a6a5c0cd01b1352620682f70c1d351e2ef84050b5a18326a2c2db01d204726a1c4b50abd34ae1698d2a9a830af426d85e89a7f0bac30745f787ee17da69ec3690bc61024293860f052e132a070c5dd0bea17dc2b1845d087d036e06d800901c134ee2ef85910c1a0f7c2b646618df6198269cc2f50c2134de22c832c9a6b150423684a09a6711240a24d3185e2182a697c213055134b610582629a570acc1804d29819a0402308c5df0c21349e18d81370082007a692c45f06fa0cd2379c6fd0de5293e5288a4f07e11b0636c86c09a471bfc33d4681819e0aa2324c6490d01021608680849a430d8c1c24d1f8a1607d268ec13902e1346e06680fa9a3303040fa4d17832e07d268ac5df081214cc3074d138272124c0b84d118c3a187c30989608cb31be432c46ef8df21bba687c5630b0534361fa82c91a1717742fb4d098dfe1af2683c6c10db219fa682c2c319d9340e34e86fb0ccd340613f84bb0ba9182e2ef860a99ff1af437f86e499fb130c28047078d3a1bec3834cfb832e07c267cc19709f605340e14cf786061c2a67ac087099a33b2679c4890b61338615d8ce099e31c3c3804cef827604f41544ced832e071a2f3c5d90bcd33ae66d82fe99d31acc332c7050cc9339e0a48ce5858e070234dc7050d35338e18f832107e1338626985e899bf082c66ec197058e0aa266dc7030d65231e16982d1118d3366102824c99af118c19946b78dfa1a0a326c64d0d6d1a5637b86948d231c443484cd5819a007a381c7050e05334e358866f8e2219ba668c7170ceb1b6c33a470f8e221c3a325c28d04c50c1616381c28607192c3354283860a0a0c1814ccf85a20c0a666c3690735) (q (ReplayFast.packedGroup 6 0xa5c0e34e0f880637726ffc403078934d60168dff028d0e362398d34870f0e1c1ec838c9c1b11fc02b81d50d113646238833d0d8e355c36786e31b21382e0f6848d1a3934de69b8c6a9c130ed42b580d49c0f15d421f4e05823204ba701c36f09fd144e1728310882f105c2894e0188be37f61c083349bf7082c1194df7833e10fa6f4c3df07ce0e826dacd571b6937461f283ef0739144e0eb851299ff102c093449999fe12626e3c3731aa135266a483a898bb171c62e4dc586c60e0a6e0c2f1055136ee37a8dea9b73117c19a4db58dc6344a69acd330a9634d2251cd330a961adc2514ab7867a14fc55b4db19aae2ffa635c02b18d536461d4849d06de36426d6c40b05de049a6cec03508b20cc26c8c4410661362619e8db50941360e2a884bc9ae3120c2de8de89adb04e400f4d65882a35626a4c6cf0d7d128e37184a1894610542504d4788be377a37cc05f0df1350620681269a7f2ac455983f098b730ac1238c5a9a730dd46ac4d3799fe344a69acd6d1a2534ce0278df69a4b11cc0b04d13888e12721a6c48b06993386238854b18db0cf436683ac98a72ffc6e08c528c97192c1884c6b86ea3542634c5d70ac61752388c0510e211a263448bfe98cf152c2a48c6c98bf0f7c1f3839c8e232ffc23f81d30d111c1638186ae8d131b2c34481608deb0f5437a46fd87fe142237dc49306991be6242834c8deb0f641ce46dd99c61b72370c4731ac91b7e0208d888db3011c6fb46d78a7a1bd236ac04b1b9d088e02b82228da704c469946b98bb235022f5c5d90bd5050e0988142828f04c40a3415f8266057a0b0c13302c117ee2ed85fa8c03176c30045fd8bb617f2357c5d919c117a62ec85e88bff176c2ff42278b76089a33bc6b90ced19b635c866c8caf1abc32b46478db2191a364c6d90d911a7637d869c8d4f1c1435346458e0a1912354c7110d511a7e388869e832b1be40ca46cf8df21b3a002c6fd0009108637084208d571b7c21043d38dae0f4a354c6d307a51a9e36a83d285131aac144468b8d520a22322c6a7051106563458194800b191400246478c8e001262ec5ed08ba36c262bc4350a01314e02b8dd0989f04dc6ce4145889a0512384c5df0e112ffe02b8d828bef17742fb4be78bbe34fa5dcc31b1a491bfe18d8d3681ab042c06a456d8bc215b20d1c13b034518262ef86088c1b177c306460f8bbe183a0adc13702b50cbe18d832e866b0c6c19a44cb8bc6132a2fac5dd0be917ce2ee85f28be317742f8434d863a0d321dbc321076d049e08481268bf317742fc46c5857e179a198c31b06610cb618d832c8d2f102469c4339891e1bfa192c2f11a8d0c562ef8d4881bb01ac68940a9853a0a5c131401180f2004462f80dd00a21a5a029c471062a36e419c401180f21b146278c571b5a2f9c0088c5d00a62ffa053c0a9003d004602780a7002211cc0998c5303a60c946b840a780f20044222844718ce318c62e405380a6033403c8031014d058e23981331772058a029c05318ad072e10b80da838b071414781ca98c7118c1e64c2d8a4a1562192c0790022151c631845f0799014e03c8179185a313c6298dad00a62f9a053c3bb0649014e008807900a611cc09980a698cb130c27f43259b8a319a06ecbff00f237f40088c5318d230b402d8c5f08e234d46328031019a364437e86e3093e12846dd8d4d1bf631ac220853718c6317463385ed09860c6c28080dd064a3802634c01118be37f419f822317fe315c222844718d2319c20f8c5c99bf117c6e3433f88e20c546cf86e30dfa0cfa36dc2ed19bd19ae33582890db61aaa700c2c71b0e07026ffc21701b937f603c8c4f0d8b05e462b46898d5e1a2219fc6c5067d35be1b383889a6b04cc69a81d51add377e1b183889b5b031c03c43c389120f0a6b2c13303aa15046b84d2988e235925dccd6d093d2ade6da849c956b0d8c1cd46d18e0a1b4220fc5bf083d1bae67482fa8dbb353c1f880d3076d196e0998162864b00ec192447b88e236b21e1c6030b5d05c6033813904be05c2192c31b002211c46cf8dbb0882377c631422788ba0c92040c471067901e662b8bb91a521b7462f831d0022125c55b8ab5031604e40358105185a0f0c1298c691a2611bc0e68bff019a346c08c812302422f9c023807900de008423d801f0102089c64240798022195c32786af0dfa1bac32d8d4d014a317403c803f003d1b76008831508e2013419f86c90d8a1b6437e86e90c9e37ec36e8c669bf711146cf4df98176007a694c0111772125c62b818b17fe0414616806704a634a26d9c1331b6537de2398dce9beb111c2368df38a8212726dbc4711b6d107e2b18463083d37c601f8d4a9bdf130c2f684fe9b5736ac32b4d959b2a195a69cc5331a710e5e1cb83f08dff0c7403483c306991bb637f86ec87470d8c1f8439f873e0f841d14ddb8dfa196a37ac1b108960de46ed465d8d060802189c5130d121abc37a40a783a6058434286f90cba029c03d83128d4b1c44352828897a312c421f4419890a1062189c0c917a1004600883129bdb0b1c11d4dcf8266373a6f5c3ff082537a62b185ae8023001c00880d917fd379e22a84c30a9a140a630c5a107950c4e1898bb918c2061462b433386360cca6f2c3e707c20f1234bc0c717cd1a0e34b86829bc70a3c0f74de1884e16ba6efc3810669) (ReplayFast.packedGroup 6 0x27fa764ca23143e110c14882a3038e281c0858299021a280c0f881d50e8206bc4ff8137003e0c745098ec780ae1b823a0c10b021a1d0439f801e9d8b06bc4ff4ec382e6282a276c4b9031604dc00f8153087d138627084ed087d3b06168824905fe1ad635186b49d7f178c26383f09d7b04ec09c81ee9d7703bc07a801e9d7306740fa4eb789d6137c21f4eb58af2160421f4eb3885e108c2c44eb187ce0f841e443a58e1e19bc1718e8d023e142c04f83a49d5f05940f94ea3855e07e47514ead88ca056a755c53303e53aa617a81f78b32101430641f383ee0a5c0f94ea78c3616643844ea58b321a5a751c19303713a863108e9f8a463a5274ec1651d3702a40f84e9988b6056a74bc64d07a53a5617a860e9d130fd47444e9386961422748c2c51a153a3e2868e8d85c60fec2ff4e8b86d60212744c6311a1536f62178dbc834f069c10d4e8784a6019c68d4d1f813e347a742c40917cd3a0e2cd860c9d03191435082489cff05940f84e7d86720e7a73dc19303f606e210ec287034e0872383c5730e0d39e629280b7074139de3148e758afa17d2739c36b015a0212738c16d1b31138e27784e3087d39be16b85fc8bcf0ae42b985e68c5b0b2c3164e69812a39a2736c197016e14cc17a81f49cd714342ff4e698122007a733c149030d399622f833285fb0bf4731ccdb0bd13986165862907ea17d2383c2b90e0e179a72fc6a30ce518b61fa862d1c2d39760a48e411cb717b40e14e41829208d2712c063003d385e2798d0a9c1708b428246f783a609220dbc4d30d5e1bdc0db4cd585c617f4668811e996b353c2c447078e0e087a658c29d038532a614b81c298df081435241bb843206ea08bc08d022d197e08386650cbd2f160e0819b09fd1be6071858f04c91a360b281ee8d17114c70f44a386a61be20e5c06119a90486654868b09462f140908021004a009c6378cb108b60cca090c12109462f14346806e824304840e58399196a385c3454ca98d1632a41a78cb51c16385e3278d5717fe385a705c68d09462f14720806e998f018465fc0cd1a4d32a62518bc51962009c34581cb02420e6465a8d6b08fe385a648cd771c3d307e20a81608d1b04840e584a3178a0134346468b983e1a2c6378ca90452036a1cbc397055131de0318e0a988b112401286510c9e348c35b86d3028e349415a819303c91a2e2518bc5198e1a2c65a84711c492fce0128d7719951a2e0e5839902410796239804b1a4a196c10282d903ca1a5434546d588e61124711468d873232d20e5c4a3178a2fcc02386d51962009c037864f0d6e32fc63b81cb1b9e32420e5cca909462f145f980470daa32c4013806f0ca2348c60f8cbf18ee10542398cc70302072c63741dd8892009423980470ca2193c69186b70da6051c36c8d250cb6081415a81d903ba1a9434681b88dab1b5460f803f09462f145f9804700de04140128c45195238f463746d5997e31dc2518bc517e6193c35b86d5198e1b6464846d58c9e355c60f803f197e31dc22c8bff0daa32d2725cd23039538567258686997f32fc70a8cc68397072c0a34d3588a634d272cc03701bd395e2a584a0997f128c5e28bf31922011c65f4e1380760cba65fc4a3178a32fc03782690dd2384c2504cbf894632fc5e24e4588c60cd265fc025197d332e2248e1e997f391463746f38d320802264c471004a105e2248daa872f13240d1412199960e5c663841718de0484224846d0de5048665f8c4509462f14374826902413956224846d0a82386470f4e5380462f7e023806e882f105c32786b71996128c5e28e4518ee012c6d98c90882f32fc62284a3178a048620b80450096011c63b8bf30242307c65482531a35105e2518bc5082e2f7c728c02300dd32fe2518bc5082e2f7c011804900de32a465f8c6f09462f1466580490c9e1adc0b98c911b6631da727c46700820cca65fc4a3178a012420b8bdf19960e5c66384491c9232fa726c6e91c9709a40374e49804611b429f8dab9b5601ba723c36f1ab11bce24e853f197d105e72084a3178a03145f9804700de03145f98ccb072e331c236864f04d21bcc3748c910a82105c24e4e4582e632a2721c1df1a49390601084a3178a00946378c1f020a31146548e3d819a389a55bc46d156d0e5e6658397196a324471e8e0d18ed38f66658397196a11dc2518bc502ee31bc712c0251ad5335e01f8cd6872f128c5e283970096385a1cbcc1f09462f141cb8021004a009c6378cb108b61b561a78332872f32446658cbf0a86128c5e2806f0ca2194c68486cf072e1b545ef4397872e00f401f8c6f1c6a32c21cbc3a906de0dd465884591c490e461c883969b6711e46d946d5818a324466584a3178a2fcc6548e3d0d6e1b540bd8c769c7b32a471e84a3178a011c71fc64f00dd38f62518bc5004a060463746d588f21b5271dc4570b8e12f271cc36f1c6f114c6ac4e3588a634e2719c477004635aa718c365099538be10582649c5b36c43274e2b88f2012c0ef806f1af735ec0b04e2988ee35aa364c6c90679389e11480d69c4b0d3c1984e238a961272710c6cf0751126624c8d589c3f00a40d68d529ae708046b984a09c3b0b1c6764e1b81320e1a70ccd230dca1272251c0c717e632fc6488ca9030a05e466384a318ed385e63b8e1582f632a2709c54b197d360e2408d829c23))) (q (ReplayFast.packedGroup 6 0x2be45c7c03f14c12c4618984ed162200f45304b1186460c4c276874f00862bcc06d822d0ecf0eec588474f80622982377c3e507390c4e18984ed0dde2d140108a1f0e9e2af401e8a788e9f1a2c33f86c11c6a2dca377c03f14f10c4e27682910546071c377831300ea0f7401a83ef07161d3c01a81b11c46228a189c4ed06261bbc3b3874e8eef01ec047476783620a4415181c707de0f741c489df0a920ddc45988a30eee0c8c3b383608eef275c01f89c48ecf15444fa474f937a00c44fd474b9a923562377c6ef0e96284c03686ff06251d2e37784ed0042013403786511a12348c3a789ff089a1d2a3a7c021021604346938a0f0896388c6ac474b9d8a354c4ff46f1809a151c22184711b551bbe03683130de21bbc1bb8b550dff0e6406546ef8de20fbc1ee83890dde01b418984ed05220a8c0e380cb036201b445186ff07320d6a37fc03f073229ba378c3ef07ba0e2437781b100da13b414882a3038e0cdc378835f11451bc602683771c462dbc020854709920042377c4ed0dde113470f867d0cb206c401086f1011e000c64846f1889a00841bb8e230de20d3c648804d16a91bc61b786fe8ddf0c4c27686ef007a060453346ef83620a4415181c70ece0fbc1ee838900221524459855115951bb66ac86c99aea01ba189c2a305320c4c05b81f48d07094c6d444dd84a603ea189c4ed06263b14364853d0de21bbc4e384dd0d062a8226ec3130de21bbc3a589c709da1b2429e8ec500421d3c68e84dd02f62aa226ec021138e063c55c8253150a012403784430a7a12fc32886ed09ba1d9e1bb80108e9f11ac249848715622ae402684431b551bbe3a584ed06261b2425f8ec50a7a11340a2867d0dde13741bb8e2309da00fc539474b8de213b418986c91d8a00844ff89bd089a354c33c86b70e96280c0258db28e9714f44ff844d0042354c69186e50e96286c0bd8a0a8e9711b424e46f180e613b2364cac1089a288c0a2867f0d821b2436bc03f14f91b26511802116920de46ac431389da00f453e84ed0a7a00cc086810b1a4e008418981b10d92275c36b8ad70d07075423c804b04021a0c0b046d7821a042c693817316351b261bc844b0dae1bc43608d58862714f425f8033137a0c4c7618a028627075423c804b06260582276c2910546071c1f7810b05320f7408684ed0e9604dc09f8d270d92007c1c5874f171e06c47658a2314063b240f8853d03aa286c3bb84b90ecd2e3e18e83dd07de0e2c1518299143e2e3c5a28b5d1ada07c457281d5011a1daa6b6c477005605d40bb89e71702013403785411b2a344a3a7c2910546071c3a5810d02160f741f78d2707161d3c76782910546071c1ee83ef021a042c3a58d2707161d3c09b801f0d9204fc27682991d9607c46b68ed28e9713b414882a3038e042c14c810d1d9a3b74762874f0e9607c409c801f0636388c18d8ecf943e3b545a2474b9d8a1d3c085810d0e823b4c6b68b8f157a07540148ae50272007c3a58ecf170135b63a0874f07de042c1f2810d06ee2ddc1cd81d5063a35b456e4ed38e82042c0868a1f144607545018139003e0c6c7114ec59da63b1450f4ed3835a06c455e4a4f949e075c0e98ae8949f0fbc1f283dd07d628cc0ea8a4e9d9b0a4415181c707de0f745848ecd140d13b614882a3038e0fbc1ee84ed1612281c3648ecd87122a940d9874f06ee2c02364ca0716120fbc08583dd021a04dc693801f07162be418e8379089600ac57e87c51ab201dc36189cf0cae3b4a276c2910546071c1f7810b05320f740868ecd0d9213b40f78ed9026e349c00f838b063a3b8450189f90e22284a770c1b11dca1d0276cc29905220a8c0e38ecd09da07bc36483ef02160f740868ee103623b643a0801f06360e2c772c74f06f23b8e56b81d314753b8650189f913fe074c0d787409db31b240d882910546071c36484ed1d9a10ac1f783e507ba0e241ce874f1db2388a6c9c3e50fbb0c741ce44ed8d920a4415181c71d9a0fbc1ee83890732042c08684ed03621d3c71183771a4e2b745aa801108fe015c0a28d930cf113b6085810d142e15243ee89ff035e1d3c711831b003e10f4215843308721d5c198807709d91f761cc810b021a04dc693801f1c461f743e2807709720d6a76fc2d505fd1d3e085810d0e9a1d3c00f4e239c460ddc1b98a0e9c47285c1bc8b3c8d930a4415181c71d9a042c0868ae50d92007c09b842b1c462d1476c8b5d08fe287c09b8abd005210ac76e83311ad601dc4f34edd87de0f741c44ed987de0f7476b838906613b5e1a8834f0315388e14882a3038e04dc55e8a1f035a0fbc1ee832307163b543a646c985220a8c0e38ecd143e0fbc1ee831b07162d143648ed715791b26572831d16ba11fc18d8b4500561b245c081831ad6279a364cae5063a2d7402b847f06362d1422386c908fe1ba47118b729d9b0fbc08583dd021a04e400f831b063a0e2c7668a1f168a2d740158ed9157a05d40bb89e717023b6e2388d6a9db30c6c5a28ed7835a1d3c76ac37516e53b3e18d8b4508a600ac18e8b5d02fa3b3c4f3474b863a2d74369874b0cfe01dc13489e71da701340374ecd87ba0fbc18d838b1d9a3b2a768ce190da53b361ee83ef06360e2c0d7874f1d9a283c1b98a169d9b0c6c7664ecf809a3242765c31b1d9606c43a78ecd86f20ddc59e4ecb9d86) (q (ReplayFast.packedGroup 6 0x38dc5078e231446130c2a68de70a0237645ff8a0295530ccc00186d70f8a0c4c1f782a305220f740118ad3027e1a2c0e08aa9070a2ce46f38e3316912aa65548ad306360a44151813f03820ccc18980030dae1f1422a810b021a2c7c00f813908721d2425c85011746008c56d8b6b009617b4648845116c92c7e19986d7007e2e8c53741438cf6050a569c33300061b5c3e2831307de0a8c14883e507ba0fac56981c11a7e013401184551c6601bc560864f098615346f38d571c692b4e19980030dae1f145698181163d2b4e011804d1ad20ccc00186d70f8a05dc0c08bff15a52aa6199831300061b5c3e281ad165e193c6ab8d751551388e2a183a895530fbc1f283dd07d634fc554817b1c4538d62808d551bb2388e5ff8aa09bb30c6c240810b05220f7414f83eb021a04e46be801f0652376425e4d75834a0fbc08583e507ba0434693838516df379c1cd4b2f8666000c36b87c51ca201340258adb02f62c7a3e2ca1b13c62dbc5ac8b2f07de042c1ee810d17462ae409b8d27070a0d6c3e2801f007a29d25d1c04d00462c9a597c04d0046042c08683751682349c55c8b279b9a324236bc0030dae2cbc593810d02160c7409c801f007e29d2593c33300062cbc36b8b41021a042c18e8139003e008450d8b6f0d162ae40b98b26965f0434085831d0dae04e400f831305460a4414f83eb08aa2cbc261854d1afa05dc0e085030a02355419484190df6164c599c5750ad92cbe36b817b06262cbc2a98b32965f282c59183ef07ba2e8c1c286d716360dd41998d750a862cba6bac33305460a440bb81c11aea22ca70fc1c1084937be72586509aeb06b45544cd587f633525d1c10d02160c7436b8139003e00fc4f5c17b14cd274e05b8d1c91d305ec4e946d78dfe1b5c4e589df137a2e8c19982a302160a4414c810d03e227ac0ea854311d2349c1a781c1138e06b444448e993be26f41f783dd070a275c1ba88d9097223a236bc33317460c4c22a831d07de0a8c085829107ba043436b8a03009635d41c28b7b00de193c35b8db31bde288a6bac6d71406012c199810b021a349c37f8a9d1736288a36bc33317460c4c22a831d07de0a8c085829107ba043436b83851aea37be261854d0a06070409b814b003d37662ba856d0b8217d26bac023063a042c0868d75026e007c01e8dd9009601bc32786b71b6629f26eccd75021a042c18e8137003e00f452e4d75804635d456e8ad715421a2e3458d071c6935d6011804b00de19443278d230d6e36cc560868b16911b5e1998ba3063a0c4c151810b05220434693834f03821bfc36b804b1ae91b5e086810b1a4e1b5c6bacadd15d22a842a181ad1152154c57746d7804601bc32786b7021a042c6938db3158206b43a486d7003d2e8e00183331436278c5708ba30dfe2e125d1c04b173f008c5cdce151b652dee0118027141d172e2e685cb0be92a76012802313fd2a2659c808f15592a1676d8b388fab10d428344c99c9a344a047c04d0991010e1f783e50735000e199810b021a010c00189bd13ae349c4e38ccb1a461b9454484a080070ccc0018a0f011e12842a58b3c811f008c37286e91a4609a4665806f155a012c58d817315ad000e19983130546042c148810d1a4e070400189ff0892009404786e51a46051c10b810513fa27ec26ec03f1909023e250854b142d000e22f8003021a042c693808f04d21ba4250854b0021023e011810b021201bc082804b15522a1426e8aa08007008c0d68ccb17e6395433e867f1a46000c026865904d21b9404784a106de14dc2a585030faa130c5b040438666010c18949f3809601ba1aec04d0679010e021865104d2342437484a106ba3532021c9f3088e010c68486e5094237d46a68dab1b3e152c2398b230faa284c5b08b6715b6394c12a8c77147d1f5650b8b771ca60e645214043804e0c8c1dd8043141631ac591404380de010c0258aeb1bb22972021c06f009a0414085810d027205cc54e8a6f00861f5254ec1091d0e036c1168a9c93e726f44e98b7b08d611bc23989f31396095468e8173039a271c0d68ccb1ae619fc360835c96f7111c085849f0dca271469183bb0d1627bc4e3822d007a037a544c54b13bd1f5618e801e86bb11cc238846f08da111c24b85370a960d744ef8027077635641b78b7b08ba1f545cd8def17451f5622e8563044e2e7c577874f898635f21aec31d06ba1f545b38b6b077616ec5b2433386662bca1aec31b063a0d72199c333160a042c0848a8901fa03ec11f825304ae2b3c70f8d7502c6012c3a789ce9c3f0fac1f283c5063a042c086801f026e2a9422481630096013c4e780c714692a265448d9796222982544c74f1b2e2a226d5c46f093d365e08289ce9aeb111c2248af900822a926a4c15503812c4608580d88ecf042c086843b1b2d13b663586bf0d9e0dd41d4433386260fbc08583dd021a2c44199801f06360e1418d8af9086e115458b855309fe17b43b34333940e04dc552802905220a8c0e0843902722c441898455066612e42818d551dae0d5457e89cf009a352471f4333826e0a4415181c1087211542768503066635526b6c0c70741352609c8db1159d2e3e216850696232e3c57c8a0700e6273c5808a610042042401e8aa51c6a1b0c32b806f020a012c5798a891d0e2b3a276c553162d0c4e27683131622) (ReplayFast.packedGroup 6 0x18c014822314062b6c7198ae88447000c4de8063005226ec36380610ed22dec0118a071426088c51189fb1d8e1114505841f144d1da62398003008a01bc32786b71a4a1da40ea8d6b15f91da600180610ed11b1e0018045160a286c5708b9f170900a600189bd00c626ec0148b5914362b840118dae8053000c02280070d8e1a1c134802900dd1b1e4de89ff13fa0164261800300c2018c0228013002a0a441ee8a1f08e235ac19e8b7b00461b1c22f8a07142e088c367854b0912279c0708e030751287e4dd89bd13fa0164001806100c62b6c5478da516ce12244f38b6a93fb02bc001422393fa280c1118a2a93ff000c00389ff0053008c0148a0a93ff000c4dd89bd00c601642a78b6b1db636bc57049f993ea279c07049f587ca0a6414f83eb0ada17b430649e78986180c2a78534937b37444ddc06d000601ee03280ca800b290c5498a1715ba26ec011807b03a600124ddc06f1ca600a232dc5ad04d50ebe085810d086e10e400f40eb8192000a052c03101b10016002864e80b32dcc05280590192287a052c9e71656043402c8a1f0cb600ec15180eb0522070c04e836f157a2c240528a4b008e009403786530d9e26ec5ae89bd075d271e085810d027201ac00f49bd8cb614dc2a58b81172e173420c49bb81d62af401280a51496011c3e2c06f0c9e355c19d465b81d62af45a283dd07de0e0c0528a4b00b2287c086865b13ce011c18981a5013a00dc53c465b85460a44086802f03860272189c453005a04ce6bb8d5281d7016450f810b021a04dc01c80eb15ca04cc693801f168a0c745ae83130186279c20ec0271b5d0c4e02c8a1f021a00e41f7810b026604dc6c9801e8267370c53c40eb87de0f94099806301d504ce02c8a1f007204dc1f7810b07ca043400f831d073a029602c80c5143d016604380a514961074099805917020604595405980b2279c011804b00de193c6ab86511a1204cc0528a4b021604342398c6b168a349c032833d16b904ce02c89e7004602944dd8abd02662e04224831315ca012c724806f17e63112189c0a51496021c0318312826702945258087026610765728063000504ce55e8133168a01644f3804b08b2008c1f783dd010e0e24037864f1aae10741988007062510761a78bff16b904ce02c89e700461a2c5844059814a292c0438058814b0fbc04380a513ce0f9404f839d00be0c4a052c09f07de021c1f280a5000603ae035839c814b01ec0238ae5014a2a5c0118e530c9e00140e98b08814b2b9401180471ca619443278d091aae2ffc5ae80eb0d6e196c11f80a481d71054239847d17022e5419c834f1a722d12052c64f1aae042c0848bff16ba01a407d40058266376c35b816102be029420e80eb0009105e23984168eef0fec08f405980b20c4a221c443093913262648b3c8ed72c045bb8db315b91da60828a988e830afc2f4465d99a60bfa199c003066602c44e0464983aa19746d94333813e032a014c10b153a389c4fd4003800600a4199817916450cce0018029027227fc199810b021a1da40be81750e8219245a08ab900570dd401581ad08a61b0e6a98d071ab119261f783e507ba0fac2a5876b18d634dc36184710c92332c69f476b96722ab42388ccb089238623b4c003005205e45054741863a27e2379cccb0de619f2360c31d073519662d08264805326f43e282910546271c0e0874100060ccc18989f50ed2293c3b58a0f005206b45548ccb0cfa19fc32c86c10eee31ac771477788be00d403b833106de1ddc51f89ff06a21d22554ca4703a62b82507caa103a628c23b5c3ef07ca11546f38d55079a0e723b4c33313ea0a6415181ef0f8a0a444e381c100061dac215873f035a02345588769079a35523b5c0030ed627fe085810d063600d400f476b8e821f1400183ef02160f7408683850ed627e6039801e93eb0a8c3e28291138e07043a0800306660c4c1f7810b07ca0f740868a13140627e418e83a113ea007c01a8385141e379c1c68a1a93eb000c14c82a303de0ccc50189f903a601dc3b249ef8a4a07c2377c3ef066e1bba4e3c00307de042c1f2810d026e00cc00f831d073a26f606380028ed70c74001833314262ce41ba80c7063a2b6c151829903de28fc0e9876a8e83000c085810d0f8a2d5418e8741026e00cc00f474195ba285c001833305460a4414c81c1002206b406381ef1486074c03987408f8b0cdc00186d787de0f94063839c80870cdc0214003937a277c36b8b55009a27bc1998a1700061f146d78add02ee2c9c00849bd86260ccc00186d70f8a0fbc151810b05220f9408689c706de26f44f7839b1bce0704693817713ea0dd459c8daf15ad27d65098daf140527be085810d153a349c5bd49bd938e0dbc19980030dae1f1418983ef0546042c14883e5021a26f41ba89d71a4e07045b749c786260ccc00186d70f8a11541f7810b07ba04344ff89bd13b62aa44e38d27070a275c01580430986153427f89f50bda27bc2278d590d76355c5ff817713952b4e05b80ca95530a44151813f038227fc199831300061b5c3e2810b138a010c6f38d7f1aa9172e14883dd097a172c0c349ff8666000c36b87c51552284c026810b021a2b4c4ff8d2716f6283c58fc06f0ca234246e68d5895a70134189845506660a8c148813f004a070403786510c9e194c6848d570d9e)))) (q (q (ReplayFast.packedGroup 6 0x13fa0afc6d7000a1b84199407b80ae107a021c02d0d8500a60628332802b00b42298d52800b00543708004802b0014062831d0086271c00a804b008e28ca00ac299063a010c4e382a303de1a24086810b0446007c09b83af0ece001401480591b9600542a6807b14762b5c55681d3004a1d9403783410976193c5a886b70786373c23e8b4e80f704dc01480591b960c7402189c70d12009c03786510c9e342435b807b02be0dbc71b8d59141e307a0afc043063a271c01480591b9604dc03d802700de193c35b84850d121154036810d013a13fc0d285cb06260d04507816102be12ec23e823f0b6a2b1a03dc10d154201ec0f283128447001401480591b960c7402189c70d120a8c14c810d008a01940f783eb149e00540df8181013a0dbc58d802700de19443278d090d6e3564227841504460584577444f804e356420a844f02c22baa1f5c013090a0c7422a84c30a9a14d421f834507d612f200ac653002a2cf43b580271c29194e0868ac116920094189806f034a194404e8d091c7100560868543002a069404e836f00f636cc710868480f72a8456b80250d9238da00ac64915420c4c56b40059376010c34487c50006001403d80450026005402c802908aa284c011806f0c9e1adc6e8806315b636cc5b084c30a9a120427f86c7087d0016022801516aa271c0348065000a2c8a03dc36f000601b436a807b000601143e28689005201645098769004601bc32986cf13711b566aa836f000601143e28689005201641a78a13004601bc32786530d6e1b3c4dc84811ba2018c0308adb151e2dac36a8dd316cd26e67118b608f8b00a43e2802313722a740c08a0a93730cdc37046c78d8e130c14883dd13ea180c07047c5809a1f123b4c013002a1154261854d090210fc25e86c707d70f9414c829f07d616443068e3b0ad91b1e1f783e50d8e14d2370c3ef07ca1b66062839c8dab0fbc1f289e70d8f02fc1ce46898086365a0f2c36f1379010e0f28029008605ec579404383ca010c57e8007000600840148059159e026c5868e2b018a28d204dc485000e000c151829901360e640f74043800e000c0f2805900520134579817b159e010c240809b039a107a33fc0c50005132605b81ee883f11fc34441e5800e000c01481e5009600e401b803b004201645368a5900de0c4c328864f034a342435b8e371b660dbc6f38a7c8137002c006845505220f74261854d087e14d44fc84ff01361402111c55318b9079601480070006079401b89ea83cb001c001803714b901e606283a0805301e42648ae103ca2d64014847f044500a603c84c915c2012c014806d00b2107c55c8461037e056c0c6822914e9079603c84c915c2012c0148b0503ca2d040138059021a19fc0038065083e291c0378ab90ca2193c0df8d090d6e02746e7836f1ac919fe18e80790052042c086867f15721a0e09b8039003d19fe01484c900f22b84025867e899301e40148683063a13244e3468383ca2d040138059021a2d640268683157206fc01c809d06de2c7a341c04d0cff107c264c03714e9107e0f28b4108a6009c086806f062619440d28d091c8e02720f2c05903bb117c01d8dfc80f300a40368059021a07740f28021004e00943b4809d037e01e20f2c1dd0d8e00a40f2841f0daa0c744e3803b1679107e01486c703ca0c7420f89c7007600dc536441f8d8e07740f2867f0216043420f8d2700222ddc5808add0892132220fc41f15f119fe022806b00ca2c043418adc83cb07940ee86c70cfe1b5656e804b16020e64341ca431c2a1b6233fc1e50646077420f8b008993012c370441f96ee11b42a08add009613220f2c0290d8e0c744e3803714e6077601489fb083e00dc0ee81e50a96128408486e904d201bc0248a550d06299a20bc6e50941079601489ff083d0776014841f006e27ec0ee806f009629720eec029083e00e401b803b13f6021c13486e90cfe297402584490ca2348c0a386d3056a09a4374864f0d6e1b5420b8d25137214fc0c981dd03c919fe5568aa51542111c2a584730939107e4fd86c7063a00a402c810b021a271c33f836f0702280c503806f0ca2193c68486b713fa35445568ad7026e1b6400f8065083d281e085810d008a012c00f81371541280e01489fb0cfe1b1c18e89c7140e01641c0836f0ca209a468486e913fa354436a8ad68cff1b1c18e89c713f600a4086809d034a280c369867f04d2281e037804b008e03145194a0380b2043404e81bf034a0c744e38aa51542152c02584730c9201bc560864f04d21adc37486d91a26280a4fdc6c7063a00a403680590042009c01289c71c0227ea501c399083d27ee5568a6d08c206fc0ad822903191b1e01480590d8e27ec0108027004a281c2a58a0307022a245368461037e056c1148b1a940704345014a0780b204343b48a03813a06fc6dc8aac93f727ec501865100de013402380c5147d280e02c83ef07ca0f741f5810d1a12348c5018a851aa20dbc04e81a5037e1b4c76d8d3e9407380402c49fb806e3b6c53746c780b2043457e804d0d8e01bc3288d091a4627ec4fe809d13ff00dc53049fd86de0e046a88af893f701640d281bf0da62a92363c10d0d8d26f60d2809c8ed30e0459e441f821a28ec20f8a308d8f0084013802515f22a9420fc381037e0272111c0211ad500a600189bb137a) (q (ReplayFast.packedGroup 6 0x7ca6eac5e31ba9376e2958531087d37662168500848b1c3c67185db05b619bc3878777048a027c352819103e9374e07980ed003d373e11a803d1a9537360f98eb902da007a122c2dd07f617f4122811c94eb178453a4dcb897215726e4c3b307e1090e12186448d230abc18041e18cde1a4408d81e101c605741304b6185de2d821b2c3650711370e41888f716b2232237cc3fb05c619bc38786f89b730bc47414db58466119411b4dad8b1e0f3a6d0c2ef04c5367e0348100948f082c5234d9d89a217aa6ccc6730cc2041a6cbc7170c0101760c4818f00ba34726c9c0d101b1363e00b80d883732b740dc4d7781ee31aa6bac06101f535ae30f8b669ad3101c0934d658b3609926acc4b50bad35562ed85d9136d33a6674811296bb082c5ae4d5185b20b8449b4d478c32347c7424d4585d6188c1884d41896e157a0dacadd036931763368c5c9a7f0b7c170887e9a770bac31185869a7333a417f4d1f8a4e347a593c2b1022510362ee86c3062a10342448b26995332a41884d35891a14d2692c4090c1e18342938a5c9a3f14b475a4d07858e160427c85f299c7142c7464cd386860e7a668c487031d32c61d885930aee2ab254cc4e3153210fa64bc2e307f636847464b7385c62dca648c39907952c0615f8b0098d7082c130447d857e11f2572cae513f9317638685ea989f15441cf4c45894e10fa60fc34117e7100c1cd4ba3853a0702547c403151d2e7e06c8232972f120c2d8444f8812172c227860e8cbf0afc32f8112844b08941544b958d3e198a5c2c70b060626f25c0c20b0b36098a5bdc58f0c012dde38b867516b12dce0cb81ef19f6027c2858b6b0eed2dbe0c7818900ba363a5b5ccd11d1917ee2c7850b0bf52d9e2cd86c296cb0bcc66e4b618b422d7607b8264849b03a41264b5987f635125aacc5f078d2d4616882fe969f08340668232969316b43084a4f8a16293a5a2c4030df52d060a481c4871b0c5428a838c967b0d0c1ac4b39833e2a62547ca8f078d2cbe1b4852709952cae1a08358964f338c07045878a42161a591c4f10bed293e04f8ddc8e33293c38c4b1f86820e7a32ac295053a195237cc5fd0df2047258dc40b0a4a03046ee4b11827a2a5a586c52306292c267468d1f0eed2c161bc8c9696031c0c33289fd0bd2021c2668e1c95fb178c0cd82a895f30b1c0ab857f04692ae62cd8ab895e71bac08945878812183a05ec61b0b0d029e05e80a695df06440e14a5584061a92370ca550dc102fe05f8df895d7042c1068cdc95d30afc0898ae599ee1b12570cea315bb1a3c3344adb8b0608d256bc583046d2b3e16982d510612b1e26181c295830b1c14e822503812af61db83f0957310243064ab1853a0a3c11a4aad841e15b2554c7510eaa10fa3f8c7f10fea10fa552c4d311612a8610785771a752a760608d1695330da42654a97841a007a549c57f0ba129762d58a5c951f0f9c1cd436586ca0d9c0d14a8980760d82542ccef1bee0aa253cc2d314f129f6674828294f30b444644a75841e0aa2539c427084616d2360c31f0d8129be00b810094db020c0d14a6182aa0712297c52f087d29762d2843e94b3066c7184a558b361a5a527c64d05fd292e2918556948f0bbc1544a4382921a0c1194a3f8336132a51dc4d10bd128d60438dde946705440c74a31832e0c122cfc5950b3e10fa28bc5170a3a10fa515c149031d289e0cb81c294470d041e54a1f8a32147c21f41b7857e06da221c4730885087615a821c94370b84735476b86c61daa50bc4451b551a2e012868a94270adc0894a0f858e3902505c04b1c8506560278dce826b04d40ca4a078576045a2fec3fb0bf9280e1ff8ddc93ff0ffc36a46bd85921af24fec2bf0229172e20485ca93f70fcc6ef49f9805a38da4f5c05b193d1f1620587c48667118419949e788c604324e3c31d138d278e1628e8893bf0d546ce46fb80d61bea4edc041189d275e171866f0e1e0fec2fe811d0b1e038c1e449cf85ea14bc0b48cfa93970bfc67481168bfb0b8c2fe49c5857e27063328112937b0afc08949bb82ca36624dcc5950b3e1382474c40105e218323e2c2f30182049a3b5cd470709195610686548ed3188c5f3476788120bdc05a86111cfa0cf2377cea50dc3190c2c646d781ee36b236ac3f308251b2614b828b03851b1e0fe8d5c89fb0d8c1fb84fd07111a36176868c8d87103417b860c8d7b15f42f946898a420c52341c29d051a05240e1465583e207d403f8e248ca70b1c13e8149196239022e5c52d0b2e182223ec1150cda1c342f4444f8a4e10fa20fc2f50a46182a1f5c5970ca90e3617b840d062a183428d8654867b0bdc6a04333807206fc0ad429988ba1d3a128c471088e367c3718d5706b9093e1288285049d088e01b841b1cb105860258d2482bf348c69a410d807e0cd204dc10b021a1a0a02cc45d0d7900a66e48160800b00140af829913b6088c02c80290666026c58889c481370fbc1f2809b07410cce002815f11d2088a14cc0290ddd088e0af800513be00a44e089cf066601644f1854b0446276c1af805108e2337c19e8db513ad088e002815f13be278c4e7854b005227041998059021a0c7411189c71396074c1c68d3313ae1a141c08699013a08060d2820084470ccc01b89c4805300140af80288087114c021415f82be017c07541e58132) (ReplayFast.packedGroup 6 0x13542728d3c97d30bcc78248ed85ae0b5443f44d59c0e3b9c145860c822f023426a8116834f069c50946f782ba2dca298c16f0a6207ca349c205056e2d64735821a849b0b8c0748dfc847b04a4349840905d618342c6824d121e20f446286f711f203a411e89108e0b0afc332870313fa17a40438f0c847b09fc11e8ee118660b0c0fd88928def0c9448446a18e0a19c2126c1290d261024175860d0b1e163435086f711da23cc43d82df0b1e093449948ed85d609fc0fb823d1dc23cfc1618c3311da07ec45b46f7881236e419289a08d4321e447882df0d3e24c4126c6a104991a7e192899e8d271a4c13f89110d2609fc4da86930d3e2fc4094827f10f51a7e13f827312651a4e65681291c8e1a4c1628311059e0b9c34f8915107a23e446283fb16b2143433a87170c0224442c78d0112051a7e162831105ce0b3c0948be910fe23dc49b820501d232ac50986630cde1a7c37b811a995730147818c3297d30b1418882e7059e0a5c0948e471b862fa25f8cf4116b12fa62ed884710620adc102850d18fe07ec4108a131e12198c09f86a50382070c0e881cf018a139c5f48d3517e11a4e0948e470d26245441e891311f22dde5ac89c50ce11a4e0948b7705160aac14782c319561a4c43f8937040a03a40898ed30cc537f66fe8b588d271a4c584cb091d0d32ae6aa8ed7195623dc49b88c1040a19ae0c9866b02252dde6aa8311059e0b9c5bb89b710fe23dc49b82b9040a03a408986631d0719bc34f86a5023607641244b7799563a0c49a887d11ea0fec5bb4e83852e3a0c6e1c3fb1e1e286c7a08dc29e1f3c3c3894e839d06211a655c6931e8a32ac49a81e311e93d161fd888d112a2dde5bb8a1a9957134c6558e371191391e43c890f1262391c7a0cf0f0ce1078e28683fb040a0b742ed81fb1e3a064c389867103c532b676d82e5051a0aac14782c5058604a46568f2d82ca1322656cf41195a245441e8913112623141fd84d3143633c667885e8995b3d0463f8f430d2632b479688c0995b07ec47b86f919593d0e47a81fb117d1a4e410869310f93d064d88879121e3cb650986f90cc51a4e72586ae83c71a4c3008f2d03c53cfe712892888cb11942c24f3d88ca162a79dc46102b50e5e00b8211072d3ce62a28c8696cf0bdc5b381f702013cde1cc83569e6b13e42bdc57b0be53cce22e858a995b1c043574cab995a33f46554f3181d23b4a6ccc2dd07f603a46cc811c9d930b947644ef3858a0b947794f2f840a394a639c1df18e53b1e1798ec69e5b091c08e4f278ade3c9a795c2b30bd13ca61b989709e4f163c2e74f258b260ec41e24f238ade173a790c5930b3a138a78fc1cf0491358e2478d629e3b064c15a8644849b08141264f1b8846118402e4e37840a1c1a67eccfd09863bb2552caa5132e22fc26a89ae954b38dc2688aa49c6f38dc45d46b594fa284a127cb510d6a093a125c20505a22d4435a824a9e330b2c2ba85f49e2f0b2c1544c45895e311278ac1d90d493c4e0e084c308c213fa729c2b71ca6284a788c2f108123c1c2938610881b0bdc2ef810919de342c273840c8d431a84787c66514253c3626681c498df0b646374d039a06284a785c2050cd53c2615b8e719ce2284a783c409087e297429686109dc30bac30f8ee09e0b2d4476386b099eb0b9c1618cf49e0736a46424f018426098a701c2d71c053bfe1da856c9d8308147604ebd85e6030475e4efd8bc208541544b098cde1c3c5844e83840a3a0a77dc56f0bd53be61a0835e9def284c67b85e689eb13d42af45b79a72284a2b8c5710b6d3bd609b813903113bce3158ec984ea0c42143c28704063b22778c62b1dc13bbe31a8ee09ddb108c29a4e83856e3a0c0894eeb85ae0bfa774c2d105ae24da773c3eb09ef0fdc27b4ead83123ab40c64ee58ac616c2771c2e71dc309fc18844f789ee3b762bd85f096930bc45a44e0787ee17dc2fa84e509ee381a76dc2e504e60c4276cc485087d39ee146826495bb184c5b341179cf62b7408b4ed79aa2232416e88f69dab12ec0c64e9b85da05941398ed50cea1c5c2fe8e8d0b1e142c74d4ed584e60b8c1fd8777023a027c0718ecf9d9e1a32325c2e50c3e166c3254ab985e22ae2769c2db0d3e19bc124811b02ba027c0f74ecf853a26ea766c5251d5d3b2e30d8b66834f198c33386a50d3a069a756c0331d593b26131815d03c53b1e34f86a503221f1406080e303de05741244ec58c3e1632761c211055133d60cb8cf50e2619c45844cad8a1a32b2751c45b0389078616f81e08ba715bc2e94e8b8cca3a263598b5099eb0afc332870319e92c261718b089d0f198c5094e838cce19b434e870d043617a409f84cd038533d64fe8cf50bd139c6333869d043539ae34e86729cbf06443524e5983b61a9272ac2e70621394e681821e9c971c2c1818a1298bb0afc62e89fc9c9318545864e4796b226c2297c5290a5d390e164800d1d6a390611b803d046938fe1fd82e302391dde17187769c7300d41c34e3789b6264a71ac3630a660e82715c34706bd389e1a08b5588062d5270cc0c11c31389607488709c43142c04f81f29c3314940f94e1588ba1402701c7190bfd38060ce8e8a9b9b04ec09c81f098a305b4738806103e502fe05f8dcc97ab31e462881b317a937f672f82489bf310f421585829bef1184280416982d2))) (q (q (ReplayFast.packedGroup 6 0x1340b98af7166215046c4407b804605cc1288b1c8047008c03f8ad900f617842ee8a5f04520eec79e8aec80ff05d401189cd00f601040828a871c7a297a011c02302ea08fc03f86e30402277402b817e8403008c0ba89d1047e01fc37186b71a66270c1cc802302ea27b44fb817500f6008c4e8807f03aa08fc2a0822b04fa1b9c34c85c913e20eec4ec820113b508ae0ba802300f601fc3718d5704562ffc4ee89f1068e3dec1dd89d8868f2744152829b091607c44f6841d03aa0d1c470441d93a20a9414d81f113da0754477422b8bc21774342407f804605d44e8823f0942152c4f04023847e008c03f804b1a5101fe01186b70dc61a1c134823f08e601ec2f085dd00fe119c20e8f7b08f611141158e57162501fe03f846488f711ec24e854b1ef911ee5818b57091637cc5bc4465969a11cc24e846515f6152c59f4443960634cc6d98b7916ae0e64522422b888a2df2011c07b00fe08fc01184430dd209a4232804b047e008c11586e31b6634cc5a58a3d073236c459d4465804e27ca221cb4d1ed508ae239804b15f6111c24f80271c9901fe2f085dd04563cf2011c23f00f6178c1f685e1054e0f8c1ed85dd026e0c6c233807f0046110c6b18b15142e2c4c11584650b922c62221c0231ef6012c57f847b08862c4a23dc445142e2c542448b0f156e2c0a221c4670bc2177420ec22b0b15008e7bd804b0dc6355c0118b0f0916020457f4023941628dc3748269009601bc01180c5141101fe025823f00f606046d9841d16f2152c03f822914fd0cce24e8d9513e501fe0258db308ce0c6c2f183ed054e0f8c1ed813700fe2e746b18b631c5a3944512833308862e4203fc04b1b6634cc5288f7b0b1e369424a8a9b00ca01fc51287111ca101fe03f8d27019a29fa20ec23f1ef6012c03d84890c9e11ec72887dd11d6107450b8a2d14820ccc72b8a189483395c5ba4a2d88ce178c2ee822b02922e4c51483810a0d23ae11f804b1b6e193a3eec04b1ca22dfc516854b150208a419981210887110c6d886e28c9f3dec244848b1a6629045b48b571b4a152c548864f0e2309a437484a08d0b08ac232464f80c2012c7288a1500fe32fc538441d8a8e110a11fc41d00f606040ba89e515c6012c58385e10bbe2dc43278685170e0e645ad8c531b5e08fc013802319e62d0c50e8a77171601fc1238cc715291a166d985430d0a1b3c1d6464f80f606045838ae316e210742f182a507da17841f1829b07b604dc0f78a491eaa0e743ee81d309163dec21f8b4308c22e0c6e2837311d5107603d8181083a2a540c08175020a279220ec07b04fa0604571817513ca2c1c3888b43004e10744f9831d02ea279402585e30bc204dc32786b71b662e1c245843f02a6321453b441d93ca2d0c571841d16b51c464ed8ae315aa2d6c0258711143a38b4728471195aa2d6c020831b026e2c1c3888a4900c201fc00f80cd14ed383629e864895ab3dec2458b87034a012c58386490a862dc251cc5e30bc20c7476c407b82ea063451c8b2115aa2bdc03d84811c1901ee57b8ad500f638367068b3080f701ec2a88b3680f7178c2ef8535039a01ea51cc5e30bc204dc18e8a391652116c76c4a3982ea125c0c6417f9aae02020bac17f03062ca4063817502fe3de457b86b715aa34cc51c4f8197fe2bfa7bcc17f1ef22bda7bfcb0f0a7e2c0a7bec53f15fe122c5874f798dc605fc0c18f7916513dee2f185e1026e0c6c233843e9ef312842a58b24969b111c2228b4c9eef0dcc225874a9eeb015c0144f73835e354a7b8c04f03a600a27b7c63504f639527b6c481091a062a7b5c473093d00a623980289cef0b241fa8e769ed300940374e6f85662bca38cc7191cdd0f7e1ef84129ecf0b047a5831099530b0c6544f65813207126edc2c50be5375e4de8dd702391a460ff86908cab083c6ed86549cc70acc0ff84d31cc61a427b1c62b1d213cd62be8f4e89ab184c26a4eff858a18bc5914ce185ea182a50dc2ad05fd1ab62ed81930d5a286a5c0c27117012a761798a9c80a301446704e0185963cd205dc0bb1c01085610a8efe967314ac59c4291854600142668291038d3d860128010867f015c19f43a587f60e9272ec2c71cb9045615881149dfb042c77e4d8f9b1e0272270c31d027213827afc0c51bbd3d7616782a89eb70a2c13247dd863e1f72007c00f000e027208acd3902293d661f1839c8d7333dc35c4d5b85aa356a7abc6fb073d3d561f183ed07413d4e20183c69ea3124c21f41a18342132a54cc43f03362a627a7c2c90bf13d361b5839c9e970a5414582349e8b04dc7a24f4987c60fb41cd4a478212291a4e5c2bb13953d1e15881149e8b04ec0e14f4193a2041454544e189261382787c45708b608d2782c0e3078d32b61648eb50bf12af61ea8cac878b08341e247d5884e1f521e2c2a1041e2af20b8c17107893c0e14a823a9c8f04dc72343318662002c21f4ee7812e007a5c7c423171d3b5e00d843e960b2c1464e4ed3929e281c4504e83887e39ae00d80fa9c8f04e40c34e0788be0cb26fec2f10b4a3c021bcc379114537062ef820b1b81370e00d800b01b12a5e6778a970551336e66d82829b6b10bc211858295b704dc09e8ada995b0f641cd4adb887a10ac56d4ad7846e158c6da8ad694df003c5374cab85be3a0a5f8c43b0852162226ac5cb0812) (ReplayFast.packedGroup 6 0x177c7a4855106b913760118ac3035e2e421bcc5cd0aa60d76187863a867f17842ef84830b5d0cc60168d230ae6051a0afc331171a057c5b68b3700462b340bd818515e227dc5ff80250d96195c4f9433182be2db459b847100462b34224849f0dc6355c19f8af102f20d744fb422d88ba160a0afca9b174a0f8c14d82a107d2057c54f83c90df62bc41358247123d057e0068a9b174a0cc40af8b8d090a178c2f083e307b608b421f84130f9508b65a9845707762e820afc023159a2d4c59b85e10bba11bc1dd8d4d17422a0c372822d019a057c01b8f3306f10cc654d8331092612144958023159a2e3422484dd174924ae5d28af107c60a6c15083e9153e0f24135824712562a442e7433195362e940118acd07c60fa41988b8d089236ac37186b7145e2a7c1e48da50df62bc2517ca9b174a0cc45c68023159a112426ecdab0dc61adc3728d23145e27dc0118acd174a2e342248dab0dca348c0128147042e13745414a2f966e008c566817915e22c646998ccb14a6030c5174331801a178c2f08459087e0cc44ff87ca95370ce454f8a9b171a2cdc0c2810513ed2a6e59b8a9b13ee05e45788023159a11247b586e51a462c640648ccb145d2a6e19c8105153d2a4666b8a82871717842ef8b9686f32d4c5cc8023159a0a941f6829307b628bc0e4838b03660de2544c29d051e08ca379c1ad0de52a1e00680931dcd2a0600684610e9d29fe006809b000529de0048da694e302cc0974a5f85622d42528c2f31a3129161588eea91df0b944774a4184da34b23c4c2eb0f1128b65f78c731929283630c8be694170aec08949c38c561af2477c26d1c5d1ab617086ac91c30b147784807816e07ca400c4b50ab91fe60118aaf0feb0eec56247f1804600440d78b028f670a943d9431b80460702006c31b0019144e16085128fcb06bc5e947db888e00b424c47d799e23a323e6cda30c191a4616a86908f67008c0e1479b859239d208bc2bb022d1e26162861906211dce1598a3a88770b0421d47558c262ae2398c2f9025d1b1e17b81f68d830bc413a859b1cf63b2221dc27b062110de1028f0888630b2c27985f288530b2c70b400d801a1ecc15881130cca1acc17f87cd08520b4c16b82d50ee6201c724873088531fd400687b3056210a435986650d8110a621b8431085210ec3638b5105fe3b7c14187730f360b3c39881ff155202cc0b28d668d83003459387b28cb3186411e401d8c5e13cc748400d801a09fc3fc400d8d82200416287d70f120adc3aa800d0c5e13cc2f9811317e2198c33787e4801b1f5c11e843b085210c421b87f10d82200432c87730fae00740068619100e14d428680d718251d5636088010cb21dcc3eb8437086210a400e800d08761d543ed87f103f608f430c88070a6a143406f8c068fb719643b981930d82200416287d70f120adc3178eff1a8a0c443ed8807059e0b9450385db1e161e6a3f2c6351a8a3b2418888070f360ba45ac87308d8317943e646598cb2201c47086590b1a201a32cc2e70d821fe4094873107f60b8c13f8311051a0b144008dd701c603a43f286590f3523ae2798a268d831b043fc41b7832607ec0db48e18c321f323ebc7f904f60b0400e800d01b21b043e687c7052a0c42289c26d0a25125616084948f8f15f416482368e57082c1788d648d8318ac3e646498d06283a24ac20b04da08da190c2b316a10c7e13e814904710c761788b8086370c8418d84b90e550c6e1ff843708620c7418f831b0c920e7436080b70a6a187420980c706b21252324c72b086210a418e831b0c9212f23d4c3f50802185c209472b863a0c6c1ab8321864204b43d44321863a0c7c1ff839d0562027c1ff831d064204ac39582d50226198c337811b1e0a1f1a24ac3f5092a1f5a3eec58b0bad1f461738d668f9b1254400474b889a3dca376c40507e11b061ff86c08d73133424ec49d13791a6635c8a068d0f0b0c770468585823dba327c1fd1a55125624a831d0636192603b8358892b12543e6449d99ee1d0224ac2bf025a04ac3d4872b05aa124669c89bc88f715bc5744465810e11f2220c02f151110b626184c503e91076211842d0a0504ce026802502651056224849c868f15640e288a88667130c77684fe854f342c1fa812e84a30afc11fcceb0e8108ae0258e0c845311cc2a5833282ff0fb47ac4175818a28f20a9c0c9141905462f085df092209542d8407b8a82013c3244023804601ec0b98b2480f705fc011817302ee04dc0ba822900f6124c1008f7b0882054c0a8823f04a2151424e86e51a1208ac58e425196862a54013837300921bb211fcc8514d501ee03d802302e62c82115c0271b8d08a6011817304521184596422980f6008c0b98137164208062f185e1063a3d420bac17f00f6008c0b981770bc6178409b846b1ef608040ba8b5b17060c74230843e82eb008c0bb817300f605fc2358f7b02ea04dc10082290bc617842368b2d08c210fc18e835b16c61f442a78b6c845301ec2f183ed054e0f8c1ed81370452152c2378aff162a2c2c18e84611ac508a603d802302ee17845838b5b1706150c18e84610e9e2e1a100c2010a9215145834201963a105401383730e9505fe011817302ea275203dc02302e605d44ea802302ee01ec0b98b2880ff152c29f8b0e80f7008c03d85e30bc2119c18d8d7d08e2)) (q (ReplayFast.packedGroup 6 0x5400080351cca0054000803507da0f6c0648389065d000600a822b02be008c0238049008600040088c6715762afc4e48ab3009a1bc40108d90800301ec04786e50dc6348c6ab86d30002009404089dc811f395c5ba8b570a8e11c420a407b970627945ad844d0265010e02185e30bba117c280854f1e91012602180230bc61774024845f19be140429b854f00f627245598a011c662b0a03dc1ad143a26fc0478a148093008c061812100922afc5c18b5f0a96023a024c12102c200ec01181af0a922aec559804d1b21011e00a822b02be008c0238049024201ec55d81af1705048601189c9035e27a203dc15f0456005402380490186152c03d802302422afc2248025035608a45738175018a2b9c0118abf004a11240af85e3054a177c7aa8a4d1a6a2f7c187868d0ca209a44a089231a461ba46d5824b028d05d624986fb00d60f8c1f482550ab10486061854b0046062c06185dd00d6124c25086e70d9e0ea426d8983130e30b40ba40c38fe22dd2024c047066e008c090822d00222dd44f08449004a151c36986791a461adc3728049093611bc061422d8242054437d849300d60c4c1168d1c8627152c0e68d72845b0f8c1f4822c84ab149468e822d84aa094c1e4412180f6011c0118abb16e22e0c4f28549089a00946a9867d0d9e384c1b783aa80f7011c02183ed07b60e240b0807b16e22e0c50e854906ee22cc37f855880f7011c03d854b02c2008c0904161804605841ae8abe82c306bc0d68a2082431bfc1a3407b866e008c0088b7513c22864226854719961bcc33c8d23039a1adc372804915be01ac2498d1d04ee154c237849a8093012c22140478086008c2f185e10bba117c280850709c2062a021c023054a0a4c0e08cdf0f6500561158023002a2aec5a184530086069403d89e5062604cc02280470092012c5ad8a49152a2b8c129849313a501ee1528293004601e606481c0808708ac00a8b4300462aec5b8812102be178c2ee8079170e010c283836f13f21afc3678e22808708ac22e804280f3178c2ee854f1c2a010e1dd8b88802b04840af80230bc6177400a8011167e010c5bc846d0a8201e43ed836f00f6141a03cc02300222cfc01681a50da6348c3728df480872cfc01180110bc617742ef854f00f2278402181a5084a33f470a836f039a2df44fc86bb1a121adc3728161142e030e5bf85c30aa5010e2a780230022178c2ee804306de13fc03dc45d07762df203cc0c300460a941f6829307b6177411640158242057c01182a507da0a4c1ed85dd00f601e400a854f018608b61c28e1e81870a9414d822d018605e40f7422d8bba177c1998cfc802b00540648382802b00543fc85e10bba1724116401588da152c2f185dd00561f6c20a836f0dca348c00a81a50a0e117419880c31ea90cc61dd8a2880f3057c090807b088e152c01185e3054a0fb414983db0bba01e41c281c1171e141c212845d0a9e0de40138229070611b46fa8e291a6e1b945008a29142a281403583308707008c561802b14490de64f680231392178c2ee846d1bea1f6c372836f1a4600540d2850708ba0eec4f840798242057c11581510a9613342f182a5053617742ef83791306261403c8d351e5a248c18782dd04a225021bcc54f00f10cc61f683e30bba0cc44c38e7902eb09dc68e407987da0f8c03c41518046062a03dc023155e01ec0d68a1102a203244ec41518a96008c557802509421ba41348bdf02e901ee0118aaf0a9601ec4ec80250da6348c20b407b854a0a4c01181510382152c1bc8b4b02f22b64061807b14790de61528293004607042a7833302f20de2199c5dd0bbe0264199437995b2008c5578449054a0a6c0e681ef07323dd459d41518a9605444ec82a5053622a42a7817916962b640f881d5111105460118aaf004a22a4369854f1a462d2c372846d08290486115815f00460a9414981c302422abc5a381af02a211a42e488aa82a300345a18023155e2d1c0d7844d167e152c1ed83ed07060a9414981c30bc6178445188a90e920ddc2ac843f1eda28446be80c315b23dc451e412187b60fb41c1822b02be008c090815108d2112c235802306f21fd2235c023054a0a4c0e18478889700341ed83ed0706008c15282930386178c2f0846b087e112c55d8b71035e0dcc3a6444b827211cc56f83730f8505460af822b02420f6c1f6838300460a9414981c30b921374225846f08e6154c1b988a3035e2b240a88aa28aa72dfc0a88ade89bb008c1528293038608ac23ccabb16e206bc1b988a288970de401185dd1c16296a1bcc547089600b40d78ed08243008c2ee8b75157e2e0c2a5802d08a60de42e481211a261b946918147042e1412090c46f08e604840a88ae686f30eec5c9422b82f608aa1aec1b1140108ae0af85e3054a0a6c2ef835d045612141cc855103de14d2115c5cd00460a94149829b0bba177c0c2837903e2070c2d7822b16f22e4426e85490e92154c454422b8456008c0088adf16ea06bc0ea853d08f108ae0118543045627344e489e903aa06bc23cc88f0e7e154a115c02304562b9c55f81d508f2012c6bd8f688457150c1f683db0cae28e422c84af07063ca4115465780461d243b281af03aa2a8a2d7cb03161e2c2c29d87d31302154e2578a388457008c56c8b4713b22abc5a581af04550d760af85cd0bba) (ReplayFast.packedGroup 6 0xf96096812b07c60f9430e83ed0f020fa43c743ed856e284c77b86650f761ce43598ede87cb006c00580d70272004c00d83e50f021c7c1588b2705aa198c332866f0d660fb43bf80fb01d22d645fa811b05f61e3c0e9858d0ebd0fb619c8a450f1d0f961f182b71426199435983e50ae61eec76f873887cb10ac21e83e30b1630921f1c6290719073e25b8ef4824b0f8c09d813707c2073c1f2878105a2049467785dd15561e341288115099a021c0d981c90e8504961f681cf07c20f943c0801b0016035c17b878f0bb60bcc3af82d1056204e40918125164e30045fc8be10cc6090478a43ed87c2073c00d800b01ae004c07d871f01d22fe21f2c3e1039e006c00580d707c604ec009813d14d60aa417480fb0e3e03a41848c38839f006c00583e101ae305c00d800b07c2035c1f1813b027a29ac15482cf07ca0ea41f68139180229a415b82051d0e0c24167866f0d4a2d6439282f3024a073c3b143ed859e0ea418487be87cb0bac1f241d98e1a193450d41cf83b2073c5f643e585ee187409743e38036002c1f080d714cd0f86005801b027a04dc5cf42a58c82342a150c4011d3d09562d6869683eb137c0fa860f07aa0f84685828f099507d614582971a160f6426541bf828a34c2070c5a90775026e0b28d2c80cb018403486f4805b0b9c1608197054200b414f83e507de0a44119809b00ca1b62016c02d05ce065c1608cef19ba0a9412a82e705820a8415281bf0472065c53a845d018a07d407081ee84ab0c140ab803904a90a960cb8ce68543065c01682c105ce0a84560829105510196032806b03dd0a86173802d006e2bac06c402d85ce0b04188812d07c60a8401182350bc60a942f085dd0b063dbc2e3802d0f6607940e0402d8542008c11a85e30bba38541f6802d0192063a1f6c56f0bba2ba445f43e38542008c11a83ed07c617742ef857f1cf218e2231c40306821422227c65d023911363328b2688972d541cf80e30a16325a224c1f91ab9111e22b8d0e867f0cfc30644438b52168c010443f825624c21e4c3ff07920f5c20942fd85660bf220bc3411ea50fae0cb83ea882b065c68b83eb83de33b454081c087d30ac46748a448777101430443ab85ae0ea615685b6871b0fd46f5438b88020fd4306833f0c1d0e0e15883799a72044a1b7c52d0a4e00821aecc5f1a290d1e1658f191c02342c2738020867f122468584c300510ce62cd88e8866f130c2458020866712d42e7429987f60a62198c6630e020cba189c11506260942197c9fd0e820c4e043829b899a27ea14cc2e30cde1c3c3bb85ff013e142c501426988120da429383a08397118c2fc400d801a072a12ac00d0ca9094e0068a9884970034656422d801a2c42115c00d152d08a600684d4840300346e941df801a3c1a0d5c00d1e4105fe0068f10817f003405f4179801a14ba0bac00d1a3d058e006851682c30034227415f801a351a0a9c00d1a49029e00680a682a300345424147801a0e320a2c00d14b904ce00683ea824300344dc409b801a026a070c00d0e9d030e0068298811f00342714081801a287a03fc00d0b3d01ee0068eba80a7003475b404f801a3ad2024c00d1cd1011e0068d86805700346be4029801a0382010c00d087d007e006801e802b10142cc8608800300ac00080290272011c100846300460a841498235002a29ac01f83e90df60f8c64283c8802b0054000802b0052011c19c81390402117c01080490dca348c5468105165a27540a2815280931284596854715ed011e0008021002a11240008053164100ae0008023155600540008b1d008e2bdc592802b02a5011e24b8023031d00a60008023002a125c0c4402180462aaa00ac015004200a2021c00d1c8e3112014c5e10002178c021800d1c8e00a2021c5dd02be00042ef8043095e18ec09686388087003401185e30bc2391c21f8487030d00b60118161154e28240d98b0a804300540be815f00020084149829b0bba177c150802d04c6163c2e08339067e03dc0218d8302fe3c3c04f804719aa2622023c8671dee20e2021c15f0042000401682a10536098c19c8f48805b0fb41f185dd0bbe00b402186390aa235b2021c02d0bc617842ee85df001a016c096812b0c7603ec25384af1dad00b6006805b0bc6178401684a9096204ac741402d8bc617842ee85df001a016c25484b7096218fc21f81291cd50086000815f05360a84016802102fa0982016c0c707c60fa41e484a302fd00a62548bd0804317041c540159652000600a822b02a200b40af822b0002005401080c700462b445818aa7161e28dc03f844903be013c014402d800208ac583402180422c1c0118ad10316008c553844908e6127c3718d57005a0e647c0402d80462a9c224806d0bbe262451b804f02c60c3c6cc863d02562192010cb0700462a9c2248ad108e6170c24f8b150dc61adc6d28a6515160544018827d19090056000822b002a2c1c010802d18ee05e41298f40805b28dc0118aa702f22744012871117bd00860068b030bc2178c6be854516160a6422f8b1307762bea00ac001045600547bf8b06802b08ac0008f4900462a9c0988b0f160e11b42248b03027217741008179082a27443728d23002a00940a38afb08c6117c5898b0b0ab212fc4c187cf0ae100560118aa7089200b424c8373161611741dd8b128003))))) (q (q (q (ReplayFast.packedGroup 6 0x10e42ee82cb1e8a07042668087000a3d7408a4439856204dc09d8ebd0e7211a4390842b85da3cb21f7c0c5038109ae1358ede83cb10e4215813b026e07040f28f4487cb0b2c475435d86820d721f0c5f11a160b242c442fb9cee0f92166c50d192d0a8600d87fc82471e0407bc01b0ffa3bdc3c2401b859a006c15080f707c20fbc09c813d07d20bec091828b04c616b4408412387d210f43a287a30d3211343c981230f3910f6158830b16a110ce1778d7687df03dc15083ee87c303dc15083ef01ee006c23542a18542006e00d827d07c9006e07b83ef01ee10cc16b82d507c210ac005801b087a04f409b80d90b061cd411d848b1022188436144338562124207bc2cd07060b5416b82d10e72205407b87a087c30b3421983e50b32170c2df849307fa002c00d86d501b20f841f487e10d321d72249c38307d20b4440a85ad0f41122e1638809089a1d62219c433087a122c2d8826f07de0fa440a448b859a0be4005801b0b5a0a046fc80d907c2004a236c61d03ed11ae16382fa889b07fc66d86ae87df122c57443e1827a04dc6f6409b84de026a185c9c50d650bee09e813701d50ba609580fc859b1fa41f2827d0fd20a861f283e1058e004a091c40102450a0e2008ea084d71ac4337870f0481078e1598ede83b318cc36a41238c421b5200cc1d9050a1c1a009c013024600640f187b708da09bc3cf824785a20e0a120c7771c423a3210ec2990d61004e009821d02563af43a8876f03e307e40d9c243050506a605a86d681ef0bbc09c813d01ee196a009c0190026087438d812f0352090c15782ff05060b4c1f781ff0e3a0a8439941a9855e113435982ff05060fbc0ff86210e65004e10e81e30246006416a8759055e04bc009880d0352185c76f89cb10221ac414c87de83530fd415782d5027204ec09b85f10bea0a2c164828104860bec0ff81f910121de434681f1018e15340c540138bb20abc16a81390026006c09b85b71dbe094408a878b0d6206c40d981a904de313435280fb0f3e09046144243889a1aca10ec1e300321eda0f1c123003209f41f287af03c6048c13e83e5003204ba0f1c12304fa0f943a881e30246087413e83e504ee0abc75e87850f2e200c774876f143608142ed81931ac1087609c8013003604dc3098b670d860cf42e280c70315078e0848019024609f416681e307ca1e141d5880283c7177c17b8cee824b0bd409c813b13dd048e0918e4700ee1f4a091ce471dea006409c813b026e12dc10e85c70246078c06382e882473bd425d821d0b82391c09c813b0026006c063830b048e03ec3c8812b024604940f782ab003204e43d7876f14f21d4466781930d662bd4638824318f9091e77a821d0b8212ec2e3830b08d6006409c813d026e098c1358246861704e413381d50f21087677a84bb096e391c00c8139027604dc063821d18fe078c174c1ef05e6091e7a583e5025d087606380c9003210e42158139027608741f0857d051614040f781e3026e2f543a4421d80320f940978ebd18fe078e0f1873f0ec607fc3ba41e383c61d1c0fe875683c707e40fd87b483ab31f4619824718e100660ea8019051604f409b82791b8608ca0e7c27f039d075600c830700320ba40ea82e70e3a1c6c0f182e50036004c07d821d03f61ccc77a84b70e69087617482e50e420bac09c830718e210cc77a8c3318f6091c63e85bd1dc907560ea801905d60b9c3be875d043a07ec405830b060e10e421e8ef5018e010a185c2eb05ce1df417287a301d2006c00982e901f60c1c1858be2843b0bac17287a301d2006c00982e901f6124a0eac1e300320b9c0ea873f05ca0b9c3b0875f0bb60ba4009801b01f603a410e86711c7d087617282e70ec2081415a82cf0d36191410e8493860e30ca0eac01905ca0754249879f059e1e2c2ed82051e3a1d62249c1d507ca1994509878483ab0fec00c82cf02721c4c33881d5023d0c2e00d800b01ae04e40e98c0083ab027c16785ff0612142c51681d703aa2faa149c1931abd078e0f183e500320b9c17282eb05d20b3c3a888030e5a1e5c3b78785040a176c78e867116b1078e3ac849300320bac17282e705d20b3c3c588110e6a1e7c3bc82b50bb608140c986a50cc6281c0f187df1dfe202200cc01905260c2c24c842b087a17742c284931741126600d800b01ae0c3c535430b84fe006477a84bb00010a4e00c8293027a04dc185849904f60c442e382348933006414985dd04f22b6a185c2791de903ae23d82348033002c09d8013027a006418582c505520f740028003099a02742fb85f91dfe126424d80eb027204dc0c5449b886638ec13c80771c8d1266185813b027a0b1415483dd000a13347b185f908db10ac21e858886170c2c075846d0eb60b0477b874288db0c2c23680eb8276004c09e80eb055111b6186830b08da032409b84990fca2f5c24cc137036606c462a430b86161264236813b027a0aa4188827f026e2c5c56581af0eb112661878e4689272034245c5730f1511b6002846d19dd11e605981ee88e3316463c81ad17b911b618582c1025a1ff4236846f9c961d02236c0770f050c2e09c81370616061a235c1390026006c09e80fd1b4204021f6c3ff07d911a63828e88865f1994381832e87df0b5416b873a87db18cc209426b827204f417780f70b4209aa0ecc1d90bcd) (q (ReplayFast.packedGroup 6 0x94c25685548cb7271431e46518afa18ac7b3463d8ce21c4c2fe8e3f0b1e038c47746378c6a3b222e4c2f10b5a0c62265c45906dd0f4e2758dda865716742c98020862f0cac18b87b109960fa440243178656132c40285db062e198c3fb81290e5e0fec17189bd07a61ffc0748ef30f310c5e19584cb100a0c5c31b44cb86561f8c19584cb0c7a1ffc30c87b10ca2172432bc2d3070519561d88aac89971944202832b0c1a0eec14a828b05d60bd43d887710caa0cac31e87ff0bea0f5c1fb856d0fb217cc195863d0ffe1334265875309f20dba32ac32b0ca20c943cc83bb0c7a1ffc2b78f2f02ea1e1a328c32b0b321fda325c51503e918f619587f7065618f43d887e31d4e3a943f983b30ee118f619587f701ee1f8a31bc1290e5d18261a0836317e5172634b877086331024304431786320c5c2ed85c88c63101c03d812681c3146c070462585ee16b45ae46098c1a184429086428c0f146c00a45ff881204922e2c6170b190cae2e2832b025a1e9a198c2990661087610e86908bef0b5418943ed87ea0fb22e6c663022517261fd86a88b8b12fc195812b0e5116fe0ff8a7d140d161615886eb14250ece1598ce90c9d0cae2df8585065604ac1f4873c865716fc2c2812b0e6e0ce41238722814f0d047a98a8f16aa0ec41d985511e6e058c19580a68b7f04b42c2812b0e4d167e1b5835706be00d403d45858b0a167c25f83f50f521f043188dea8b3f16141fa8deb0b0a18c42db83fb0bb60c6418b87ad1d2e29122c2c5c50b3e16142df87ef080226f420986630cca0f6433786b30b1a1fac3b6833905be1e54074811b013e0e84290812d0fce193c3d6459f8b7e176418c831707f6167a2e2c5850b7e17641fe841307ae0d047a980e30b8a0b8c1fd83d28b8b16142e483fd08260d0437a809f07ae3d4c0718d150b7e17144de85a10cc61e9433782db023517261fe841306821bd41eb8d1507b2307c2938607018e04e4595845906bd17162c283fd08260d0437a809f07ae3d4c07185bf137a198c337811b05be1dec2c6881287a70c6418b83d30cee04722dfc5850fda0ff420983d707b204b43de82d5164e198c387880f183e34542c1850b0b1e205c2d7c3fb0c0116162c287ed0b0a16bc40b85b787f60b8c225c44b013e047c66a86750b1e1c5c67183411bca307a2d7c5850c4a12fc3de45858b0a16bc1fd85b70c6e204a2dbc5850b5e0fec25f87c0889f0b5422745af8bb20c6418b859f8d52162e33189bc8b0b12fc30e86250f71160e2cc8d148ae313443a0444b8682112a2adc4010c3a104a01cc197051a08440e18ced0072007a135c16504d5154e4db8ef71229153e1618eee8a5f284c5ca8cd88a5b0fd42fc4517922215cc4d9450785da09cc74e44ff8a4213cc2ad412585d60b141fb812489c70bd467d44e1825621a226ec4d105f910561ff8ab48027004c20a448b8026122a092c013024904e600981388873004c21c41bf802606fa19bc013066d0dbe009836e8887004c221434780260d1a00dc013003513560098a86801b004c00642538026094a125c013049508a600982288403004c10041df8026077a0d5c013035505fe009817e82f3004c0bc4175802605d20b1c01302c50586009816082bf004c0af413d802604f2053c013014d04ee009813a828b004c0a24133802604ca090c0130241023e009808e8103004c040407f802601fa03dc01300f5014e0098052809f004c027404980260122014c013005100860098020803f004c00f44cb811a2b8450344bf85aa0e0a251c3fd03b1126e0718dac829b053451344998aba130c2af415582aa08b2249c18d00660622248c56f15c9040600480070201122e0858049052111ae268847c88d3065c346443984021f1220ac2ed032e07bc0b685dd05961054024810b1d85105616585dd05da065c1488d2f082902fe17680be881b18cc40043338c660cca1f7c10916c90f1630f86c083eb18540fa4397858639521c5c2e514810cfe138872a8673187419c42a189d22962143c2d117d1069e15d81a6850b0a14143429f82160e5a05fcdcd017d094e0b1825284830a7c1e241e5855a3b020efc2f103bd073e22a8f1a8017002c7214153859610320a3c2750c9504f617881528277186c0a34139880a110c3064137842615b2092c619067e2832091c615164503de175861f03ed006e30b838a8027004c09d813d00360b0c7a284cd000a03dc1288307058604ec09b81c10192391a07bc0f7058607940e7880c81ef04ec09b82c30382021c7a284cd08f9006e009813b026e006c7a283050596048c07b8ef70f75006e0928013027604dc09c801b05160b3c234401b899a001409d813d04a2090400d42518bba3c5a00dc1e505560b1c091801b05a616da00dc01b0edd0906279801b0ede13cc15082d3099a094209cc4cd0272021c120847d0f750906120872502561eba120c119048104e62668013027604dc0e082cb058e1eec2378780824b10e40098139027604dc09282c305f70fbc3e84125826e3af439282410f7611ac092866d0f561c3404c8f0d0e81090609782fb0f6d049609c8137057e1c1423587130ce219b4120870d0f7e28ec09287b488d704ec09b89fd1426021c67287808873004c09b82b108720b5476f86b30e0a0a8409d8137059611a60e08087022910e609d813d026e) (ReplayFast.packedGroup 6 0x186c6dc475f81fe30d2374c4ad09de157a23dc47b0e6d0f9631783e48c47188c3af41b5811a06d450342a98c2a0aa22fccec70cc507ae0cb816703d63bf40244457859613e422b85f8829b0b2c27c814c8b6b065c17686e88ad718742cc83c88a47187475441a38d86068c2da44db85d61e0226bc6150c96135c0dfc423037d11262d2814500a611220dfc51b037d126e05985251c3220047ab4421806e363a20fcd4b04750aa636184f308621df42b184db0b11068e18a8515161a1b0c17b81090bbe158c2b584310552068c536878480530b1432584210a46107c1ea849b00511e46325801d09e610c408184db028902fe29280be8aeb12dc13b855d0abe1264275807f0ba215d40618eac8f1f12dc2eb478d84de31aa3c5c83303fe20623bdc2cb04162bf43bd478785a6286a3c2ca6f06791e0e620830f186d1e0630f843a8eff02dc0b28eaa8efb1854218864b0d860c54244804e8ef7082c178826f141e013c2d5816b1a591de6161861f1d910fbe13781691d9e002c100431b858e065c18d83ee8eeb065c21547719d1a080c72c40f58b1e3402077cd6901de03d402482cb0382052c1b5476f80ee032a3b6c3b11665147e13c8e5482d3147c0b4476985da36023b3c2d711091d9613b816500ee3b5201cc02300711d8e299868f816e2c7a1f2c2c51caa0f9427981810abd19a628588068b5302dc00945a3816e3b321e9c711003d04e620282eb0c1a16a42d18be70272014c1e984db88ae157a0dcca07011a06e20ddc2bd09b61764503808d0cc619a462e86a50d1e06ea3b0c0e31bad1d7e202875f0ed10e961a083a48ebf04e4277875d895e157a3adc06701f5129e2ba80208937129c2ae415980921b2c0e381c50336011c0ac8020874b1c3c3378403074a38fc2fe83e709351cee0278aac899f189c26743379b7a0cda09cc62302711cae2a4873a845f0adc3954225845e0892372c6130dc9194613d86508cf3102433c471f8c66356227fc61509fd1bae16a871e8c0f0b2c375457b8c2a15ea0fac61303e916f630d860687a718bc1e944478b7a111a04dc2ed01351d6604f8de913ad1b1605a85b1963e16c4244835c8beb0b4c16b82d5106d10fe168843e8b3f185432582c909ae013c1eb85f309d6014c2218aac8b3b02b400f43cf85c60d04201866f0e1e047c08e809f01c62c7c62f850b16f60f3a203c407068212d41ce859f1c4d135e164804f0be9133e2be8cb10d7a173c2ce8052811712d479140898d8a15844fe87410116022426784d7062d00d63448521006a1d9a2bfc20d012a0362224c2c90b0217ca03dc2af089100d61a080b500f6313c01a436d996215fc01041a186da06823abc40319690cde64d83368073065c01c475388aa157a0b8c0dd02e23d4a3a6c50b163d05c606e81708e5b16843a6470788062d246fe836e8b630d046e885b08df7008436587068b630d042018b1f0e92317c39641398a2a04e22a3c54719810f2e2d883ca8987130c240854d0a6904e617581388427066c563416d9d6617ca01cc16d007229fc1544039842605bc01c46ed8b5a0e2a318c5df0dd90dae67f80ef0c620dac37d445588aa3a8a3a8c36d010916c61d885b08e9f100c5a485ad19211d362d686388de3100c5a485ad0de20dba09bc3b1026d1d261a086f48e8f0d643a2c35f007612cc19a474388060e7c1ce8de506d21d0a09bc5a7026d1d0e2448d848e7f0f2c1d88d8a8e7b320439d8cb70a8232f239dc53d0a8e32e2340c10b0d011ce65e281c48e6f05245588ce68e6b100c25a83410aba157c792851d011d1cce63487dc8e5f0d7c1ac84b106691cb675f853488c3071c23081c089d31afc274472b840a087a394c3150d86168c1b747278afa373c3e3403586ae00d41af47259b52352a391c15706dd123e1638a428907123c241835e8e430d0454742a18c060a8238fc2d705a2213a150c2a108851c7620286131b71155e509890084a7186c3634163942623ea05cc6130d8d029e218857504a6058c252855680f70d0420180a700f602e47a6471b8cde1c3c3bb8a4f1d190a8e1518d4e8e23042c6e4470986be0d6422c83348e0f066c0e344cb8682307c59584cb06bd170e2908abc89f703e4078801e860b052418244e989f613a401042378b76170c11b42258046089237dc0f500f6011c04246f3987204145df41c983360722378c3b11a291bae2798cec8dd3084412846d9832e07022cbca891cb608e22c8c14919ce07142f68ab082c30bac0b0458784de16ca0fac52303ea3a7c1ea841f0b2e164436c80531db915ee29085870e12172c0fa828b0b2204cc029857a8dcb380409946d9826633821a3c6131c020d1c78c81790b2e338232ec6130cb91b4e0698d9e8ad315a406983b68d9713e427380208c17273c29182f5096e186c525860b0b22023a323c42718ad10863118e9e862f191c2104135826a0c5a360c2f30212065c1638a7519f2008235fc5e11a5d1aae16b82d510ed0c5e18b86aa88430c5c2104647862e191a35dc2d505a620ba354c2c30c6d15de2bb857f02c51a6e16d80e91bad1a461f9855a8cfb09e451545558c36155201cc08f0071191633886730c8a1a8c78f401b8596006a0b0c40902c119e63098e0102c318342c8816081d70b1c0a4820b01d519de13d802c8cbb172c1a345558e1214842c885cb011e))) (q (q (ReplayFast.packedGroup 6 0xa40af862f058a03d409c8a0b0cc619bc5ac8ee3106103d643f80e905b614bc07a897e82bf0b1477040298276002c03d80b9025200a44da8a0b0cc619bc5ac887a8273081415a82dd0bb619aa014c0db025218bc01481391c4a03fc15d8a0b12120c0c10288f303260b6452b82888277002c03d8eff0172249409488471266281c331857b126e24a41fd83cf124101ee03d889d0172174a03dc0b900f623f408cc24711f101ee00581190c4e01ec05c891b040a04bc15a80db1ce204ec2bd896305ba069c605413b8bb6298c4b181af027613ac53d411992be01ee00580b9025e078415a807b1d16282a03dc6270232284c33286b300f623240fa80b308923ba42ed8585034e080c0b4849b02be350c49041e18502036c534893305a208140d38c0482bf137c275805306561db205cc00b017218bc1628eda8267350c49f40b98172168c00540b9801604cc05c815f12bd06fe05a8cfe82bf0b5c4798911117a07e42c241338c4e15d205cc00b0172258c47b81f1118102e630a864b037e04bc36185a5028a014c3ae400b801604cc4d888bb017225740af89310252135c43c415f82be002c09989b10172257445d812904d221e20afc00b017225741a689ac8267002c05c895d024b26b405dc0f7133d002e05c8125001604a444e400b824a04a409285dd0266002c05d83f7045d02ee05c822912c6002c48d82dd024a04cc059894b140e198c3878953127e1a3c2fd835c8017049409980b3017617741648a47033a067c1058531087209bc00541338172049405d822911a2045c4a583f7054902ee0928129024a02e42ee815f026607844a583f7017608be17980b30212102c3e2836307620e1205dc0b9024a057c09981e112960fdc05d41e191fa0ad40ba891b040a07844b185db05ba17e450341e18bca34442c6417581661b5c4a9413382be02e447e82b5024a23440c98117129605d448d820505b2340c117856f0266258c2ed86a51d0d04ce1fb85e51a221b0c27b85f109ca04ca0bac0b9024a057c468811712960fdc56e83be82bf02e44af4125817204940af889d104223041628175117a18ac13d8ef3112a2d6433886750cca1c5c0888e5501722274779889501d2270c315879b07ee1074458857d04f623041fd82e30bb60b144468d9b0a1a23843008651052a163c36f872706e230ec1dc8c4882eb02e444e834d1179057e097815f05ce23840f0415f82be04bc418817503c218ac3cd83f7022e21aa0f0c15f10f505d6097815f106207ec11e80db0a4d057e097815f03c20b9c0ba862b087505d60ba84950adb135c49941e182be04940ba812f0ada18ac3cd83f70bfe078426bcb5909ae19c22ffc8f7022e26622b6c175092a24cc281cb590cea1c5c74788f2892b04944da415f82ea04bc092834d02be244415a8933053f2d644e0867083c315b44924175825e05d40f0820b04da26ec05b842b0a62067c027800b1a9612520f0c12f02ea0784134c4d70c790786097817504da082c17282c5024a177447b81fb0326045c4cc83f703c2198c50541e191ee078404f89a51c1e0a7c1344175825e04940ba8e9b0a05149e1878c048a073bcc4da4175825e05d41a6c62b047905d6097823d061e036c60281fb11e5057e11e862b1369049605c8125113a186417588b703ee22f2092c22902be0bac30c8405024a07dc2c687811329057e11485ff045205d41a682eb0c3210ec175861905921024742815f0c1a149c2f98a730a0508a605c822911a2184432e894a8c2302e432a8952845302e4308822912bd184605c8117129505d61a6817504da1e220bac61101720d340ba89528c2302e44a580b9022e1dfc468434d8cb204ba05cc34d01720fa44d840b98c220d3405c865d132518461a688bb03e223c2294c6b309af1994505434d8776174c1a680b9077622c41fb80bb0e610d361dd888d09ae06ca19bcee907050a9615280b50816377419b8508817702cc36b840b0f8a0d8c1d080f301da142426a834d017634841948438877f0bbc05a840b19fe0d8c1d080f301da142426a83371bbd0eee0ff81b2854b0b2479a82a487630fc41df8508870b102c0848363016a33fc1f886d318bd0d2e1fd89a484d3100c7078509066e0d2c2944175859210141fb85dd06c609a438880ad0162135400f8ddf070a1dac01f84e5008205d422183bb0c2217b47814269880a0fdc2ee83631bba14243888269069613541c4876b06de110c1d889f50c6119762048613816e38d2294c4d51bbd02e605c88bb055e281c33286b30a522d444984529817214a445d8a070cca1acc03d88f10eca25e205cc5290b7e16ac39880b9116d174e12388948b570fa4460459f90621da441e4529935a16fc45e44d783fa07e445d4449926e392442340e18c2a03842cf41038c96185426b81030b5611221dec0b1003d0dc636886a706e2174c1de42f58c260bd2253c613094d138e0cd8b2e868f0dbc30842f585ea0d1c1ea8e950c1a14a43724179832e0bd41658013018a02bc33f8ced08c21afc365817902de138a2b9c2bf0ae6284c67b8d9c87a30f4408e4655913a045c46885330d1e24fa0bac52702ea0dbc2e5c4430ca906660cc8e728adb225408b88c8894f380416585cb0cf2197414a856d1a7a129c2f9456d87ae139c36585ef0dca15b23c0c11711e50236046889c8efb) (ReplayFast.packedGroup 6 0x149405080b71ead068e3bb850b16d5066604883bc805f00bc71c4193884e172a0bcc42f0e7505ae16a816a8273025409c41238162048a048c091033105b6169883482d70b8c16f88d682d307fc414416782421e2a0afc19303750566168884c82a712c45194085833a02ac1b380930109053626a8002828312ac2598020827b0f2c1e3413b8582147a09cc197058e352209ac5df08120e8a07ac2c101e904ce290855c826332c430d85990b7a005428a836d004212b42e74127815a0e72091c4031d25048609081fd03f2208a090c85903f6206a081c4050ef903d613c8d4481e706242498f3a81df09bc31240e18a16182206cc0e90c8a046c0e981d11d0101ee1fd85db05be064c15a8a070cc619bc38786a51c7e1ddc1018209040e038c132858f0c02144428781d700f502e652a86f8815f09dc25b8d4102421742053c30b1a5501f616a8e6280d33bec2e7401d80d203f2009c517195d002e00582cb0bba004c03e8109003a065c52880b305e629d41f581ef15d6059c024401d80fa04a400e405397ee04145d44047812a298200ec00b0026052400e857d04fa2ac4029401d80260074005807d008e029c0578d510171029e0a481090596177410582ef148e09bc57e8a0f009e05ac21980a91ae20622023cd0702920b2c02382f702a60c540df813d0e5217bc1b78101041e107a00ec00b00fa004c00e80a7015e0b6405cc38312bd02be05188d0814f246c051ca790705007608482ef0ef60074320407d801604bc00980a30596052413c83111ece32a414b857919ce01f436540a3801604bc00982cb029209e42c88597012a028c10680d8814709e42c88149141e39742bc85810336008403ec0c919a2399a029cce704fa0c7c2bf8a0e808f341c0a482cb1a1617cc34186c907aa0f742bc8afd0c1e1834019c48900410076279830503360a5c2798b41029209bc04a848f1562352c027816b0f19004e0058033003a0f94094834d1222002c0198013003a0b9c0cb804700a6081443d86f70499014e5848846808f26d4023801c802700cc00e82e70016065c0e682cb0bba004c0bc80af091616d435f815902de014c2cf8b731229014e0058033003a0b9c0cb8013015e122c1288203059616d402481c1027e3c2200ec00b006600743158e01069a13cc053401d8066014c03e89110016007427982cb136a176c4798d511266081405c401d803a0f54165862f09e605b421886230f120bac3e6407d80a600cc03e80a311f2243c48a81290a0620f2051c0530066028c0948933135a140c43d40a380a601f401988f7126e35440948205056e21fc50980e90cc619bc1e88caa80fb19640194053806604a4488887b001600cc0d280531426198c387866f05ca176c74682e30eee17f403e820304e61be203ec4751426199c34e8303056e3c2410f8289026211442b0807d0982076c09a4053936a002c01986190f2208f2019c03300a6002c0cb812f01660bcc077895280a7002c0198053025e181c0cb82cb14a202cc179851903de07ac0a6802a80a700cc00580a305ea014c19b40a38066014c14080a31dd21904070812f122208141568b35050d03861d488f88147011c0194053801629c400940479cda002a019c00b0066011c468805309e6028c3138132814723f448d800b09e6081416c82cb0146258c2ed80b9856e3c24089813f0cc6397c0e140a3801613cc165861505520a9a029c0470066246c02980a312c623f44a982b70226198c3378b5910ae1b1449f40a3894e002a029c95f008f028c0198a79075100ce00580b909e600cc3138d43127e02e400580330c4e13cc6a18903017200cc00582ad0c4e13cc218842907aa15bc09782ef1426199c34e8221027e07140488095018a08040934033801602e427982cb1c0a011c0198856808f02e4702800b09e60b2c02983ab107a00ce17780b5037e03cc0768049038a071c0658033008d014e70280b901c20b4c02940e1801623dc154883080a702e400584ff00a502e670280b910ae06a44a940b99c0a02e416b80e1020607f435a883d03522422070c3a9121d02e607a80b901c2258c56e885681c3038456e871d10e1038648a88f701c226c205cc0f501721d544b140b985aa1d5448a88f7017226c2081c3a9118903d64af89ad122223cc070c2d3017307f42c240a38cae2312029c3a9122900a604c84fc8017002c014805307ee13c479a8eff12be0fa400580290592014c0918eff12c60cdc005805300520b2409184f107ee177405c80a3134902e600580531dfe00a4164812312c623b41c140a3948e1b5c06280b306c9014e0518029001602e431386bd116e32c402984a5099d02e645e80a38016028c31380290afa09f43c740a38052002c05181290c5e144c05c856d10f502e6014800b134203844da40a392be02e401480a3025e002c07a89b505920c54070851b034503d6014800b020626d2051c12f014602e615782d70a520bfa051c00b0c2a042401482c90bba028c1678ee905a6082c52388f71baa067405983ee814718544e5899881431494403408b81563ae203dc193056a06e40da877709b2050405180a1062d00a600580b900f604a4317802911262254410820501d20b6c07a852f1ca6229c2c7808a81eb22f4014c07b025204ec014815f01ea20f426b891481eb002c03d81290276)) (q (ReplayFast.packedGroup 6 0x17040c6818901e603244ed83870411010e13982e7011607bc14e89bb033a067c186800b02ca00e409480311dde02f475780c7031a061c02184af0b4e29dc0ad40bd891202f40c4849302b613ec6f041ef82ca002c3468e7f018e07ba05ec5c10aa218e2055c28f085500e604582e70586065c3e88cfb018a02ac2448d0508c202f401c8c64845f065c17d408b84e6022a0f3cc890a76322a0f2c3f50015022e0458506837706ec5ea416f9042325c460409b87e60d8c0b7408b82ca0bb426481e7015100c604d803104be08ba018c1e5025a002c094851304da0bb4635808b0c0600c44f581ef83de18e42e0818c83df15440c640318c060bb4635800b0b4218e42a8818d018e00c40f7819d09f5022e105826d02520794096800b0a263144045872d193d079616085130416026c11b826d025a002c0f2408b825a002c13682c10c6a022c0f28506811704b4005820b04da314409482c105da022c64f84fb1c8200c4283825f088e0632117c20b04da26ea0f2c20b15ad072e023812e8373019c43e4175884a2a9464e413d979604145d34139865a381c0e540b5985604145db40a381462344170896281470b5c16988f6811b25fc45382dd0145019e09c8129011a02d436b80670752046209cc129011a02d436b8047087e00d477440a38d4a0b0c5774067801604a409e813901de019c37780a2827b00d409cc129011a02d436b8336814f23f477b8960811b02d44af804712ba101c49f4067808e00d44ae404780ce04a40f28047049e2272033c1e5089a07940238067111a04a415280a6808f011c04681e50252019c09c894b0ae623f2023c129001614dc04682d9011a019c0f2813d03ca019c046817505a606e40f28d2b05fa1acc2668665008e3d1c04380b5037e0daa0dcc08d00ce0794094895302ea04f416984dd131904f629b813c82eb14dc0fe813d841a127209cc537093a083426881fd045d02360f2849d099a02d4205820080cf04f4033808d03ca05d40dc899902721344237891483730fa4033417588160acc0598201099a17a43858303164d04f60338251011a16aa033c08d0252258c0ba891b05ba094444e8a9d05e6065c23c848d03ca0afc2ec87c5012214ac03382a711fa1b0409e81b912950a9e10285f9142505d6094817484a30794127cb850d5d02360f28129011908be35a8906811b002c29b86e10cba39b4552822f1296023423e422f8a6e2a94795870d0c9a09442df822e83cb04a40058961054e02cc0f2833d05621a5c1278eaa83cb0a9c17980b30252002c4b087c501c60c2c0ff88bf032e11a423c893502ba079409c8912861704a40058961056226dc16b8af2854f04a40058961056223d416982a715e5093e071858f02ba097c127893482731f14179819708f2019c0488139027a10e40438ee90229080604c85090196386c1a88200860b0b3c00d85f485ef0b4c0e842f59d1e271438942f18452253a177c53905de329c2a28ca485df14e4177853f19450bbe29d853885b325744b0822912950b160008978821b1b7c11d845f02190ad664c8c9d06ea2f72157c2d51cdd072616584e70391041e4c98107025a2532083c10707d22672083c2af10da264c4cd8339124e03a44c78b270cce19844b88107097601b477c42af8256264a156c00b135d0aa616b8718854b0a9444e81fd11190a9e4b081fd11e90a960fd81ff11a104266498f39191900060958109001625f415388dd05e602cc15288a7032e07bc0ae8129127e00044bf833d01c60aa423489208553297c0f286b31602240a000c001001625f4154843d12410aa636d83ab12050a96152800b089a25f2153c00b12fa0ecc152c129127d0a3600588be8513108c6ec428787e6371210dc20504350206005808110fa133443d867708de20f213dc09908f509464cb89250642252a117c8bf113a0c8444a422989a21272009c64300250886395873d0a86152c662421f90fa21e42b8886a841b23c426888e6841325f44b789790ae6240a103c28d1745080604c83871c9e3d920fac5dd0dba3d3a0f8c1eb107e04ac48741eb83d612fc47f41eb825a243a0f0c3fb089500e626684ef000a00e20d1c1971e2633b2070c94512c225641fe81e103460fcc095841310ba07ac07080e9123a0d040f88c610c7503864b08959025621740f080e112d607c61f9855b07fa104c1a086130dfa1054511874f1b7d07ae4b0895903460fcc095885d01c603844b5855b12cd03860708c968347259c4ac834112c204ac42e81a3082e34542c180e30b1e16844b58e3f1b520fec17186750e5e1c5c063874d0c01068e4ac834112c20f5c1f38c5f0ab6307c04f81a312d507864b083ff03c20f6473c88d507ae04ac42e82df12b21d241a08417183e345404f85c301c6142c2c7811b12d619d41fd8d9683c325846f589610c66259a0ebc3f50c52104a0e9c5e10bc600820e8c2b115e506fe1458e10837711c40d781b1179d06e6043846a80271414009416f87fe0fc20aac2f1063104f60cb82c7063605540e0408f81f604f2040c0991a0900e60cb82ed0d7e02040cb82ed0d7e33ec0b78039011e070a015c61b0b3600aa0acc2d502b105b616a816c836b190c19240bd832e0b0c682829109d100ae17880bd063a2a8428a84b7152600aa0d4c28d1eb5069e02e80f3039e056c0038d1c8143) (ReplayFast.packedGroup 6 0x5e2059c029016613e419a40b38596002c0148e450a5902be003800905d10286289823c80d3036c28285171829019e095806700d102367978f270a5d01a603487c480eb0d7c00040698256011c05d80a100d229bc080812b008e02ec0598b1b0a4a2a7404e876e80d304ac02380bb00d212d4046807508822b4a046c12b008e02ec07680be80d304ac4d04065856a2f641b98bda80630d6c000401587f6143474786ad03f61c5434a828480030004018893f00d2251c49e820d08da0a2c14a8523119a18743638339002a16640468945057e044c336870d0a4227fc2b589410ab624ec39280650ae6045c6ce80fb11f6225c2b782150e4608ea046c001006224fc1f1820c80d30004018893f00d204ac4284069841a00c400083fb00d20674046869b12890236018800107c624fa034c20d006200040348851127e02344a286291cee058c331866f1c7e038c49e85a107910236018800100d2214417183fb127e02344a08633127a16843b083c8811b00c40008851127e08a4198893a80d30004018812b127d00c609680c100620364338808d0a2604a40ce886116b201a2046c0c10062240c07585d914262ba424e86630cce0834266869d011a1a644b780f1033a15bc05740f18062240c06080eb0bb2284c331820d093a1334333869d011a0adc10d81af04fe31fa046c2b7114e1aa4161819d040a086c09f808d0386182c0c88c6f11b903ae005897c81b3199406c8a131205036606080310a6e144c4e2811e818300c431a820c8063083406082c510c200c40ce800b12fa187c5bb897e81830b144308031033a0b6c074800b12fa03044bf83fb1bad0306175820d03ee25ca018c00b12fa0b1443080bb0062237417a897f01820c944b940c181760b14430800b12fa00c446e82f512fe187c106408989f63ac2034cd3b12fd000607580d900d2000406080f101121dcc386864d0c9e078c416408981e2022403480c107662362078c0690182238c0fe800102da0742044c2b101120b4c03481fd15e5022603480010182022441685f711c503ae03483e9018223940fe81b280d3083403480eb0182022419c88c703a103ae03480c107d20bdc47240d98f520222034c20d01d603041f4808901b218cc078897711ca262c0fc82b3115e2c9c6a084b70cda13340d5870d00d103c604480d901d6030419c819d01e2238c71b88c30262236a078c0890672067406c81f90aaa07ac71b88910262229206cc08907d2261406088df02560362075c3e9011208340b887a91309039633286b31ab5030625f83e90182138404440c181ca022414180c110c603ac3d4886681d7022473182d103e20672072c0e507d203ac4578869032e0b540788905022a021c67340f185aa0ea2075c0890b8a03ac73688ac81d7022414180eb1cda22a2075c0e51cda02240cf881c81831f1406085331cfa1a5a073c26f01d50396095808992e60394044897f01ce218416a800b12fa0064481820d02060cfc13880bb01e203e473181ef114d039e072808912fe0b14765820c81cb091c0ce4089846e25cc43083fb001625f416b82b30f920bfc22782a91c061ac435980e501ce142c23a866f0cca1c0c3bb809f1c1e02244b7423780ce25ca106c97b041a04b44a1420d841a12fc432420d825625ea104c2e3070507ae45488ab02e222b20e6c3d707bd05c61f6800a81b30ce40ce861d05a6073420087a9056227fc17b81f903fa260c43188a90bb203a406c8203040a07ac13e8149058e2be41198739012a197c6c9806d12ea05c4733419f85aa0acc104819f0601082603e86b30cca1c0c4fe87730e82021c14d88a2833f01f40fe888905660c840ce819f04d60954457419f833e07c6226881d03e21acc3278775105907c63818773065e217a0cfc19f0d66078a0cfc2d50e061dcc189896c833b067448b8921025612fc422419d825a24820c4c54b1991055610688f482a3187c11e412585660af444e411f8016047c43e80671345047e05d811f1c0a002c49a81251226081407482db1a7626dc5ac867313661a8c124815d04fe12dc0c4813f0d250496160800b126a09e407a8311136e0a5c5ac86710cca26cc00584b7141622fc51580c919cd047e70280bb0c5e18d44d940bd85b61a940c88f308177047c05e8931135a04a443c81250ce22d6405d89b0824b2714156411f933e38140338878817b02f40f8811f02a2257208fc15510f204944d883fb006223c416f80bd055a1d8408f4155833a05546b589ac82ab06740aa8add135905564ae80bd02aa07c20cec9b1017a04a40ce895c817b02f40cf8878817b082c05e89ad16c2267a0f7c04908f5067e702819f0a26187c4d6419f93620ab4094865b10f1047e15685d9017a07c415c819f10f207bc172808b11e226b450982df078a198c4d8899f0cde1c3c1fd85a1023e1dc413241ef855a07c400c895c833f07c4094895d14260eac33289b10d660cf43c380b311e106761d581f0817b067405e895d13620eac13781f0817b02f44ae819d84ea26b20aac019135d02f600582ad017a095c0aa8271003207c20aac2f902a902f605e81f102a3006415640bd80160be419f86430d3d02ae0338952811704b4018404383a6054201cc8bd09a626b2018c0390efe00c201cc27305ce02ac188403184e60594005808b006200e402186390eca)))) (q (q (ReplayFast.packedGroup 6 0x2d6441e40c380f6164c06b807b006a3cfc0b38537023e12dc31a827f0a9e0e5c1678b6f027e06941a58dd6814f02e4266800b02be029c073807b04ee02e425b86a90c6a03cc2ae80c30bad029e0af807b04ee12dc0058427014e1cca0c5c00b01cd029e03d800b0c6a029a0afc15f006a0b04097415f80f602e4266800b0c6e039e24e80e0817301ec6a08635008d01ee0b3807a815b09e432484cd028501ee03d8537023e00d4056407b806a002c05c8167008e01ec073887d136e09a414640e7808e01ec01a89c501ce18f443d40e782ce26d203dc167006a002c023808b11e634fc17280b91222039c0c5815f10fa1fec146899704e601ea0afc99502be22f20c5c0351a7e002c4db88c102be2662073c167136a00d443d89a11222100c38d8e868173059c05c800b01ce26ca05cc18b006a002c04588f31a7e35544da803510f6022c479891105ca0adc50986630cde1c3c3bb8e8d03b609cc05c418b81ba257a094c2b305ae08fa06ec2f9008d02ae0c580dd00e9028e01a8f3f0ebd011e0978035825200d403380a3070602aa01ac047006a02ea06bc635096e09fc2ae855f0a4a14740d3403d8d02035c01e8037040d06d60c3818d007a3a620d7c08715a5066e13f878e828709e40a141638932058a05ec0bd0cc501fe0cd807f0151069642384371079067e0ee80c082cf34ec09780358d12186c01a89a082af0ddc083404b80962e6a0a0c559010602ea080c039136503be0c98e5481db040444c40df89660002032c85501d22462024c2b50092019206ac513025d00ae0b3802b0016258432b88f48057035401580df159e03b41d4890881db17940a040df8bca05044a940d581aa3b2c4af80d51d96037c509866511e61acc3c340df81aa3b2c015891081ab02ec02380bb005603542f2815701be215c56780ec81bf254c06f81fd055d03560058157134500ae06a812f005603bc4d0415781b206d2015c27100550486023800b033a14dc090811915d2127443d856f099a134c3298820824303a4023800b033a3cfc29b8119093a134c44a84cd09a2249404c81bf1eca2ba42b782c71c3a055c0e388c903360bd449b84050242110c1a3419d90fa03a449a414388ca11ea037c149008e069410b800b10fa24d40748c2b176600940a1806e83332d3c3ad41198016066428b80db0a0a309408c830f00d1066600580bb0332244c47c89bd0cc6011c337883d16b2242406c85528333002c77b8935056e044c4d1866301b219bc4db8b59037104660538119003224d416883a8831315240c441398c3e0bac21d8138832f01dc06041938516378a098c5490261064623b854318d905e61fe866f0eb21dda019c4b5081a18cc38f85d50dd2126401941738116059e033812e82030ac4080810711620fa445a828311160b4c1bc41018486356c080881e82c7175c2ea80330ab9054e0db88c105ea20820a8c01b0c75052e6c6855a8067158c019412787fe049a0a0c0d90b9104e669d8150826f09f40a94131804e3dda090c435032504360f2824a82070f042b441018256011a07cc1e51e9d03de43989a712ae22e44d4821d117216fc4c840f183f607fc46740d981b2166430e81cd1a2a0002076c3a91079036606c80f7025d03ae06384ca81bf006446240d9808e094c05d40d5839602ea068c2bf0bb20a4c35740cd8242059c41540b38c52002a056c87b136a0fec34d893280e70fcc1c440418082119c19a80230082271c0398467079a032c0b9806b02ee13541c080ad01660e541bf40b381a2034c04a40ad8166020e110873d01aa079a039c02308ce01040bb89c702e61b7c0398083079a01ac1c880ad003e034404a408387e60df41cc855905de02ea039c6df004601044e3817302ee036404180cd01a60e64039809b06fa156405d822118090336020806b0b39020e02080cd001a020c11280de81b307a412d80dc81ab1cf429f8545191d02ce2ac8a03017501ce069839080e301cc038801e812b2fe4018c105175500a65fd81051759006e0f2800b07fe00c404a814b038a03540058031012a0b2c0f280b300e600a4095814b038a072436c81c1052e006c09c80d9040e0434730812d1216255c18283a881b30d0477c8141098604dc6d48a8e816700040188073165600c40a582cb012a002c73086d9025604b4059895681ab17b4209404f87c6002a018c031009e032c067c077000102ce1828382809f002c1ff81d7018e02cc02780c186c20002027c04f090a031c05980bf86b20002027c03108aa002c0638199052202cc31681e50596177437d84bd076a0e441ac404986ee2c12018c0c5017e002c16580490a5a021c0598091025603240008b2b006203b41b08345003e0304027814906d2084c51f40c183ca115c00582cb1a1618a430b852d025a16242b2856701aa03fc2d480c102d617d442d40c1822a255a05fc00b03ca012405983ff0122177406280c9000200c407683450916007c06883f106d2092c06d40498192030402480b30122036400080ed068a007c06880cf017d03660598b2b0001012606080b301b20124000834501d9036600586170c5217b40de82cb01d603643658001068603b6064835881d700040648b2a81b3085477e8e0904ba16ca060c38d001500c61a18cd3090200c205fc00b09ce185c31485ed167a036c3658a0f0b0e) (q (ReplayFast.packedGroup 6 0xc342808e151bee1dac1ed80230231001603d800b005e191c144802b007a001400a809700be011c17382c100b6021405b81f31bba0e7c5a2806b045a01dc09b804280b7142c064805a805f00ac017805f802a037403d818b01160462017c015007a003403d80bb0106142c02d8085000a02dc01a812f005e032417382c11bbe0e1c1ed86f500be0f34631822b08ce2ac202dc03500162b4c043812f08fa022c43e819d00b500ae006807b0176002c21280830a1600f400a802b011601ec05d80350016048424e806f90fa016e64b89b6808b0b9c18781548057002c03d842501ba003405d803501c2215c31f8963024a324c0158cc8807b0054006807b001614cc32e84250281005601e8047008a002c00a88f500f6093c05d40158272011403d80bb006a002c00a824f10f9005602282bb00f602ec127807b0176002c0a289b705ca09d400a85a11345011644680351042002c45f807b01760bd446088b701b222f2015c5410fad003603d800d00560462006c047005600340bb817d02f6121c03d80bb006a0b040cc805b005a3474022806f08f602b4043849080b700340bb8035005605ec160819900f602ec0908c3301be00342438177058205ec02d8235041e0084558807b017600ac0908035001601e424e84cd09a62a9429e8e3106de05ba03cc00d02ee0b040bd805b1e9600d40158199051a039c01e82bb0056002c49a803510fa00340bb817d02f63b844db80b5048a06b4331810e80b701ec05d802b024200340bb803502f60b040cc856f15d2016c09d80e71869016e2e3803d80f6002c4d98101093900ae006817702f6002c01e820b0056144c16082350ade171c57489b2805700f401a802b01a900f6023800d001600f40bd8068807b0b940068165090e037c0e9817d02f601ec05d8035001603cc2e0861f00b621f448989b7023e23d415b801501c600c445f81a904ca0a7401e405b806a016c036cef71079016e079861f0b8e00340b28167001a05dc03d80bb0016016c38287131d1e154a02dc0351a7e00340bd807b0176054c17a88c1122a07ec068821918f500e606f84bc801b00d402d800d00721a1c097400d80b600340c1818501be00e4036807b017601e402382c3045e0514090865e80f300d403f812f058601e202dc05b001900e6006803900b701dc4bd403980f600e402d80a1008d016e0238039001a061406f8183018e03bc0b080f300b615bc7b3405b95d2051201cc5c1095200340c280df007202a401582e504c6029c108802100e2031c0648750805701ec005802b0c7d00e600681850b82060c2e3803900b601f403d80bb006a002c09080a501ae21f405c882081af01ec05d8121001a06142e081830b8e00e402d800b01ae0a3407381ff1a2204fc4db40d7801a060c0c285c10b8e00e402d807d00f602ec09080a501ae12740068183030a17042e3803900b601ec05d8121006a14f40b7861f025d035e03d80bb0173134c0d6847c814b316c613407d80f602ec01a800b108e24d444a80d700fa246c090861f027e24da02dc07b0176002c0ea8935049e225201cc07b006a016c68d82390231008e55882390d020292006c04700f602ec005800d004600e40458121028e053c05c89b6829f00340118039011601ec05d8121028e053c7628937017a245433b824f118102f615f85d9040a02f4509414f806a02e443f414780f600d4005813f028e20841618cfb0fa2020406281a2828f00d4005887d00f602ec26981af08f904fe3348c968073003401c814704ea053c2e0826701c60e2c0ba802304c6061c09f82031e1105d603d80bb006a20f448a82cd1189047e03d80bb006a002c08f887c82cf3bdc462414f80f6028201cc00d004600e405cc61f0876187c13f8687036a305a01cc00d004601ec05d8035028a0554187814f028a399c01c80b882bf00d469f811d023638fc1fc809f0402266205cc07b017600d409081a502be0fec05c415f926e10dc48a415580f610ec11e402380f602ec01a830705ce0bac1728309028a008c0a7c14f106223dc464888d0d422d620a7c07b017600d401c8152828b01ec05d8035001621f40ce811f936e0b3447a4039827e061a011c07b023d003603d80f5001a0b9c17583090072061c09f8023023f399c11e4039801626ca011c07b017600d40a988f2801b03d403d80bb006a002c06f81870072047c6fe802302920b040a786ed07161e3406a83c3028a18140aa81a106d20e8466680c5001a10641c38c051826150c0ba4155899a13140028dc0804700e407a811f1bfa037c0aa82c3004605fc0ef84e304b213340028afc804703d40aa82c30072061c0118261053a00f404a4155807203d40c3811f01be3a640da8095006a1c1c53b411f80f6002c31c80a0807300e403d81188073002c4d980f5030e052403d8039093903d613c830f01e701ec11e40e780f602ec0058f4281af01ec05d889503f62322061c07b0016055205ccdd70d360b7c46440a78b2a3c0203dc0dd008e01ec061827d0a6e029c08f80b9096e03d43428635039e157424c85770ba20cac4de86650ce200d479f89a51c7e21c2061c537014e047c05c84cd00f612dc023827f0c6a0afc0b380c30ba215bc2f587010e1619bc1818a1301ad030e03d84b70c6a12642ae80b90912030c010845d0335035e01a891511f2) (ReplayFast.packedGroup 6 0xf4a00bc085005a3d7a007c10b029900263558382800f26a4439820912ad000e0f280030aa2002a001c00f00b6006c6f380df0902061401c800303ca017c00a807900d6006c2ee8b2b0682002429a85b1098e027c058867f018a1c446bf800704de1d5c04b82ab002e038c09e8053005203b40828bae802f005c42d816b03c2011200bc5f50705001e02f808e800701e4007805b0036379c0bd80df0902061401c800706b2002429a8dbd098e000c19a40098e8e2b4a003c1e500ba01e4035834507320e3c06580070a6a008408681930502025c151868c800f021c02e801500f201ac00d8b39001229dc01b800700a5002621a81e500360ebc04e8ebf002e0eda003c0cd02d604544aa80f11135000e0f285dd0012001c01d83b707c2000c01783f0801f003c0c18048801f120402d8039003a003c36f8b2a801f019c240805b0072079400e801500f2006c6f3806b0a16037c0c3800f0196027c1c9806303da19fc3ab80db012e00c460282ab019a05ac64b8045808a046a007c0c50446025400781650b61003e0078da9083603ea033c1e50902016c01c801d002a017c00d8de70bba03e408682c9098e061c38880670196003c2108dfb01f60252033cc771bf6279c595401d8902016c01c801b1bce079403380f9021a0b2406a84c700ee007401782410466279c21086ff06b1007607c86df046203540f28015012a0d6401781f502160072033c01b002a019c0c1845b02ee056c0da80f480cf006c6f3848100b600e4024801501b6304404a8c0514ee1c246078bab069e04c460640498902016c01c801b1bce01ac1aa80c90376012202dc4bb00010116338866f0cca1ac476f85568067016c2908dca8027011400984b50265004e0098277008a350c25a80e70145004e0228033096a350c033845f0025019e0408015008a350c05c8171011a320a019c05d002a01146a184b5010601fc01980c9033d00ce02281710032019c08e808d006603844d582b1053e21d2019c04500ce02346a184cd003205c4019812910aa0fec0924033808a019c046801912b61bac0228067011a04740198876811b011425a84f51a8606ac0548da9066a065a019c045096a03a4046803304fa243208ec0450102142c6a184cd003205c4093811d125e011439a411d8252210c17183fb0b1619bc387811d0b5e047c48c412781c2213449c86eb056217341fd866f0e1e04742d7811f125901fe0b880451a8602045c787d5190616e422e807e824b038442a869b1231048616a8766823f038c2c780a882330da4010410f80be00f2084c05d073503b61bb81b101d9012602480ec80cf13bc3a940259196019c4254011802200943a5867b1ed104062a584ec80af11fc02b8c6c80db032403640f795a6130a07aca77012903ce07088a10d32253a077c73f1ea5030e3878e8d0a16030a073c45d02c503760c68041031d035e01f8bb8800b0a1c00240d59a1a0012019c033000903460a58004818705e400240bd824e001205dc0f7000901ce03980048173128c00240b79b760012057c0af000902d60e68004815b35e400240a98792001204dc09b0009029e0eb8004814b171400240a38e3e0012050c6910009025e29680048123156c002408b882a0012042c6fd0009020e0ec800481031034002407f8666001203ec339000901ee14c800480f31ea400240718daa0012037c9ff000901b64fd800480d7278c00240699b1a001202fc3fd000901761ff800480b71884002405988020012023c61700090116319800480871874002403d8826001201ac411000900be2078004805b0fcc002402b821206242a38cba80472f242a18bc2803304b4002401582560012009c34106ad00365d8810517f9002e6f580058026011c011800500f600d4005800d107a0204725821e801b011c009808b05ce003401180050016005448989b7126a2dcc102815d04990056023801301160b9c0068023000a33d448a80bd126d004e011800b0026059c47a4013802600d4005887d00f602ec00689b71d1e1c4c33280231426244a009c013004600d40364013801a008c03d80bb1dee0bd448a400d8026003406c800b1345004e00a8019000a004c006877901b2254a00ac00d01b2008c484400d8046003403d80bb0016036c2828517183a30242a58c1a8027008c03d800b002a00ac14080128057008c00a800b01ea01a200ac00d00f602ec01a80d91e7e03fc02380150c3e00f2011c047005600bc002807b0016008c289826d04160b9471786390b76283a011c02f00460514021802d004601ec05d8035001619c433a87030e2e15c410f88e71d1e2662021c02f00460514002807b017604840a1802d0046001403d80bb006a133406184d102be21aa015c02b000a0b1c00681490cfa09e45a78070807b310c2a58782805f136c0168005001a01ec005867d04f2032439b8059168100b60158023000a0b1c006800b0132339c0a48b41052e011c33e8279062201c439b8b4f04f6089c477814500ba3b846da402b81220012011c005008e09e401640158c3e03640514005801a01ec05d8005099a002c55280830a1600540b9865d006a04840b784d300dd001601e807b0016001431c8015006a04bc09d823c800b001400a8035008a04ba002c02b005e001400a80b7019601ec01a800b02e604bc1738155085a))) (q (q (ReplayFast.packedGroup 5 0x226a003c007002e0314000801908c62552002c005002e021c088866d0e1a0dec04980c900020c9c194802d00321abc07080230166009403a801d12ad0096002800106f603141a780ac80470004005834f0055005e0118001000a0ca419380d1002e00541c181b305a60b4416a81ff0052009473686ba804b0014000805900e20ca419380d10542009c0124029802a2092013c001000a0ca4016809900e635bc0444023802e00540008007003200240148023070606cc2fa86eb05ae07fc414876502a1008e16a802d146a0452004c0150011005e01680170122001c00fc015097e0fa44414017800e004625f800f802a2202003c0050002003c1a080150002004c0198019000d003e007806d00e9003e000834f002d000e001800f00c20212007c003010a004400a80fd01a6000c0078075005a031409a808b01ee377a008c0bf0002000c19480111bfe37940698123017a007a001c0bf000200e400a8001006200040088dff003202fc05a8015006e01d422c84bb0972009c37880030c750046008803500150046008803b00460f0402f806100ea02fc22c80010906074c00a867f07e21c246d485a70231008e01180008077004400080bf00731d140654011810a01d405f84590002120c0e9810300c2004201bc0ff1aea034c6ff403194ee1c22013c001011604246f28023815e1c22008c00f0135002e0118075017e11640058ca1190e32cc0138181009a0042005c105001a02fc0188105001a01d405f845902f600dc6058c19180601340c8847f0016152463640379be202fa005cc2300163082013cca1198205ec0c0800b18ea3d840258cc2804701d405f845917862ef45e08023004e003402a83ad0d9a0cea013c075017e11645de8023004e2eec0bd80319be2305a013cbc100ae2f0a005c54d0015008e5e18537004615245e3800b801607940168c64801b31040138c3d00de00dc0068075187e310c0638c3500a22f92006c001004e30f41a88c43001a00040138c3d0072002c1a8806f0062035c5e68c470a8a055a01cc001004e30f41a88537001a00fc0188bcd09421b9c367805d074e00f41bb8bb9188d009e0138c35000203245e6803906a604046214039804e031c05b4027986a2ed40138323018200343798181185e1a2c2298bcd018a2f946f78bde806f017401e89df08b201a401f800c8063125c0608031186201bc23980c513ce2f946258445093e1b8c35b8195186900c6060803700ba010401e80711772108406d86f304de28c4055402f800201dc25d80c101ba01d2014c05f00e1008600c802110b600040198121070500860098000803b017c715834903a6) (ReplayFast.packedGroup 4 0x2a00bc0070b6e0002008c009000e001400c80150002253c00880f311423b4c08b866311a602944b483a50175004600280190012006c17880e0801f00043b18341064a16b437887431bca109c0754009964e0394003c011001e00540048b270cca1acc0038a5f07d2212403e8882801f001c0074011802a0082004c007002a00640108858800f00540028019000e214c11480e1009e216a003c015164e1994359801114be005c003884d00120e0a003c015000e0014593866d0e1a0ac451d886e802f001c00b4011803601e400a8b270cca1acc0d98a4502d1001e008804f000d0046593866d0e1a0072003c0150776209c00880071081007600a80050ae2179c003883a802300541d4815900131dd40b640058012006400880e10d720012008c001002201e402780090032005442d85b712d1004600d8009003201e444d8a0b0cc6002400c895b002a01ec42a40098012004403c800509e2007a008c0090002007401980a10021002600284cd0012008c59386650d660ac400a83830366127476f816d03fe39b441340238012007600284cd164e199435982b1002a12741f48edf110d002600d80150012011c1c181b307d20b540b44009805a043c03c8008802f0eec014400784fa00ba002c02d1bbe005c00c8001018a0264003800508c6)) (q (ReplayFast.packedGroup 2 0x1a6407081e5008e043c4aa400380120064005800f12ca0034736800312a9003e00580090032005c4aa400b80120044005800d8032005406c807d0086019407f800c8017002400c805d0022029c07082bf000e001400c81130452198c4a880c31291000e0008341001e002c3a180c7000603bc390400b819e) (ReplayFast.packedGroup 1 0x7097e00140008003002600644ab40058002000c00980330032005c4b440038012001400c800b020e003c4b28003113e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24592 : (runProg 6 (evenMask 217) (s24592,get4 s24592 0) p24592).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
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
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 53] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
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
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h12 h14 h28 h42 h44 h64 h72 h76 h80 h84 h88 h103 h104 h106
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u10 := (R u42 (R u14 (R u12 Z472 12) 14) 42)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u44 (R u42 (R u12 Z2246 12) 42) 44)
  have u48 := (R u44 (R u42 (R u12 Z2255 12) 42) 44)
  have u36 := (R u44 (R u42 (R u12 Z2257 12) 42) 44)
  have u60 := (R u44 (R u42 (R u12 Z2258 12) 42) 44)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s24592 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4704 u48 48),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1224 u8 8) u20 20),Z6048,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R u109 Z2411 109),(R (R Z7216 u10 10) u28 28),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3237⟩,⟨⟨(R u65 Z226 65),(R Z5307 u60 60),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1462 u76 76),(R Z6228 u10 10),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨(R u113 Z2602 113),(R (R Z7661 u88 88) u104 104),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3496⟩,⟨⟨(R Z562 u76 76),Z5607,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R Z6462 u88 88) u104 104),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,Z2782,Z3873⟩,⟨⟨(R u84 Z1030 84),(R (R Z5783 u36 36) u60 60),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1969,Z6654,Z1969,Z1969⟩,Z2990,Z4426⟩⟩,⟨⟨⟨Z35,(R Z5217 u48 48),Z35,Z35⟩,⟨(R (R Z1333 u10 10) u28 28),Z6084,(R (R Z1333 u10 10) u28 28),(R (R Z1333 u10 10) u28 28)⟩,⟨(R u49 Z2505 49),(R (R Z7286 u10 10) u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3298⟩,⟨⟨Z314,(R Z5461 u60 60),Z314,Z314⟩,⟨(R u93 Z1495 93),Z6350,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z7711 u28 28) u64 64) u104 104),(R (R (R Z2653 u20 20) u36 36) u60 60),(R (R (R Z2653 u20 20) u36 36) u60 60)⟩,Z3574⟩,⟨⟨(R u80 Z755 80),(R (R Z5667 u36 36) u48 48),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6500 u28 28),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u103 Z2821 103),Z4206⟩,⟨⟨(R u93 Z1088 93),(R (R (R Z5854 u43 43) u48 48) u60 60),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6708 u64 64),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z3035,Z4506⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5245,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1374,Z6136,Z1374,Z1374⟩,⟨Z2522,(R (R Z7376 u64 64) u104 104),Z2522,Z2522⟩,Z3315⟩,⟨⟨(R u103 Z346 103),(R Z5502 u48 48),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R u93 Z1527 93),Z6386,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2694 49),(R (R Z7811 u64 64) u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3639⟩,⟨⟨Z900,(R Z5713 u36 36),Z900,Z900⟩,⟨(R u103 Z1796 103),Z6546,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2847,Z4316⟩,⟨⟨(R Z1142 u88 88),Z5958,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2231,(R Z6855 u64 64),Z2231,Z2231⟩,Z3083,Z4551⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5272 u36 36) u48 48),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1407,(R (R Z6186 u10 10) u88 88),Z1407,Z1407⟩,⟨(R u113 Z2555 113),(R Z7540 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3434⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),(R (R Z5548 u36 36) u60 60),(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1568 29),Z6426,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2763,Z3773⟩,⟨⟨(R Z959 u20 20),(R Z5745 u48 48),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6586,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u49 Z2895 49),Z4374⟩,⟨⟨Z1169,(R Z6000 u104 104),Z1169,Z1169⟩,⟨(R u109 Z2319 109),(R (R Z7042 u10 10) u28 28),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3150 93) 109),Z4618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4710 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1261 29),(R Z6056 u88 88),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7235 u10 10) u88 88),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3258⟩,⟨⟨(R u14 Z256 14),(R Z5421 u36 36),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z6246 u88 88),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u113 Z2612 113),(R Z7673 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3506⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5638 u43 43) u48 48),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u80 Z1642 80),(R Z6474 u88 88),(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2786,Z3877⟩,⟨⟨(R (R u84 Z1037 84) u88 88),(R (R Z5787 u36 36) u60 60),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨(R Z1974 u104 104),Z6664,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R Z2996 u106 106),(R Z4452 u48 48)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5221,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1347,Z6092,Z1347,Z1347⟩,⟨(R u113 Z2509 113),(R Z7308 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3302⟩,⟨⟨(R u72 Z328 72),(R Z5469 u36 36),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R u93 Z1499 93),(R Z6358 u28 28),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u84 Z2663 84),(R Z7725 u28 28),(R u84 Z2663 84),(R u84 Z2663 84)⟩,Z3594⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R (R Z5693 u43 43) u48 48),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1751,(R Z6512 u28 28),Z1751,Z1751⟩,Z2828,(R Z4215 u36 36)⟩,⟨⟨Z1105,(R (R Z5861 u43 43) u60 60),Z1105,Z1105⟩,⟨(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R Z6752 u10 10) u88 88),(R (R (R Z2053 u8 8) u36 36) u39 39),(R (R (R Z2053 u8 8) u36 36) u39 39)⟩,Z3042,(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5254,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1381 u28 28),Z6148,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u49 Z2526 49),Z7392,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3328⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R Z5527 u48 48),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨(R u93 Z1533 93),Z6396,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2720 113),(R Z7836 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3649⟩,⟨⟨(R u84 Z920 84),(R Z5719 u43 43),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1800,Z6554,Z1800,Z1800⟩,Z2856,(R Z4330 u36 36)⟩,⟨⟨Z1146,Z5976,Z1146,Z1146⟩,⟨(R Z2238 u108 108),(R Z6880 u64 64),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3091,(R (R Z4569 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5276 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1411,(R (R Z6191 u10 10) u28 28),Z1411,Z1411⟩,⟨Z2574,(R Z7544 u104 104),Z2574,Z2574⟩,Z3455⟩,⟨⟨(R u12 Z518 12),Z5555,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1582 93),Z6434,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2770,Z3799⟩,⟨⟨(R u84 Z969 84),(R Z5751 u60 60),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6596,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u113 Z2933 113),Z4386⟩,⟨⟨Z1191,Z6012,Z1191,Z1191⟩,⟨(R u109 Z2323 109),(R Z7096 u28 28),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3182 u46 46) u64 64),(R (R Z4682 u43 43) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4726 u60 60),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1292 93),Z6064,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u80 Z2477 80),(R (R Z7243 u10 10) u28 28),(R u80 Z2477 80),(R u80 Z2477 80)⟩,Z3263⟩,⟨⟨(R u72 Z276 72),(R Z5433 u36 36),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u93 Z1487 93),Z6260,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2616 113),(R Z7680 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3536⟩,⟨⟨(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R Z5644 u48 48) u60 60),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z693 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R Z1654 u88 88),(R Z6482 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,Z2805,Z3881⟩,⟨⟨Z1042,(R (R Z5804 u43 43) u60 60),Z1042,Z1042⟩,⟨(R u103 Z2016 103),Z6676,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z3026,(R Z4474 u36 36)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5230 u48 48),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1353,Z6114,Z1353,Z1353⟩,⟨(R u113 Z2513 113),(R Z7331 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3306⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z5476 u48 48),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z6366,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u84 Z2669 84),Z7761,(R u84 Z2669 84),(R u84 Z2669 84)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5698 u48 48),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,(R Z6520 u28 28),Z1761,Z1761⟩,(R u103 Z2832 103),(R Z4236 u48 48)⟩,⟨⟨Z1111,(R Z5865 u48 48),Z1111,Z1111⟩,⟨(R u109 Z2121 109),(R (R Z6763 u10 10) u64 64),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3047,(R Z4535 u48 48)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z5258 u36 36),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1385 u28 28),Z6156,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u49 Z2531 49),(R (R Z7501 u28 28) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3352⟩,⟨⟨(R u65 Z441 65),(R Z5537 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1554 29),(R Z6404 u88 88),(R u29 Z1554 29),(R u29 Z1554 29)⟩,Z2748,Z3708⟩,⟨⟨(R u84 Z924 84),Z5724,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1848,(R Z6566 u64 64),Z1848,Z1848⟩,Z2871,(R Z4350 u48 48)⟩,⟨⟨Z1151,(R Z5984 u88 88),Z1151,Z1151⟩,⟨(R u45 Z2304 45),(R Z6951 u104 104),(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3100,(R Z4576 u36 36)⟩⟩,⟨⟨⟨(R u84 (R u72 Z173 72) 84),(R (R Z5298 u43 43) u48 48),(R u84 (R u72 Z173 72) 84),(R u84 (R u72 Z173 72) 84)⟩,⟨Z1443,(R Z6200 u10 10),Z1443,Z1443⟩,⟨(R u49 Z2578 49),(R (R Z7567 u28 28) u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3462⟩,⟨⟨Z554,(R Z5577 u48 48),Z554,Z554⟩,⟨(R u93 Z1592 93),(R Z6448 u64 64),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2774,Z3816⟩,⟨⟨Z988,(R Z5757 u36 36),Z988,Z988⟩,⟨Z1931,(R Z6608 u104 104),Z1931,Z1931⟩,Z2953,(R Z4403 u48 48)⟩,⟨⟨(R Z1196 u88 88),Z6020,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2328 109),(R Z7124 u28 28),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3205,(R Z4694 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5208,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1316,(R Z6072 u104 104),Z1316,Z1316⟩,⟨(R u49 Z2494 49),(R (R Z7264 u10 10) u64 64),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3294⟩,⟨⟨(R u72 Z289 72),Z5455,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u93 Z1491 93),Z6278,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2649 u36 36) u60 60),(R Z7692 u28 28),(R (R Z2649 u36 36) u60 60),(R (R Z2649 u36 36) u60 60)⟩,Z3547⟩,⟨⟨Z724,(R Z5657 u43 43),Z724,Z724⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6492 u64 64) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,Z2817,Z3886⟩,⟨⟨(R u93 Z1076 93),(R Z5810 u48 48),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u103 Z2022 103),(R Z6688 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z3031,(R Z4495 u48 48)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5237 u36 36),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1357,(R Z6128 u28 28),Z1357,Z1357⟩,⟨(R u113 Z2517 113),(R (R Z7352 u28 28) u64 64),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3311⟩,⟨⟨(R u103 Z341 103),(R (R Z5496 u43 43) u60 60),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨(R u29 Z1507 29),Z6378,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u84 Z2673 84),(R Z7804 u104 104),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3620⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5707,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1786 u36 36) u39 39) u43 43),Z6534,(R (R (R Z1786 u36 36) u39 39) u43 43),(R (R (R Z1786 u36 36) u39 39) u43 43)⟩,Z2841,Z4246⟩,⟨⟨Z1119,(R Z5907 u88 88),Z1119,Z1119⟩,⟨(R u42 Z2144 42),(R Z6798 u104 104),(R u42 Z2144 42),(R u42 Z2144 42)⟩,Z3051,(R Z4543 u60 60)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5264,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1402,(R Z6178 u10 10),Z1402,Z1402⟩,⟨(R u113 Z2551 113),(R Z7517 u28 28),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3375⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z5542 u36 36),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1564 29),Z6412,(R u29 Z1564 29),(R u29 Z1564 29)⟩,Z2753,Z3756⟩,⟨⟨Z928,(R Z5741 u43 43),Z928,Z928⟩,⟨(R (R Z1866 u104 104) u108 108),Z6578,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,(R (R Z2889 u88 88) u104 104),(R Z4358 u60 60)⟩,⟨⟨Z1160,Z5992,Z1160,Z1160⟩,⟨(R u109 Z2315 109),(R Z6982 u28 28),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 (R u29 Z3115 29) 45),(R Z4603 u48 48)⟩⟩,⟨⟨⟨Z194,(R Z5303 u48 48),Z194,Z194⟩,⟨(R u84 Z1450 84),(R Z6214 u10 10),(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u49 Z2588 49),(R (R Z7638 u28 28) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3488⟩,⟨⟨Z558,(R Z5593 u48 48),Z558,Z558⟩,⟨Z1606,(R Z6454 u88 88),Z1606,Z1606⟩,Z2778,Z3854⟩,⟨⟨(R u84 Z1023 84),(R (R Z5779 u36 36) u48 48),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1943,(R Z6616 u104 104),Z1943,Z1943⟩,Z2979,(R Z4410 u60 60)⟩,⟨⟨Z1203,Z6030,Z1203,Z1203⟩,⟨Z2382,(R (R Z7177 u10 10) u28 28),Z2382,Z2382⟩,Z3209,(R (R Z4700 u48 48) u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4706 u48 48),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1254,Z6050,Z1254,Z1254⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7226 u10 10) u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3242⟩,⟨⟨(R u65 Z232 65),Z5309,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u29 Z1468 29),(R (R Z6232 u10 10) u64 64),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u113 Z2603 113),(R (R Z7662 u88 88) u104 104),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3498⟩,⟨⟨(R Z563 u76 76),(R (R Z5612 u36 36) u48 48),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z6464 u88 88) u104 104),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,Z2783,Z3874⟩,⟨⟨(R u84 Z1031 84),(R Z5784 u36 36),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1971 u104 104),Z6656,(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R Z2993 u106 106),(R Z4430 u36 36)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5218,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1336,Z6086,Z1336,Z1336⟩,⟨(R u113 Z2506 113),(R (R Z7289 u10 10) u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3299⟩,⟨⟨Z317,(R Z5464 u36 36),Z317,Z317⟩,⟨(R u93 Z1496 93),Z6352,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R (R Z2654 u20 20) u36 36) u60 60),(R Z7718 u28 28),(R (R (R Z2654 u20 20) u36 36) u60 60),(R (R (R Z2654 u20 20) u36 36) u60 60)⟩,Z3575⟩,⟨⟨(R u80 Z756 80),(R Z5668 u36 36),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1712,(R (R Z6502 u28 28) u104 104),Z1712,Z1712⟩,Z2822,Z4207⟩,⟨⟨Z1091,(R (R Z5855 u43 43) u48 48),Z1091,Z1091⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6710 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,Z3037,Z4510⟩⟩,⟨⟨⟨Z87,Z5247,Z87,Z87⟩,⟨Z1375,(R Z6138 u104 104),Z1375,Z1375⟩,⟨(R u49 Z2523 49),(R Z7387 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3316⟩,⟨⟨(R u72 Z380 72),(R Z5511 u36 36),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u93 Z1528 93),Z6388,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2708 113),(R (R Z7814 u64 64) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3641⟩,⟨⟨(R Z904 u20 20),(R (R Z5714 u36 36) u60 60),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u103 Z1797 103),Z6548,(R u103 Z1797 103),(R u103 Z1797 103)⟩,Z2850,Z4318⟩,⟨⟨(R Z1143 u88 88),Z5960,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2235,(R (R Z6862 u64 64) u104 104),Z2235,Z2235⟩,Z3085,(R Z4554 u36 36)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5273 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1408,(R (R Z6187 u10 10) u88 88),Z1408,Z1408⟩,⟨(R u113 Z2556 113),(R Z7541 u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3451⟩,⟨⟨Z512,(R Z5549 u36 36),Z512,Z512⟩,⟨(R u29 Z1569 29),Z6428,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2764,Z3793⟩,⟨⟨(R Z960 u20 20),(R Z5746 u48 48),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6588,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u113 Z2921 113),Z4378⟩,⟨⟨Z1170,Z6006,Z1170,Z1170⟩,⟨(R u109 Z2320 109),(R Z7057 u28 28),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3151 93) 109),(R (R Z4675 u43 43) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4718,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1281 93),(R Z6058 u28 28),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R (R Z7237 u10 10) u64 64) u88 88),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3259⟩,⟨⟨(R u14 Z265 14),Z5422,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨(R u93 Z1484 93),(R Z6248 u88 88),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2613 113),(R Z7674 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3521⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5640 u43 43) u60 60),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u80 Z1644 80),(R Z6476 u88 88),(R u80 Z1644 80),(R u80 Z1644 80)⟩,Z2787,Z3878⟩,⟨⟨(R (R u84 Z1038 84) u88 88),(R Z5788 u36 36),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1975,Z6668,Z1975,Z1975⟩,(R Z2997 u106 106),(R Z4458 u60 60)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5224,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1348,Z6094,Z1348,Z1348⟩,⟨(R u113 Z2510 113),(R Z7309 u28 28),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3303⟩,⟨⟨(R u72 Z329 72),(R (R Z5470 u36 36) u60 60),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1500,(R Z6360 u28 28),Z1500,Z1500⟩,⟨(R u84 Z2664 84),(R (R Z7726 u28 28) u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3595⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R (R Z5695 u43 43) u60 60),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1754,(R Z6514 u28 28),Z1754,Z1754⟩,(R u103 Z2829 103),(R Z4216 u36 36)⟩,⟨⟨Z1106,(R Z5862 u43 43),Z1106,Z1106⟩,⟨(R (R (R Z2054 u8 8) u39 39) u48 48),(R (R Z6753 u10 10) u28 28),(R (R (R Z2054 u8 8) u39 39) u48 48),(R (R (R Z2054 u8 8) u39 39) u48 48)⟩,Z3043,Z4518⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5255 u60 60),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1382 u28 28),Z6150,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u49 Z2528 49),(R Z7396 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3337⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R Z5529 u60 60),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u93 Z1535 93),(R Z6398 u64 64),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2731,Z7844,Z2731,Z2731⟩,Z3651⟩,⟨⟨(R u84 Z921 84),(R Z5720 u48 48),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u103 Z1809 103),Z6556,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2859,(R Z4332 u36 36)⟩,⟨⟨(R Z1147 u88 88),Z5978,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2239 u108 108),(R Z6901 u10 10),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3093,(R (R Z4570 u36 36) u48 48)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5280 u48 48),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1412,(R (R Z6192 u10 10) u28 28),Z1412,Z1412⟩,⟨Z2575,(R (R Z7545 u64 64) u104 104),Z2575,Z2575⟩,Z3456⟩,⟨⟨Z524,(R Z5556 u60 60),Z524,Z524⟩,⟨(R u93 Z1583 93),Z6438,(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2771,Z3800⟩,⟨⟨(R u84 Z971 84),Z5752,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6598 u64 64),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u113 Z2934 113),Z4388⟩,⟨⟨Z1192,Z6014,Z1192,Z1192⟩,⟨(R u109 Z2324 109),(R Z7106 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3183 u46 46),(R (R Z4683 u43 43) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4727 u60 60),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1293 93),Z6066,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7244 u10 10) u28 28),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3291⟩,⟨⟨(R u72 Z277 72),(R Z5438 u48 48),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u93 Z1488 93),(R Z6262 u104 104),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2617 113),(R (R Z7681 u64 64) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3538⟩,⟨⟨(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R Z5645 u48 48),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46),(R (R (R u14 (R (R Z694 u10 10) u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6484 u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R Z2810 u39 39),Z3882⟩,⟨⟨(R u29 Z1044 29),(R Z5807 u48 48),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z2019 103),Z6680,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z3028,Z4478⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5231,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1354,Z6118,Z1354,Z1354⟩,⟨(R u113 Z2514 113),(R (R Z7332 u28 28) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3307⟩,⟨⟨(R u72 Z334 72),Z5477,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u29 Z1504 29),Z6368,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u84 Z2670 84),(R (R Z7775 u64 64) u104 104),(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3615⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5699 u48 48) u60 60),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1762 u106 106),(R (R Z6530 u28 28) u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u103 Z2833 103),Z4238⟩,⟨⟨Z1114,(R (R Z5866 u48 48) u60 60),Z1114,Z1114⟩,⟨(R u109 Z2122 109),(R Z6768 u28 28),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3048,(R Z4536 u48 48)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z5259,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1394,(R Z6168 u64 64),Z1394,Z1394⟩,⟨(R u49 Z2532 49),(R (R Z7504 u88 88) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3353⟩,⟨⟨(R u65 Z447 65),(R Z5539 u60 60),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u29 Z1555 29),(R Z6406 u28 28),(R u29 Z1555 29),(R u29 Z1555 29)⟩,Z2749,Z3733⟩,⟨⟨(R u84 Z925 84),(R (R Z5738 u43 43) u48 48),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1854,(R Z6568 u64 64),Z1854,Z1854⟩,Z2877,(R Z4351 u48 48)⟩,⟨⟨Z1154,(R Z5986 u28 28),Z1154,Z1154⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),(R Z6958 u64 64),(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,(R Z3101 u108 108),(R (R Z4578 u36 36) u60 60)⟩⟩,⟨⟨⟨(R u84 (R u72 Z179 72) 84),(R (R Z5300 u43 43) u60 60),(R u84 (R u72 Z179 72) 84),(R u84 (R u72 Z179 72) 84)⟩,⟨(R u84 Z1444 84),(R (R Z6202 u10 10) u104 104),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u49 Z2579 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3463⟩,⟨⟨Z555,(R (R Z5578 u48 48) u60 60),Z555,Z555⟩,⟨(R u93 Z1593 93),(R (R Z6450 u28 28) u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,Z2775,Z3818⟩,⟨⟨(R u84 Z1017 84),(R (R (R Z5774 u36 36) u43 43) u48 48),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1936,(R Z6610 u104 104),Z1936,Z1936⟩,(R u42 Z2965 42),(R Z4404 u48 48)⟩,⟨⟨(R Z1197 u88 88),Z6022,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2357 109),Z7165,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3206,(R Z4695 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1328 u10 10) u28 28),Z6078,(R (R Z1328 u10 10) u28 28),(R (R Z1328 u10 10) u28 28)⟩,⟨(R u49 Z2495 49),(R (R Z7269 u10 10) u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3295⟩,⟨⟨Z292,(R Z5458 u43 43),Z292,Z292⟩,⟨(R u93 Z1492 93),Z6280,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2650 u20 20) u60 60),(R (R Z7706 u28 28) u104 104),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,Z3564⟩,⟨⟨(R (R Z745 u13 13) u16 16),(R Z5658 u48 48),(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6494 u28 28),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,Z2818,Z4194⟩,⟨⟨(R u93 Z1077 93),(R Z5811 u60 60),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6694,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z3032,(R Z4496 u48 48)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5238,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1358,Z6130,Z1358,Z1358⟩,⟨(R u113 Z2518 113),Z7358,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3312⟩,⟨⟨(R u103 Z342 103),(R Z5499 u48 48),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z6380,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u84 Z2674 84),(R (R Z7807 u64 64) u104 104),(R u84 Z2674 84),(R u84 Z2674 84)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5708 u36 36),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1787 u36 36) u39 39) u43 43),Z6536,(R (R (R Z1787 u36 36) u39 39) u43 43),(R (R (R Z1787 u36 36) u39 39) u43 43)⟩,Z2843,Z4250⟩,⟨⟨Z1120,Z5935,Z1120,Z1120⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z6817 u64 64),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,Z3079,Z4546⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5265 u60 60),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1403,(R Z6180 u10 10),Z1403,Z1403⟩,⟨(R u113 Z2552 113),(R Z7520 u28 28),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3382⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),(R (R Z5545 u36 36) u43 43),(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1565 29),Z6414,(R u29 Z1565 29),(R u29 Z1565 29)⟩,Z2754,Z3763⟩,⟨⟨Z934,(R Z5742 u43 43),Z934,Z934⟩,⟨(R Z1867 u104 104),Z6580,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z2890 u88 88) u104 104),Z4362⟩,⟨⟨Z1164,Z5994,Z1164,Z1164⟩,⟨(R u109 Z2316 109),(R (R Z6984 u28 28) u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3121 29) 45),(R Z4604 u48 48)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5304 u48 48) u60 60),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1452,(R Z6215 u10 10),Z1452,Z1452⟩,⟨(R u49 Z2589 49),(R (R Z7640 u28 28) u88 88),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3489⟩,⟨⟨(R Z559 u76 76),(R Z5598 u36 36),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R (R Z1627 u16 16) u28 28),(R Z6456 u88 88),(R (R Z1627 u16 16) u28 28),(R (R Z1627 u16 16) u28 28)⟩,Z2779,Z3861⟩,⟨⟨(R u84 Z1024 84),(R (R (R Z5780 u36 36) u48 48) u60 60),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1957,(R Z6618 u104 104),Z1957,Z1957⟩,Z2983,(R Z4411 u60 60)⟩,⟨⟨Z1205,(R Z6034 u10 10),Z1205,Z1205⟩,⟨(R u45 Z2398 45),(R (R Z7180 u10 10) u104 104),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R Z3233 u64 64),(R Z4701 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4707 u48 48),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1255 29),Z6052,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u109 Z2420 109),(R (R (R Z7227 u10 10) u28 28) u88 88),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3243⟩,⟨⟨Z244,(R Z5311 u60 60),Z244,Z244⟩,⟨(R u29 Z1473 29),Z6238,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2604 113),(R (R Z7663 u88 88) u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3501⟩,⟨⟨(R u44 (R u12 Z574 12) 44),(R Z5616 u36 36),(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R Z6470 u88 88),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,Z2784,Z3875⟩,⟨⟨(R u84 Z1035 84),(R Z5785 u36 36),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R Z1972 u104 104),Z6658,(R Z1972 u104 104),(R Z1972 u104 104)⟩,Z2994,(R Z4450 u48 48)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5219 u60 60),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1341,Z6088,Z1341,Z1341⟩,⟨(R u113 Z2507 113),(R (R Z7291 u10 10) u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3300⟩,⟨⟨(R Z321 u8 8),(R (R Z5467 u36 36) u43 43),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1497 93),(R Z6354 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨Z2659,(R Z7719 u28 28),Z2659,Z2659⟩,Z3589⟩,⟨⟨(R u80 Z758 80),(R Z5675 u48 48),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R Z1735 u36 36),(R (R Z6504 u28 28) u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R u103 Z2823 103),Z4210⟩,⟨⟨Z1095,(R (R Z5856 u43 43) u48 48),Z1095,Z1095⟩,⟨(R u103 Z2029 103),(R Z6712 u64 64),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z3038,Z4511⟩⟩,⟨⟨⟨Z88,(R Z5248 u36 36),Z88,Z88⟩,⟨Z1376,(R Z6140 u104 104),Z1376,Z1376⟩,⟨(R u49 Z2524 49),Z7390,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3317⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5516 u48 48),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1530 93),Z6392,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2714 113),Z7833,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3642⟩,⟨⟨(R Z906 u20 20),(R Z5715 u36 36),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u103 Z1798 103),Z6550,(R u103 Z1798 103),(R u103 Z1798 103)⟩,Z2852,Z4322⟩,⟨⟨(R Z1144 u88 88),(R Z5962 u10 10),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R Z2236 u108 108),Z6876,(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3087,(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5274 u36 36) u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1409,(R (R Z6188 u10 10) u88 88),Z1409,Z1409⟩,⟨(R u113 Z2557 113),(R Z7542 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3452⟩,⟨⟨(R u12 Z513 12),(R Z5550 u36 36),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1580 93),Z6430,(R u93 Z1580 93),(R u93 Z1580 93)⟩,Z2768,Z3794⟩,⟨⟨(R u84 Z967 84),Z5749,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R u109 Z1905 109),Z6590,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u113 Z2927 113),(R Z4382 u36 36)⟩,⟨⟨Z1172,Z6008,Z1172,Z1172⟩,⟨(R u109 Z2321 109),(R Z7067 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3158,(R (R Z4676 u43 43) u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4722 u60 60),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1286 93),(R Z6060 u28 28),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2424 109),(R (R Z7238 u10 10) u28 28),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3260⟩,⟨⟨(R u14 Z267 14),(R Z5426 u48 48),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R u93 Z1485 93),(R Z6252 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2614 113),(R (R Z7677 u64 64) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3527⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5642 u43 43),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u80 Z1648 80),(R Z6478 u88 88),(R u80 Z1648 80),(R u80 Z1648 80)⟩,Z2796,Z3879⟩,⟨⟨(R (R u84 Z1040 84) u88 88),(R (R Z5802 u43 43) u48 48),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨(R Z1976 u104 104),(R Z6672 u64 64),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R Z2998 u106 106),Z4462⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5225 u36 36),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1349,Z6096,Z1349,Z1349⟩,⟨(R u113 Z2511 113),(R Z7312 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3304⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R Z5471 u36 36),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨(R u29 Z1501 29),Z6362,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2665,(R (R Z7729 u28 28) u64 64),Z2665,Z2665⟩,Z3596⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z5696 u43 43),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R Z1759 u106 106),(R Z6516 u28 28),(R Z1759 u106 106),(R Z1759 u106 106)⟩,(R u103 Z2830 103),(R Z4234 u48 48)⟩,⟨⟨Z1107,(R (R Z5863 u48 48) u60 60),Z1107,Z1107⟩,⟨(R (R (R (R Z2055 u8 8) u36 36) u39 39) u48 48),(R (R Z6756 u10 10) u104 104),(R (R (R (R Z2055 u8 8) u36 36) u39 39) u48 48),(R (R (R (R Z2055 u8 8) u36 36) u39 39) u48 48)⟩,Z3044,(R Z4531 u43 43)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5256,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1383 u28 28),Z6152,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u49 Z2529 49),(R Z7489 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩,⟨⟨(R u65 Z434 65),(R Z5532 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1552 u78 78),(R Z6400 u64 64),(R Z1552 u78 78),(R Z1552 u78 78)⟩,Z2734,Z3689⟩,⟨⟨(R u84 Z922 84),Z5721,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1815,Z6560,Z1815,Z1815⟩,Z2867,Z4334⟩,⟨⟨Z1148,Z5980,Z1148,Z1148⟩,⟨(R Z2240 u108 108),(R Z6931 u64 64),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3096,(R (R Z4572 u36 36) u48 48)⟩⟩,⟨⟨⟨Z141,Z5281,Z141,Z141⟩,⟨Z1440,(R Z6194 u10 10),Z1440,Z1440⟩,⟨(R u49 Z2576 49),Z7552,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3458⟩,⟨⟨Z550,(R (R Z5572 u43 43) u48 48),Z550,Z550⟩,⟨(R u93 Z1590 93),Z6440,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2772,Z3811⟩,⟨⟨Z979,(R (R Z5755 u36 36) u43 43),Z979,Z979⟩,⟨(R u109 Z1917 109),(R Z6600 u64 64),(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2942,(R Z4399 u43 43)⟩,⟨⟨Z1193,Z6016,Z1193,Z1193⟩,⟨(R u109 Z2325 109),(R (R Z7107 u28 28) u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3195,(R Z4687 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4730,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1299 93),Z6068,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u49 Z2490 49),(R (R Z7245 u10 10) u28 28),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3292⟩,⟨⟨(R u72 Z285 72),(R Z5449 u48 48),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u93 Z1489 93),Z6272,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2626,(R (R Z7684 u64 64) u88 88),Z2626,Z2626⟩,Z3540⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R Z5646 u48 48),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6488 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,Z2815,Z3884⟩,⟨⟨Z1065,(R (R Z5808 u48 48) u60 60),Z1065,Z1065⟩,⟨(R u103 Z2020 103),Z6682,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z3029,(R Z4491 u43 43)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5233,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1355,(R Z6122 u88 88),Z1355,Z1355⟩,⟨(R u113 Z2515 113),(R (R Z7342 u64 64) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3308⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z5480,(R u103 (R u72 Z335 72) 103),(R u103 (R u72 Z335 72) 103)⟩,⟨(R u29 Z1505 29),(R Z6370 u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2671,Z7789,Z2671,Z2671⟩,Z3616⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5700 u48 48),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1763 u106 106),(R (R Z6531 u28 28) u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2835,(R Z4242 u60 60)⟩,⟨⟨Z1116,(R (R Z5867 u48 48) u60 60),Z1116,Z1116⟩,⟨(R u109 Z2128 109),(R Z6778 u64 64),(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3049,Z4538⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z5262 u43 43),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1395,(R Z6170 u10 10),Z1395,Z1395⟩,⟨(R u113 Z2549 113),(R (R Z7511 u64 64) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3357⟩,⟨⟨Z455,Z5540,Z455,Z455⟩,⟨(R u29 Z1556 29),(R Z6408 u28 28),(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2750,Z3735⟩,⟨⟨Z926,(R Z5739 u43 43),Z926,Z926⟩,⟨Z1860,(R Z6570 u104 104),Z1860,Z1860⟩,(R Z2887 u104 104),(R Z4352 u48 48)⟩,⟨⟨Z1155,(R Z5988 u28 28),Z1155,Z1155⟩,⟨(R u109 Z2313 109),(R (R Z6971 u28 28) u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3103 u108 108),(R (R Z4580 u36 36) u60 60)⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z5301 u43 43),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1446,(R Z6210 u10 10),Z1446,Z1446⟩,⟨(R u49 Z2586 49),(R (R Z7611 u64 64) u104 104),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3465⟩,⟨⟨Z556,(R Z5579 u48 48),Z556,Z556⟩,⟨(R u93 Z1594 93),(R (R Z6451 u28 28) u88 88),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2776,Z3825⟩,⟨⟨(R u84 Z1018 84),(R (R Z5775 u36 36) u43 43),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1937,(R Z6612 u104 104),Z1937,Z1937⟩,Z2973,Z4406⟩,⟨⟨(R Z1198 u88 88),(R Z6026 u64 64),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2358 109),(R Z7175 u10 10),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3207,(R Z4696 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5212 u36 36),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1329 u28 28),Z6080,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨(R u49 Z2497 49),(R Z7280 u10 10),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3296⟩,⟨⟨(R Z298 u78 78),(R Z5459 u48 48),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1493 93),Z6282,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2651 u20 20) u36 36),(R (R Z7707 u28 28) u104 104),(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,Z3566⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5661,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6496 u28 28),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u103 Z2819 103),Z4198⟩,⟨⟨(R u93 Z1082 93),Z5813,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R (R u103 Z2025 103) u104 104),Z6696,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z3033,Z4498⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5242 u48 48),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1359,Z6132,Z1359,Z1359⟩,⟨(R u113 Z2519 113),(R Z7361 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3313⟩,⟨⟨(R u103 Z344 103),(R (R Z5500 u48 48) u60 60),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R u29 Z1509 29),Z6382,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨Z2675,(R Z7808 u104 104),Z2675,Z2675⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5711 u36 36) u43 43),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z6538 u104 104),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,Z2844,Z4251⟩,⟨⟨Z1131,Z5954,Z1131,Z1131⟩,⟨(R (R u42 (R Z2161 u10 10) 42) u46 46),(R (R Z6828 u64 64) u88 88),(R (R u42 (R Z2161 u10 10) 42) u46 46),(R (R u42 (R Z2161 u10 10) 42) u46 46)⟩,Z3080,Z4547⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5266,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1405,(R Z6182 u10 10),Z1405,Z1405⟩,⟨(R u113 Z2553 113),(R Z7523 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3385⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z5546 u36 36) u48 48),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1566 29),(R Z6418 u104 104),(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2757,Z3767⟩,⟨⟨Z936,(R Z5743 u48 48),Z936,Z936⟩,⟨(R Z1868 u108 108),Z6582,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R (R Z2891 u88 88) u104 104),Z4366⟩,⟨⟨Z1165,Z5996,Z1165,Z1165⟩,⟨(R u109 Z2317 109),(R Z6987 u28 28),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3141 93) 109),Z4608⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5305 u48 48),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u84 Z1454 84),(R Z6218 u10 10),(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨(R u49 Z2590 49),(R (R Z7641 u28 28) u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3491⟩,⟨⟨(R Z560 u76 76),(R Z5603 u48 48),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z6458 u88 88),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2780,Z3866⟩,⟨⟨(R u84 Z1025 84),(R (R Z5781 u36 36) u48 48),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1967,(R Z6620 u104 104),Z1967,Z1967⟩,Z2985,Z4418⟩,⟨⟨Z1210,Z6038,Z1210,Z1210⟩,⟨(R u109 Z2409 109),(R (R Z7187 u10 10) u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R Z3234 u64 64),(R Z4702 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4708 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1260 29),(R Z6054 u88 88),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u109 Z2421 109),(R (R Z7234 u10 10) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3255⟩,⟨⟨Z247,Z5312,Z247,Z247⟩,⟨(R u29 Z1477 29),Z6244,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2605 113),(R (R (R Z7666 u64 64) u88 88) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3505⟩,⟨⟨(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R Z5620 u48 48),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u10 10) 12) u16 16) u28 28)⟩,⟨(R u80 Z1638 80),(R Z6472 u88 88),(R u80 Z1638 80),(R u80 Z1638 80)⟩,Z2785,Z3876⟩,⟨⟨(R (R u84 Z1036 84) u88 88),(R (R Z5786 u36 36) u60 60),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨(R Z1973 u104 104),Z6660,(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R Z2995 u106 106),(R Z4451 u48 48)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5220,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1345,Z6090,Z1345,Z1345⟩,⟨(R u113 Z2508 113),Z7307,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3301⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R (R Z5468 u36 36) u48 48),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1498 93),(R Z6356 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u84 Z2661 84),(R Z7723 u28 28),(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3591⟩,⟨⟨Z776,Z5676,Z776,Z776⟩,⟨Z1750,(R Z6510 u28 28),Z1750,Z1750⟩,(R u103 Z2827 103),Z4211⟩,⟨⟨Z1096,(R (R Z5857 u43 43) u60 60),Z1096,Z1096⟩,⟨(R (R (R Z2051 u36 36) u39 39) u48 48),(R Z6714 u10 10),(R (R (R Z2051 u36 36) u39 39) u48 48),(R (R (R Z2051 u36 36) u39 39) u48 48)⟩,Z3041,(R Z4515 u36 36)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5253 u48 48),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1380,Z6146,Z1380,Z1380⟩,⟨(R u49 Z2525 49),(R Z7391 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3325⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5522 u36 36),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1531 93),Z6394,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2719 113),Z7835,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3645⟩,⟨⟨(R Z907 u20 20),(R Z5716 u36 36),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1799,Z6552,Z1799,Z1799⟩,Z2853,Z4326⟩,⟨⟨(R Z1145 u88 88),Z5974,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z2237 u108 108),(R Z6877 u64 64),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3089,(R (R Z4568 u36 36) u43 43)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5275 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1410,(R (R Z6190 u10 10) u28 28),Z1410,Z1410⟩,⟨(R u113 Z2558 113),(R Z7543 u104 104),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3454⟩,⟨⟨(R u12 Z517 12),(R Z5554 u48 48),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u93 Z1581 93),Z6432,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2769,Z3795⟩,⟨⟨(R u84 Z968 84),(R Z5750 u60 60),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u109 Z1906 109),Z6594,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u113 Z2928 113),(R Z4384 u36 36)⟩,⟨⟨Z1187,Z6010,Z1187,Z1187⟩,⟨(R u109 Z2322 109),(R Z7087 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R (R Z3181 u46 46) u64 64),(R Z4679 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4723 u60 60),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u93 Z1287 93),Z6062,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u80 Z2471 80),(R (R (R Z7240 u10 10) u28 28) u104 104),(R u80 Z2471 80),(R u80 Z2471 80)⟩,Z3261⟩,⟨⟨(R Z270 u8 8),Z5427,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1486 93),Z6258,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2615 113),(R Z7678 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3531⟩,⟨⟨(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),(R Z5643 u48 48),(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16),(R (R u14 (R (R Z692 u10 10) u13 13) 14) u16 16)⟩,⟨(R u80 Z1651 80),(R Z6480 u88 88),(R u80 Z1651 80),(R u80 Z1651 80)⟩,Z2802,Z3880⟩,⟨⟨(R (R u84 Z1041 84) u88 88),(R Z5803 u43 43),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨(R u103 Z2015 103),Z6674,(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2999,Z4466⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5229 u43 43),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1350,(R Z6100 u64 64),Z1350,Z1350⟩,⟨(R u113 Z2512 113),(R Z7319 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3305⟩,⟨⟨(R u72 Z332 72),(R Z5472 u36 36),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u29 Z1502 29),Z6364,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u84 Z2667 84),(R (R Z7731 u28 28) u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3613⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R Z5697 u43 43),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R Z1760 u106 106),(R Z6518 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2831,(R Z4235 u48 48)⟩,⟨⟨Z1108,(R Z5864 u48 48),Z1108,Z1108⟩,⟨(R (R (R Z2056 u8 8) u36 36) u48 48),(R Z6759 u10 10),(R (R (R Z2056 u8 8) u36 36) u48 48),(R (R (R Z2056 u8 8) u36 36) u48 48)⟩,Z3046,(R Z4534 u48 48)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5257,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1384 u28 28),Z6154,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u49 Z2530 49),(R Z7493 u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3351⟩,⟨⟨(R u65 Z440 65),(R Z5536 u43 43),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1553,(R Z6402 u88 88),Z1553,Z1553⟩,Z2742,Z3691⟩,⟨⟨(R u84 Z923 84),(R Z5722 u60 60),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1847,Z6562,Z1847,Z1847⟩,Z2868,Z4336⟩,⟨⟨Z1149,(R Z5982 u88 88),Z1149,Z1149⟩,⟨Z2241,(R Z6948 u28 28),Z2241,Z2241⟩,(R Z3099 u108 108),(R Z4575 u36 36)⟩⟩,⟨⟨⟨(R (R (R Z164 u8 8) u20 20) u36 36),(R Z5282 u60 60),(R (R (R Z164 u8 8) u20 20) u36 36),(R (R (R Z164 u8 8) u20 20) u36 36)⟩,⟨(R u84 Z1441 84),(R Z6198 u10 10),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u49 Z2577 49),Z7559,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3460⟩,⟨⟨Z551,(R (R Z5574 u43 43) u60 60),Z551,Z551⟩,⟨(R u93 Z1591 93),(R Z6446 u64 64),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2773,Z3813⟩,⟨⟨Z980,(R (R Z5756 u36 36) u48 48),Z980,Z980⟩,⟨Z1924,(R Z6606 u104 104),Z1924,Z1924⟩,Z2946,(R Z4402 u48 48)⟩,⟨⟨(R Z1195 u88 88),Z6018,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2326 109),(R (R Z7117 u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3201,(R Z4691 u43 43)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4731,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1307,(R Z6070 u104 104),Z1307,Z1307⟩,⟨(R u49 Z2491 49),(R (R (R Z7247 u10 10) u28 28) u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3293⟩,⟨⟨(R u72 Z286 72),(R Z5454 u36 36),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u93 Z1490 93),Z6274,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2628,(R (R Z7689 u28 28) u104 104),Z2628,Z2628⟩,Z3545⟩,⟨⟨(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R Z5653 u36 36),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46),(R (R u14 (R (R Z696 u10 10) u13 13) 14) u46 46)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6490 u64 64) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u103 Z2816 103),Z3885⟩,⟨⟨(R u93 Z1070 93),(R Z5809 u48 48),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u103 Z2021 103),(R Z6686 u64 64),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z3030,(R Z4494 u48 48)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5234,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1356,(R Z6124 u88 88),Z1356,Z1356⟩,⟨(R u113 Z2516 113),(R (R Z7345 u28 28) u104 104),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3309⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R (R Z5494 u43 43) u48 48),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u29 (R u14 Z1506 14) 29),(R Z6372 u104 104),(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u84 Z2672 84),(R Z7803 u104 104),(R u84 Z2672 84),(R u84 Z2672 84)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5701 u48 48),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1765,(R (R Z6532 u28 28) u64 64),Z1765,Z1765⟩,Z2840,(R Z4243 u60 60)⟩,⟨⟨Z1117,(R Z5868 u48 48),Z1117,Z1117⟩,⟨(R Z2133 u106 106),(R Z6795 u28 28),(R Z2133 u106 106),(R Z2133 u106 106)⟩,Z3050,(R Z4542 u60 60)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z5263 u48 48),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1396,(R Z6171 u10 10),Z1396,Z1396⟩,⟨(R u113 Z2550 113),(R (R Z7514 u28 28) u104 104),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3359⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z5541,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u29 Z1557 29),Z6410,(R u29 Z1557 29),(R u29 Z1557 29)⟩,Z2751,Z3741⟩,⟨⟨Z927,(R (R Z5740 u43 43) u60 60),Z927,Z927⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6572 u104 104),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R Z2888 u88 88),Z4354⟩,⟨⟨Z1158,Z5990,Z1158,Z1158⟩,⟨(R u109 Z2314 109),(R (R Z6981 u64 64) u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3104 u108 108),(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R u84 (R u72 Z186 72) 84),(R Z5302 u43 43),(R u84 (R u72 Z186 72) 84),(R u84 (R u72 Z186 72) 84)⟩,⟨(R u84 Z1448 84),(R Z6212 u10 10),(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨(R u49 Z2587 49),Z7625,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3467⟩,⟨⟨Z557,(R Z5580 u48 48),Z557,Z557⟩,⟨(R u93 Z1595 93),(R (R Z6452 u28 28) u88 88),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2777,Z3830⟩,⟨⟨(R u84 Z1019 84),(R (R Z5778 u36 36) u43 43),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1940,(R Z6614 u104 104),Z1940,Z1940⟩,Z2976,Z4408⟩,⟨⟨(R Z1199 u88 88),(R Z6028 u64 64),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2363 109),(R (R Z7176 u10 10) u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3208,(R (R Z4699 u48 48) u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5213,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1330 u10 10) u28 28),Z6082,(R (R Z1330 u10 10) u28 28),(R (R Z1330 u10 10) u28 28)⟩,⟨(R u49 Z2501 49),(R Z7285 u10 10),(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3297⟩,⟨⟨Z300,Z5460,Z300,Z300⟩,⟨(R u93 Z1494 93),(R Z6292 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R Z7708 u28 28) u104 104),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩,Z3572⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z5666 u36 36) u43 43),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6498 u28 28),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z2820,Z4202⟩,⟨⟨(R u93 Z1083 93),(R (R Z5853 u43 43) u48 48),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6698 u64 64),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,Z3034,(R Z4502 u60 60)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5243,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,Z6134,Z1360,Z1360⟩,⟨(R u113 Z2521 113),(R Z7369 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3314⟩,⟨⟨(R u103 Z345 103),(R Z5501 u48 48),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z6384,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u49 Z2682 49),(R Z7810 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3635⟩,⟨⟨Z883,(R (R Z5712 u36 36) u48 48),Z883,Z883⟩,⟨(R (R Z1789 u36 36) u43 43),(R Z6540 u104 104),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,Z2846,Z4314⟩,⟨⟨Z1140,Z5956,Z1140,Z1140⟩,⟨Z2230,(R (R Z6838 u28 28) u64 64),Z2230,Z2230⟩,Z3082,Z4550⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5268 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1406,(R Z6184 u10 10),Z1406,Z1406⟩,⟨(R u113 Z2554 113),(R Z7531 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3433⟩,⟨⟨(R (R Z510 u78 78) u106 106),(R Z5547 u36 36),(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R u29 Z1567 29),(R Z6420 u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,Z2762,Z3769⟩,⟨⟨(R Z957 u20 20),(R (R Z5744 u48 48) u60 60),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6584,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R (R Z2892 u88 88) u104 104),Z4370⟩,⟨⟨Z1167,(R Z5998 u104 104),Z1167,Z1167⟩,⟨(R u109 Z2318 109),Z7029,(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3147 93) 109),(R Z4610 u60 60)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5306 u48 48),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u84 Z1457 84),(R Z6220 u10 10),(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨(R u49 Z2591 49),(R (R (R Z7642 u28 28) u64 64) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3495⟩,⟨⟨(R Z561 u76 76),Z5604,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R Z6460 u88 88),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,Z2781,Z3868⟩,⟨⟨(R u84 Z1029 84),(R (R Z5782 u36 36) u48 48),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1968,(R Z6624 u104 104),Z1968,Z1968⟩,Z2987,Z4422⟩,⟨⟨Z1216,Z6046,Z1216,Z1216⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z7207 u10 10) u104 104),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R Z3235 u64 64),(R Z4703 u48 48)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24592 ok24592)
