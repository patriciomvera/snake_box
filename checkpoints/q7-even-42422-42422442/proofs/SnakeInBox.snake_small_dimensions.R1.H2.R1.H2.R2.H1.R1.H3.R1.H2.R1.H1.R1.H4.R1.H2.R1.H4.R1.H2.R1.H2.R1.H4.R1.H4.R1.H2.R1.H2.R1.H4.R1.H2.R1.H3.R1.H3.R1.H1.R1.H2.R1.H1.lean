import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s25950 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 12080021534) (lf 57349) (lf 57349)) (node (lf 16308953267) (lf 137998104985612) (lf 16308953267) (lf 16308953267)) (node (lf 761939) (lf 1062924286098604040) (lf 761939) (lf 761939)) (lf 2072701)) (node (node (lf 145140366778374) (lf 14362001472) (lf 145140366778374) (lf 145140366778374)) (node (lf 8389107765) (lf 1130517865746268182) (lf 8389107765) (lf 8389107765)) (node (lf 1876069) (lf 936838888352776228) (lf 1876069) (lf 1876069)) (lf 3522847)) (node (node (lf 12147925125) (lf 138549740404808) (lf 12147925125) (lf 12147925125)) (node (lf 48933166964745) (lf 130852286480440) (lf 48933166964745) (lf 48933166964745)) (node (lf 139104127639725) (lf 8560226107782356140102) (lf 139104127639725) (lf 139104127639725)) (lf 3473761)) (node (node (lf 127005338443943) (lf 1116992771199664182) (lf 127005338443943) (lf 127005338443943)) (node (lf 1712209) (lf 1062977065811017832) (lf 1712209) (lf 1712209)) (lf 9298276040563618513076) (lf 16643981379))) (node (node (node (lf 872488965) (lf 1376352) (lf 872488965) (lf 872488965)) (node (lf 31339772698647) (lf 1130485979371716622) (lf 31339772698647) (lf 31339772698647)) (node (lf 1728667) (lf 1153030365653811212) (lf 1728667) (lf 1728667)) (lf 141304358953199)) (node (node (lf 1206988890263601156) (lf 117661971955796) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 17114325167) (lf 882795697320525860) (lf 17114325167) (lf 17114325167)) (node (lf 16443613413) (lf 882796792335859750) (lf 16443613413) (lf 16443613413)) (lf 3244337)) (node (node (lf 14429905047) (lf 7822203208151649861676) (lf 14429905047) (lf 14429905047)) (node (lf 1679563) (lf 1130533261996294212) (lf 1679563) (lf 1679563)) (node (lf 140203773485231) (lf 1107999865461997648) (lf 140203773485231) (lf 140203773485231)) (lf 3482023)) (node (node (lf 92919873962120) (lf 1117010363385823296) (lf 92919873962120) (lf 92919873962120)) (node (lf 64327135043605) (lf 140754334613612) (lf 64327135043605) (lf 64327135043605)) (lf 113039213253971785714155574) (lf 878297596391964716))) (node (node (node (lf 13221601413) (lf 98967723868206) (lf 13221601413) (lf 13221601413)) (node (lf 66524816023605) (lf 1107970730014720014) (lf 66524816023605) (lf 66524816023605)) (node (lf 8523604055) (lf 882786896731209748) (lf 8523604055) (lf 8523604055)) (lf 3260675)) (node (node (lf 1215988393071165446) (lf 95662343831582) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 46734412128261) (lf 140754334023716) (lf 46734412128261) (lf 46734412128261)) (node (lf 6912794663) (lf 108857557303352) (lf 6912794663) (lf 6912794663)) (lf 3547567)) (node (node (lf 352291) (lf 819750793988456494) (lf 352291) (lf 352291)) (node (lf 112713566560397) (lf 1130533262130511942) (lf 112713566560397) (lf 112713566560397)) (lf 1657385143260479568) (lf 3391869)) (node (node (lf 7315234829) (lf 1130493675550572552) (lf 7315234829) (lf 7315234829)) (node (lf 65426915254343) (lf 6124994647185017716744) (lf 65426915254343) (lf 65426915254343)) (lf 9372063017957968363702) (lf 819754099167117364))) (node (node (node (lf 9597689991) (lf 117659824472116) (lf 9597689991) (lf 9597689991)) (node (lf 1564851) (lf 1130531059751780372) (lf 1564851) (lf 1564851)) (node (lf 843843) (lf 140747555405846) (lf 843843) (lf 843843)) (lf 3244301)) (node (node (lf 14026907785) (lf 954858789789138990) (lf 14026907785) (lf 14026907785)) (node (lf 12027736550504451858498) (lf 1098969578946330662) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 136355080093924) (lf 9076689904751377694788) (lf 136355080093924) (lf 136355080093924)) (lf 3359063)) (node (node (lf 125906229469349) (lf 7896125293534955274286) (lf 125906229469349) (lf 125906229469349)) (node (lf 14966988999) (lf 1098992668690514000) (lf 14966988999) (lf 14966988999)) (lf 139104933028083) (lf 13087653934)) (node (node (lf 1071961176664260774) (lf 1130533257969762312) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951382) (lf 7305793433487435923464) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 13872496542763149099064) (lf 117660831105096)))) (node (node (node (node (lf 155655) (lf 14362001438) (lf 155655) (lf 155655)) (node (lf 64325255864357) (lf 936833944040112140) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608356753915930) (lf 140746615881736) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304224719085)) (node (node (lf 11342520455) (lf 17046683712) (lf 11342520455) (lf 11342520455)) (node (lf 16980091053) (lf 1130531059885998102) (lf 16980091053) (lf 16980091053)) (node (lf 7047258149) (lf 9002947946860493013028) (lf 7047258149) (lf 7047258149)) (lf 3260709)) (node (node (lf 954862087049461892) (lf 1144026466813460556) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 44535120437257) (lf 138005219033144) (lf 44535120437257) (lf 44535120437257)) (node (lf 130307497500845) (lf 1044943972181147718) (lf 130307497500845) (lf 130307497500845)) (lf 3162467)) (node (node (lf 100617059360903) (lf 112155286896704) (lf 100617059360903) (lf 100617059360903)) (node (lf 1712333) (lf 1099005862830047336) (lf 1712333) (lf 1712333)) (lf 9298276040562678857908) (lf 94569275613228))) (node (node (node (lf 1409392645) (lf 95669054717996) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123407855654) (lf 882790748645785614) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 1153055654421626892) (lf 1810525) (lf 1810525)) (lf 9445881521099197104318)) (node (node (lf 1207006484530044932) (lf 14362083414) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 1597507) (lf 936838892849070116) (lf 1597507) (lf 1597507)) (node (lf 16443547813) (lf 936839987864404006) (lf 16443547813) (lf 16443547813)) (lf 3408183)) (node (node (lf 10134659209) (lf 9150395803058917769260) (lf 10134659209) (lf 10134659209)) (node (lf 1663115) (lf 1130537660042870852) (lf 1663115) (lf 1663115)) (node (lf 16040911023) (lf 1153055658985029712) (lf 16040911023) (lf 16040911023)) (lf 3342709)) (node (node (lf 127554691580040) (lf 1117009263874179144) (lf 127554691580040) (lf 127554691580040)) (node (lf 117112149942421) (lf 140753461534830) (lf 117112149942421) (lf 117112149942421)) (lf 140204444672231) (lf 918828892922937388))) (node (node (node (lf 7231862348606289805445) (lf 112161863598126) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 516157) (lf 738675560972320788) (lf 516157) (lf 516157)) (node (lf 17114587351) (lf 140747421188116) (lf 17114587351) (lf 17114587351)) (lf 3416479)) (node (node (lf 11745222791) (lf 116553870213150) (lf 11745222791) (lf 11745222791)) (node (lf 97926681079912863791333380) (lf 891803996086911014) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 129749620555832) (lf 15638257831) (lf 15638257831)) (lf 3293509)) (node (node (lf 1466531) (lf 7896026214343152943150) (lf 1466531) (lf 1466531)) (node (lf 130306960662733) (lf 1107994370387132486) (lf 130306960662733) (lf 130306960662733)) (lf 9224480056519836713138) (lf 3359103)) (node (node (lf 1062952877763674276) (lf 137997836550152) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 65426781003799) (lf 7231862342004387381256) (lf 65426781003799) (lf 65426781003799)) (lf 66528440393833) (lf 1135014320561684532))) (node (node (node (lf 10134610055) (lf 139650057355316) (lf 10134610055) (lf 10134610055)) (node (lf 1466539) (lf 1130538756333289492) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 1153055655092715542) (lf 1892581) (lf 1892581)) (lf 3195157)) (node (node (lf 1204243) (lf 98967321575476) (lf 1204243) (lf 1204243)) (node (lf 12027736550504384708614) (lf 140754334040102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 136355080093864) (lf 9002947964452679057476) (lf 136355080093864) (lf 136355080093864)) (lf 3178841)) (node (node (lf 6641602578041397330052) (lf 1116991671688036404) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16040730767) (lf 140754334384208) (lf 16040730767) (lf 16040730767)) (lf 139104664576181) (lf 12214362166)) (node (node (lf 8781505959233624260750) (lf 1130537656016338952) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53332287348821) (lf 9076680864566774104072) (lf 53332287348821) (lf 53332287348821)) (lf 141303956283625) (lf 963882483530252364)))) (node (node (node (node (lf 1106053) (lf 17046683678) (lf 1106053) (lf 1106053)) (node (lf 134702322458773) (lf 1062934733606715404) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056413) (lf 1153055654153191432) (lf 2056413) (lf 2056413)) (lf 9445872513900345131196)) (node (node (lf 1384585) (lf 16912449608) (lf 1384585) (lf 1384585)) (node (lf 8523358271) (lf 1130534358420930582) (lf 8523358271) (lf 8523358271)) (node (lf 7852564549) (lf 140748494929956) (lf 7852564549) (lf 7852564549)) (lf 3211559)) (node (node (lf 47832447049751) (lf 1135043456814514296) (lf 47832447049751) (lf 47832447049751)) (node (lf 57730333810761) (lf 1130512371275055172) (lf 57730333810761) (lf 57730333810761)) (node (lf 1067481769849749676) (lf 140750776631366) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3457381)) (node (node (lf 8486322024707362447522) (lf 138546787188800) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14295916691) (lf 140754334580840) (lf 14295916691) (lf 14295916691)) (lf 66528440148023) (lf 100066832859171))) (node (node (node (lf 4630683653) (lf 11543314476) (lf 4630683653) (lf 4630683653)) (node (lf 855784546461073558) (lf 85221681332238) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 8389369941) (lf 140747018272782) (lf 8389369941) (lf 8389369941)) (lf 17249059068)) (node (node (lf 11610988677) (lf 16912449632) (lf 11610988677) (lf 11610988677)) (node (lf 680003) (lf 1044925283906158628) (lf 680003) (lf 680003)) (node (lf 7986815079) (lf 9076861025044543668262) (lf 7986815079) (lf 7986815079)) (lf 3277113)) (node (node (lf 253979) (lf 94562832351276) (lf 253979) (lf 253979)) (node (lf 44535388872717) (lf 140754334285892) (lf 44535388872717) (lf 44535388872717)) (node (lf 909421) (lf 140753461166168) (lf 909421) (lf 909421)) (lf 3277175)) (node (node (lf 11745468587) (lf 1135023662652194900) (lf 11745468587) (lf 11745468587)) (node (lf 134704470204565) (lf 140753998405750) (lf 134704470204565) (lf 134704470204565)) (lf 136905775440055) (lf 95661806960675))) (node (node (node (lf 2617319431) (lf 136351119769646) (lf 2617319431) (lf 2617319431)) (node (lf 516123) (lf 137998641856532) (lf 516123) (lf 516123)) (node (lf 1585320401457348688) (lf 1153011674626949142) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3383707)) (node (node (lf 11745222791) (lf 94569274867756) (lf 11745222791) (lf 11745222791)) (node (lf 117111747289221) (lf 91269867700262) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 140753326932024) (lf 16577781959) (lf 16577781959)) (lf 3227975)) (node (node (lf 10773348927599370608674) (lf 95662343979054) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 130305886822541) (lf 114359611883600) (lf 130305886822541) (lf 130305886822541)) (lf 66528305913909) (lf 116561319460899)) (node (node (lf 1062952877763625100) (lf 1130512367248523272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 103367511432038939215151126) (lf 1153011673687425032) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 66528440295481) (lf 954870335600754742))) (node (node (node (lf 13355901063) (lf 117659958689846) (lf 13355901063) (lf 13355901063)) (node (lf 2056363) (lf 747682760361295894) (lf 2056363) (lf 2056363)) (node (lf 1876131) (lf 140748494667812) (lf 1876131) (lf 1876131)) (lf 3211543)) (node (node (lf 14161207443) (lf 963870387090407478) (lf 14161207443) (lf 14161207443)) (node (lf 44535120453701) (lf 138001997414456) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040943819) (lf 1098986069003272260) (lf 16040943819) (lf 16040943819)) (lf 3359067)) (node (node (lf 8412526040113556504708) (lf 1116991671688233012) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16040648847) (lf 138004547862616) (lf 16040648847) (lf 16040648847)) (lf 139104933028021) (lf 589891)) (node (node (lf 532525) (lf 140747891343368) (lf 532525) (lf 532525)) (node (lf 66526963769431) (lf 8560181037701221892104) (lf 66526963769431) (lf 66526963769431)) (lf 140754200477928) (lf 1144030866671910996)))) (node (node (node (node (lf 1597575) (lf 12215189558) (lf 1597575) (lf 1597575)) (node (lf 1098977826827436180) (lf 1130537656284774412) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2056415) (lf 7674584201973245181964) (lf 2056415) (lf 2056415)) (lf 2089087)) (node (node (lf 9597722763) (lf 13690994764) (lf 9597722763) (lf 9597722763)) (node (lf 8523341871) (lf 140754333909014) (lf 8523341871) (lf 8523341871)) (node (lf 15906709733) (lf 91265371144230) (lf 15906709733) (lf 15906709733)) (lf 3326247)) (node (node (lf 12282159251) (lf 6715398563727063498796) (lf 12282159251) (lf 12282159251)) (node (lf 99135754527527676485877828) (lf 138001863344196) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 8523735147) (lf 1153055658313941062) (lf 8523735147) (lf 8523735147)) (lf 3309929)) (node (node (lf 92919941079177) (lf 963886874261880896) (lf 92919941079177) (lf 92919941079177)) (node (lf 1744981) (lf 1130537662727225452) (lf 1744981) (lf 1744981)) (lf 69826975031351) (lf 112163273637964))) (node (node (node (lf 11074084997) (lf 11543511084) (lf 11074084997) (lf 11074084997)) (node (lf 1107989974220062870) (lf 1062934733740933134) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16980353229) (lf 140747018534926) (lf 16980353229) (lf 16980353229)) (lf 3187075)) (node (node (lf 918828891447050372) (lf 783720896249823262) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1728707) (lf 1098968479434702884) (lf 1728707) (lf 1728707)) (node (lf 7449927751) (lf 936856480001851448) (lf 7449927751) (lf 7449927751)) (lf 3375425)) (node (node (lf 10551960982613777399822) (lf 918828887084433452) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 100344827885064449117683724) (lf 138001997561926) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315726417) (lf 9076870070726705397868) (lf 7315726417) (lf 7315726417)) (lf 3449251)) (node (node (lf 15772016811) (lf 698136016694919176) (lf 15772016811) (lf 15772016811)) (node (lf 1098995421161226388) (lf 7231763262812585050120) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204310323415) (lf 95662344003630))) (node (node (node (lf 4764852231) (lf 12080119860) (lf 4764852231) (lf 4764852231)) (node (lf 1548467) (lf 1130512368053829652) (lf 1548467) (lf 1548467)) (node (lf 942181) (lf 1153029266813255702) (lf 942181) (lf 942181)) (lf 3260681)) (node (node (lf 1171593) (lf 1116987276863143980) (lf 1171593) (lf 1171593)) (node (lf 8412670172895966150788) (lf 1062940781927301158) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121032777) (lf 891820484265033796) (lf 8121032777) (lf 8121032777)) (lf 3457353)) (node (node (lf 99517413531813) (lf 1144009971319963694) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132620) (lf 1062963871671484496) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 112434676557187077582258228) (lf 13087637548)) (node (node (lf 7449468943) (lf 137997836812296) (lf 7449468943) (lf 7449468943)) (node (lf 135804653068487) (lf 882780298319167496) (lf 135804653068487) (lf 135804653068487)) (lf 66528305946681) (lf 117660831105088))) (node (node (node (lf 145136138895364) (lf 139650191573046) (lf 145136138895364) (lf 145136138895364)) (node (lf 4362575925) (lf 1130511268676403222) (lf 4362575925) (lf 4362575925)) (node (lf 1990891) (lf 1153029267752779812) (lf 1990891) (lf 1990891)) (lf 3359007)) (node (node (lf 10182981059645083369476) (lf 112161460944968) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 48933703852103) (lf 16845045816) (lf 48933703852103) (lf 48933703852103)) (node (lf 8389501005) (lf 1153051260133146692) (lf 8389501005) (lf 8389501005)) (lf 3318163)) (node (node (lf 10847144907794593103878) (lf 1116992771199598646) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1071971074081079438) (lf 138005219033176) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 139104664461493) (lf 14227767363)) (node (node (lf 12282405043) (lf 698139315498287116) (lf 12282405043) (lf 12282405043)) (node (lf 12691900407449987498068) (lf 1153030365385375752) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 2072827) (lf 139651063988320))))) (node (node (node (node (node (lf 90117) (lf 12214255646) (lf 90117) (lf 90117)) (node (lf 1482805) (lf 882790748511567884) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 1071931485487562760) (lf 761931) (lf 761931)) (lf 14020088513050675347548)) (node (node (lf 145140366778372) (lf 786496) (lf 145140366778372) (lf 145140366778372)) (node (lf 8389107757) (lf 85222218203158) (lf 8389107757) (lf 8389107757)) (node (lf 7315726437) (lf 8560226089090658467876) (lf 7315726437) (lf 7315726437)) (lf 3178789)) (node (node (lf 14295408773) (lf 139649252048968) (lf 14295408773) (lf 14295408773)) (node (lf 57729259986953) (lf 138004682096696) (lf 57729259986953) (lf 57729259986953)) (node (lf 130307900154029) (lf 9002947965552190685254) (lf 130307900154029) (lf 130307900154029)) (lf 3490145)) (node (node (lf 100616656707719) (lf 1144014369366540342) (lf 100616656707719) (lf 100616656707719)) (node (lf 5436448841) (lf 1130533264412213352) (lf 5436448841) (lf 5436448841)) (lf 9298276040563618382004) (lf 16912449603))) (node (node (node (lf 1409359877) (lf 16644374648) (lf 1409359877) (lf 1409359877)) (node (lf 65424767508519) (lf 738675560569667598) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056395) (lf 140746884317196) (lf 2056395) (lf 2056395)) (lf 9445881521099734106334)) (node (node (lf 1207006482449645572) (lf 136353669906516) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 4362592313) (lf 1130511269615927332) (lf 4362592313) (lf 4362592313)) (node (lf 15906676933) (lf 1153029267886997542) (lf 15906676933) (lf 15906676933)) (lf 3309873)) (node (node (lf 118209782145171) (lf 810742495758942252) (lf 118209782145171) (lf 118209782145171)) (node (lf 15772262603) (lf 1071964473856475204) (lf 15772262603) (lf 15772262603)) (node (lf 16040943791) (lf 140751447720016) (lf 16040943791) (lf 16040943791)) (lf 3178869)) (node (node (lf 127554691580068) (lf 1135024762163740736) (lf 127554691580068) (lf 127554691580068)) (node (lf 102762974726248130400632900) (lf 1099009161364930670) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 140204444672243) (lf 94568939257900))) (node (node (node (lf 11074183301) (lf 100067235512366) (lf 11074183301) (lf 11074183301)) (node (lf 1405189058262908980) (lf 140747891392526) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 6376054815) (lf 891794095985967124) (lf 6376054815) (lf 6376054815)) (lf 3285391)) (node (node (lf 1215997189164187654) (lf 1144009971319816222) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 55530505150469) (lf 137999849816102) (lf 55530505150469) (lf 55530505150469)) (node (lf 16040927463) (lf 140750776483896) (lf 16040927463) (lf 16040927463)) (lf 3178821)) (node (node (lf 1351843) (lf 819750794525327406) (lf 1351843) (lf 1351843)) (node (lf 121510062301381) (lf 1071965573368102982) (lf 121510062301381) (lf 121510062301381)) (lf 7986913395) (lf 3416479)) (node (node (lf 59926403915789) (lf 747682759421771784) (lf 59926403915789) (lf 59926403915789)) (node (lf 48934106488855) (lf 7305586267904576503816) (lf 48934106488855) (lf 48934106488855)) (lf 9150697582724241866934) (lf 98966985834548))) (node (node (node (lf 10134560903) (lf 12080382004) (lf 10134560903) (lf 10134560903)) (node (lf 1564843) (lf 1062934734143586324) (lf 1564843) (lf 1564843)) (node (lf 843811) (lf 9076861016248450646038) (lf 843811) (lf 843811)) (lf 3162383)) (node (node (lf 1712269) (lf 95668786692142) (lf 1712269) (lf 1712269)) (node (lf 12027664485213765386246) (lf 1130537658029604902) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1117020816129425576) (lf 1153030369411907652) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3424599)) (node (node (lf 99517413499013) (lf 7896161322331974303790) (lf 99517413499013) (lf 99517413499013)) (node (lf 16040730823) (lf 1130537660848177232) (lf 16040730823) (lf 16040730823)) (lf 136905641320661) (lf 12080144436)) (node (node (lf 1071952929991475342) (lf 1071941932593037320) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1108003719927611542) (lf 7674728314962298044424) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 141303956300021) (lf 136350381572168)))) (node (node (node (node (lf 548871) (lf 786462) (lf 548871) (lf 548871)) (node (lf 64325255864341) (lf 85221547114508) (lf 64325255864341) (lf 64325255864341)) (node (lf 1827037) (lf 9076861008551869251592) (lf 1827037) (lf 1827037)) (lf 141304224719069)) (node (node (lf 1122437) (lf 13690830920) (lf 1122437) (lf 1122437)) (node (lf 4362592311) (lf 1062934734277804054) (lf 4362592311) (lf 4362592311)) (node (lf 7852630117) (lf 9076734923155465437220) (lf 7852630117) (lf 7852630117)) (lf 3309861)) (node (node (lf 1237015) (lf 1135023665605214292) (lf 1237015) (lf 1237015)) (node (lf 57730333745221) (lf 17181139000) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104127393965) (lf 1062958370959065158) (lf 139104127393965) (lf 139104127393965)) (lf 3195235)) (node (node (lf 127005875364007) (lf 116553870278720) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839167571) (lf 1130537662458789992) (lf 5839167571) (lf 5839167571)) (lf 2023543) (lf 94569274826796))) (node (node (node (lf 2483134469) (lf 98967589650476) (lf 2483134469) (lf 2483134469)) (node (lf 93696104730989123407855638) (lf 891797947900542990) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321749) (lf 1153003977508569102) (lf 6510321749) (lf 6510321749)) (lf 9408965512754617893054)) (node (node (lf 11610988683) (lf 136353804124246) (lf 11610988683) (lf 11610988683)) (node (lf 565315) (lf 936838890701586468) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 1153035864956862502) (lf 15369543845) (lf 15369543845)) (lf 3424567)) (node (node (lf 1237129) (lf 9297969755648862617644) (lf 1237129) (lf 1237129)) (node (lf 1679437) (lf 1107993270875504708) (lf 1679437) (lf 1679437)) (node (lf 17114718383) (lf 1099008059235991640) (lf 17114718383) (lf 17114718383)) (lf 3162487)) (node (node (lf 127554691563656) (lf 1117010363385823304) (lf 127554691563656) (lf 127554691563656)) (node (lf 134705007206597) (lf 140754334629998) (lf 134705007206597) (lf 134705007206597)) (lf 140204444672215) (lf 918841537910636588))) (node (node (node (lf 1105927) (lf 116559910174766) (lf 1105927) (lf 1105927)) (node (lf 499763) (lf 1130493676355878932) (lf 499763) (lf 499763)) (node (lf 2089183) (lf 9076861015148939018260) (lf 2089183) (lf 2089183)) (lf 3449251)) (node (node (lf 1171591) (lf 783720904437121068) (lf 1171591) (lf 1171591)) (node (lf 97926681115941660810297348) (lf 1130512369261789222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 135247849783352) (lf 16577847527) (lf 16577847527)) (lf 3342661)) (node (node (lf 1351717) (lf 819750796135940142) (lf 1351717) (lf 1351717)) (node (lf 130306155323533) (lf 1130538759688732742) (lf 130306155323533) (lf 130306155323533)) (lf 2007157) (lf 3383707)) (node (node (lf 1062944631225090188) (lf 882790748243132424) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 65426780905495) (lf 7305649318299359805448) (lf 65426780905495) (lf 65426780905495)) (lf 66528440393817) (lf 100066497462326))) (node (node (node (lf 11208351879) (lf 12214337590) (lf 11208351879) (lf 11208351879)) (node (lf 1466523) (lf 140747891441684) (lf 1466523) (lf 1466523)) (node (lf 1925349) (lf 7674593222366639472676) (lf 1925349) (lf 1925349)) (lf 3277077)) (node (node (lf 1543675923) (lf 1116991674909655092) (lf 1543675923) (lf 1543675923)) (node (lf 15503909063) (lf 107762541953080) (lf 15503909063) (lf 15503909063)) (node (lf 136355080077480) (lf 9076734940747651481668) (lf 136355080077480) (lf 136355080077480)) (lf 3211609)) (node (node (lf 8412526040113757855906) (lf 954862083492184116) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 16040681671) (lf 127553751547992) (lf 16040681671) (lf 16040681671)) (lf 134706483601589) (lf 524323)) (node (node (lf 4362461229) (lf 1107970729612066824) (lf 4362461229) (lf 4362461229)) (node (lf 48934106603593) (lf 1153029265873731592) (lf 48934106603593) (lf 48934106603593)) (lf 1153058410315284712) (lf 112163273048140)))) (node (node (node (node (lf 1335429) (lf 11544100908) (lf 1335429) (lf 1335429)) (node (lf 846776247694688404) (lf 1071941932861472780) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1810587) (lf 1152999579327774732) (lf 1810587) (lf 1810587)) (lf 9445872513900345000124)) (node (node (lf 1138699) (lf 17046683720) (lf 1138699) (lf 1138699)) (node (lf 4228309023) (lf 1130537656955863062) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 9076861023945032040484) (lf 7852564517) (lf 7852564517)) (lf 3227943)) (node (node (lf 10256632915856606773254) (lf 1144050656069271672) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 48933703852041) (lf 936856485035114564) (lf 48933703852041) (lf 48933703852041)) (node (lf 1135037413930401964) (lf 9076861042636729712710) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3178857)) (node (node (lf 8486285992611741450374) (lf 139646433034304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309215443) (lf 1071986464089030764) (lf 16309215443) (lf 16309215443)) (lf 69826975260759) (lf 100066833752118))) (node (node (node (lf 4630814725) (lf 112161729380396) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974220161190) (lf 137998239465486) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 8389369933) (lf 1153029266276384782) (lf 8389369933) (lf 8389369933)) (lf 17249059064)) (node (node (lf 13758472325) (lf 17046683744) (lf 13758472325) (lf 13758472325)) (node (lf 1614019) (lf 1130531060825522212) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 1153051258119880742) (lf 7047274567) (lf 7047274567)) (lf 3309881)) (node (node (lf 1269907) (lf 963864884029161516) (lf 1269907) (lf 1269907)) (node (lf 59928820162573) (lf 936857584546742342) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449944145) (lf 140753863868504) (lf 7449944145) (lf 7449944145)) (lf 3309943)) (node (node (lf 11611234443) (lf 1135043453861691488) (lf 11611234443) (lf 11611234443)) (node (lf 1098999269653364932) (lf 140754334695542) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 136905775308983) (lf 107214061174830))) (node (node (node (lf 4764803079) (lf 138550143057966) (lf 4764803079) (lf 4764803079)) (node (lf 1007679) (lf 882790749048438804) (lf 1007679) (lf 1007679)) (node (lf 1585320401457315920) (lf 7305658333195195957270) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178761)) (node (node (lf 9597722761) (lf 918828893258481708) (lf 9597722761) (lf 9597722761)) (node (lf 1026937276964839618) (lf 137999850078246) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16577781927) (lf 140753461166136) (lf 16577781927) (lf 16577781927)) (lf 3260743)) (node (node (lf 10773348923200854310916) (lf 918829986595995694) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8707854109071898132676) (lf 138002668650576) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329169461) (lf 548894)) (node (node (lf 1433647) (lf 936833943771676680) (lf 1433647) (lf 1433647)) (node (lf 103367511432038389123694614) (lf 7305658325498614562824) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 66528440164409) (lf 107214598307894))) (node (node (node (lf 13356032135) (lf 12214599734) (lf 13356032135) (lf 13356032135)) (node (lf 2056347) (lf 1130494776001740822) (lf 2056347) (lf 2056347)) (node (lf 1925351) (lf 7305793448880598712356) (lf 1925351) (lf 1925351)) (lf 3277079)) (node (node (lf 7748434236364146507923) (lf 1116992774421282870) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 48933166964805) (lf 114359611818040) (lf 48933166964805) (lf 48933166964805)) (node (lf 9224444023324234301610) (lf 1107993268392230980) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3391835)) (node (node (lf 1368103) (lf 1135006070466150452) (lf 1368103) (lf 1368103)) (node (lf 16040845455) (lf 130852286480472) (lf 16040845455) (lf 16040845455)) (lf 136905641205941) (lf 1597512)) (node (node (lf 167130062766124) (lf 140746616168456) (lf 167130062766124) (lf 167130062766124)) (node (lf 53332287332425) (lf 8707754990291166740488) (lf 53332287332425) (lf 53332287332425)) (lf 140754200461544) (lf 117660831187030)))) (node (node (node (node (lf 1204363) (lf 1376320) (lf 1204363) (lf 1204363)) (node (lf 9002857884217955877012) (lf 1107970729880502284) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1826971) (lf 1153011673955860492) (lf 1826971) (lf 1826971)) (lf 14093884496544902398014)) (node (node (lf 7453250302387237781643) (lf 136353133035596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8523341855) (lf 747687708499165220) (lf 8523341855) (lf 8523341855)) (node (lf 16443580645) (lf 140748628885542) (lf 16443580645) (lf 16443580645)) (lf 3162411)) (node (node (lf 14429642899) (lf 783720897457799212) (lf 14429642899) (lf 14429642899)) (node (lf 99135754527527676485861384) (lf 1044942876092203076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8523735143) (lf 1044949469739286608) (lf 8523735143) (lf 8523735143)) (lf 3342697)) (node (node (lf 128104447402149) (lf 1117009263874179136) (lf 128104447402149) (lf 128104447402149)) (node (lf 64327403610181) (lf 1108015261108060268) (lf 64327403610181) (lf 64327403610181)) (lf 113039213253971786519593014) (lf 116561320149076))) (node (node (node (lf 13221568645) (lf 136350985551916) (lf 13221568645) (lf 13221568645)) (node (lf 35737953558581) (lf 1071941932995690510) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510338135) (lf 9076861011850404134926) (lf 6510338135) (lf 6510338135)) (lf 3195139)) (node (node (lf 1171471) (lf 94562832187422) (lf 1171471) (lf 1171471)) (node (lf 1613893) (lf 1130537657895387172) (lf 1613893) (lf 1613893)) (node (lf 7449927719) (lf 107758045659192) (lf 7449927719) (lf 7449927719)) (lf 3408193)) (node (node (lf 86441664369572064459407374) (lf 963864884029227052) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100344827939109294114897932) (lf 1044943975603830854) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 893033) (lf 9076897092324469669996) (lf 893033) (lf 893033)) (lf 3187075)) (node (node (lf 1417261) (lf 698139315229851656) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 1152999579059339272) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204310323383) (lf 918841538044854318))) (node (node (node (lf 2617434119) (lf 12080185396) (lf 2617434119) (lf 2617434119)) (node (lf 1548459) (lf 936833944576983060) (lf 1548459) (lf 1548459)) (node (lf 827459) (lf 1153030366324899862) (lf 827459) (lf 827459)) (lf 3293449)) (node (node (lf 14026924169) (lf 1135001675372658732) (lf 14026924169) (lf 14026924169)) (node (lf 1630279) (lf 1130533259983028262) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004680) (lf 8560181070686570725444) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3244363)) (node (node (lf 95119098552453) (lf 954858784151896110) (lf 95119098552453) (lf 95119098552453)) (node (lf 8707854107422429315212) (lf 1130533262801600592) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 112434528969722038816768052) (lf 11677319203)) (node (node (lf 61026049777679) (lf 1044920334828765192) (lf 61026049777679) (lf 61026049777679)) (node (lf 135804116066455) (lf 891787497708126216) (lf 135804116066455) (lf 135804116066455)) (lf 66527500640313) (lf 13087014976))) (node (node (node (lf 1188989884648439812) (lf 589888) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4362575917) (lf 891797948437413910) (lf 4362575917) (lf 4362575917)) (node (lf 1925315) (lf 7674737337554715590692) (lf 1925315) (lf 1925315)) (lf 3408159)) (node (node (lf 12147925139) (lf 116559507521608) (lf 12147925139) (lf 12147925139)) (node (lf 57729796874311) (lf 138004279394360) (lf 57729796874311) (lf 57729796874311)) (node (lf 8389500973) (lf 1153052359644790852) (lf 8389500973) (lf 8389500973)) (lf 3375457)) (node (node (lf 10847144912192639614982) (lf 1135007169977516086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1071978771065159822) (lf 17181139032) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 139104664330421) (lf 14362001475)) (node (node (lf 12148170899) (lf 738675560435449868) (lf 12148170899) (lf 12148170899)) (node (lf 12691900403601495457864) (lf 936823495189987336) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2089211) (lf 1376286))))) (node (node (node (node (node (lf 155653) (lf 524318) (lf 155653) (lf 155653)) (node (lf 64325255864371) (lf 891797947766325260) (lf 64325255864371) (lf 64325255864371)) (node (lf 1007709) (lf 1098953083654438920) (lf 1007709) (lf 1007709)) (lf 14020088513050675216444)) (node (node (lf 1122439) (lf 16643981376) (lf 1122439) (lf 1122439)) (node (lf 12685058221) (lf 137998776336406) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 8707800041680603316260) (lf 7852597349) (lf 7852597349)) (lf 3195173)) (node (node (lf 14295670933) (lf 954875282463555660) (lf 14295670933) (lf 14295670933)) (node (lf 48933703852101) (lf 134150821412920) (lf 48933703852101) (lf 48933703852101)) (node (lf 139104127590605) (lf 9076734941847163109446) (lf 139104127590605) (lf 139104127590605)) (lf 3514795)) (node (node (lf 127005875314855) (lf 9150548930943806783542) (lf 127005875314855) (lf 127005875314855)) (node (lf 6510223437) (lf 1071984265065775208) (lf 6510223437) (lf 6510223437)) (lf 9150688575524852891828) (lf 16913031292))) (node (node (node (lf 2483101701) (lf 16912810108) (lf 2483101701) (lf 2483101701)) (node (lf 65424767508503) (lf 747682759824424974) (lf 65424767508503) (lf 65424767508503)) (node (lf 1663131) (lf 9076861010750892507148) (lf 1663131) (lf 1663131)) (lf 9445881521099734106302)) (node (node (lf 9887797121270128132100) (lf 138552693194836) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 4362575929) (lf 891802896575283236) (lf 4362575929) (lf 4362575929)) (node (lf 15906676901) (lf 891803991590617126) (lf 15906676901) (lf 15906676901)) (lf 3391797)) (node (node (lf 963870385950048390) (lf 7822230229749414133804) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13758980235) (lf 1130534361507938372) (lf 13758980235) (lf 13758980235)) (node (lf 17114718439) (lf 9076861048134287851600) (lf 17114718439) (lf 17114718439)) (lf 3195253)) (node (node (lf 1044928033423917192) (lf 1135043453861691456) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 102762089264516544363790356) (lf 1108016360619688046) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 136905775538391) (lf 94568939323436))) (node (node (node (lf 13221666949) (lf 11677466670) (lf 13221666949) (lf 13221666949)) (node (lf 1405189058732695606) (lf 140754333843470) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 8523603999) (lf 1153030366190682132) (lf 8523603999) (lf 8523603999)) (lf 3293443)) (node (node (lf 11745222795) (lf 98962489376798) (lf 11745222795) (lf 11745222795)) (node (lf 97926681115943860034904130) (lf 882796796832153638) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 114355115524152) (lf 16577798375) (lf 16577798375)) (lf 3195205)) (node (node (lf 1368227) (lf 7527091332868290822190) (lf 1368227) (lf 1368227)) (node (lf 130306155323589) (lf 1130534361642156102) (lf 130306155323589) (lf 130306155323589)) (lf 16577896691) (lf 3506557)) (node (node (lf 130303739076749) (lf 1130494775062216712) (lf 130303739076749) (lf 130303739076749)) (node (lf 65426915254295) (lf 675614716802023432) (lf 65426915254295) (lf 65426915254295)) (lf 9372058511608756486326) (lf 107214464090164))) (node (node (node (lf 11208302727) (lf 136351522422836) (lf 11208302727) (lf 11208302727)) (node (lf 1564827) (lf 1071941933398343700) (lf 1564827) (lf 1564827)) (node (lf 942187) (lf 1153051257046138902) (lf 942187) (lf 942187)) (lf 3211535)) (node (node (lf 1712265) (lf 98967321313332) (lf 1712265) (lf 1712265)) (node (lf 12027736542807803314182) (lf 1130538757541249062) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 128108541542568) (lf 936856480538820676) (lf 128108541542568) (lf 128108541542568)) (lf 3490135)) (node (node (lf 125906229502117) (lf 819754094670823476) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027382927) (lf 1130538760359821392) (lf 14027382927) (lf 14027382927)) (lf 136905641320629) (lf 13087703092)) (node (node (lf 1071961176664260750) (lf 1130534357481406472) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553853078) (lf 882780299661443080) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 136905775554793) (lf 136352529055816)))) (node (node (node (node (lf 155659) (lf 16643981342) (lf 155659) (lf 155659)) (node (lf 64324987297813) (lf 1044920335097200652) (lf 64324987297813) (lf 64324987297813)) (node (lf 1810643) (lf 1153051256106614792) (lf 1810643) (lf 1810643)) (lf 139104664527069)) (node (node (lf 11342520453) (lf 14227767368) (lf 11342520453) (lf 11342520453)) (node (lf 4362592303) (lf 1130533258909286422) (lf 4362592303) (lf 4362592303)) (node (lf 7315693637) (lf 1153035864822644772) (lf 7315693637) (lf 7315693637)) (lf 3326245)) (node (node (lf 30238650327059) (lf 1135024765116842070) (lf 30238650327059) (lf 30238650327059)) (node (lf 48933166948361) (lf 17181925432) (lf 48933166948361) (lf 48933166948361)) (node (lf 1135037413930598604) (lf 1098987168514900038) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3309923)) (node (node (lf 127005338427527) (lf 117653516124224) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430150867) (lf 1108013062084804712) (lf 14430150867) (lf 14430150867)) (lf 69827109511255) (lf 107213927809068))) (node (node (node (lf 4630618117) (lf 100067101294636) (lf 4630618117) (lf 4630618117)) (node (lf 93696104730988573316399126) (lf 1130512367651176462) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 6510321741) (lf 7674584203072756809742) (lf 6510321741) (lf 6510321741)) (lf 141304359002361)) (node (node (lf 13758472331) (lf 138552827412566) (lf 13758472331) (lf 13758472331)) (node (lf 581699) (lf 1130517866685792292) (lf 581699) (lf 581699)) (node (lf 1892455) (lf 1107976775717814310) (lf 1892455) (lf 1892455)) (lf 3178809)) (node (node (lf 1220745) (lf 819749694476828716) (lf 1220745) (lf 1220745)) (node (lf 59928551710789) (lf 1130538759554515012) (lf 59928551710789) (lf 59928551710789)) (node (lf 1144045712696983726) (lf 1108015258624950360) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3211639)) (node (node (lf 1400875) (lf 1144050653250650184) (lf 1400875) (lf 1400875)) (node (lf 121510330671253) (lf 140753864188020) (lf 121510330671253) (lf 121510330671253)) (lf 140204444672183) (lf 107213927219244))) (node (node (node (lf 1006706695) (lf 117659421818926) (lf 1006706695) (lf 1006706695)) (node (lf 499739) (lf 747682760227078164) (lf 499739) (lf 499739)) (node (lf 12986944728738600517712) (lf 1153055654958497812) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3482023)) (node (node (lf 1433743) (lf 810742502201393196) (lf 1433743) (lf 1433743)) (node (lf 97926681115943859833552900) (lf 936839992360697894) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040911047) (lf 17180590136) (lf 16040911047) (lf 16040911047)) (lf 3162439)) (node (node (lf 55528894275589) (lf 9150404811357684154414) (lf 55528894275589) (lf 55528894275589)) (node (lf 130306960629957) (lf 140750777180230) (lf 130306960629957) (lf 130306960629957)) (lf 68727597867093) (lf 3408255)) (node (node (lf 1062952877763674252) (lf 1130511267736879112) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511432038939215151174) (lf 7674584199774221926408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 66528440393785) (lf 107214598111286))) (node (node (node (lf 13355835527) (lf 112162400469046) (lf 13355835527) (lf 13355835527)) (node (lf 2056371) (lf 140754333892628) (lf 2056371) (lf 2056371)) (node (lf 1990885) (lf 1153012775078117412) (lf 1990885) (lf 1990885)) (lf 3326229)) (node (node (lf 10134659219) (lf 100066832941110) (lf 10134659219) (lf 10134659219)) (node (lf 14430036103) (lf 138001863180344) (lf 14430036103) (lf 14430036103)) (node (lf 7449976939) (lf 1153035866970128452) (lf 7449976939) (lf 7449976939)) (lf 3277145)) (node (node (lf 8412490009117514285188) (lf 9150539922645040398388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16040681615) (lf 138004279394392) (lf 16040681615) (lf 16040681615)) (lf 139104933028069) (lf 548928)) (node (node (lf 385069) (lf 1130538755527983112) (lf 385069) (lf 385069)) (node (lf 66526426882133) (lf 7674737322161552801800) (lf 66526426882133) (lf 66526426882133)) (lf 140754200477940) (lf 963886881576763476)))) (node (node (node (node (lf 1597573) (lf 11678318638) (lf 1597573) (lf 1597573)) (node (lf 1098981675319574692) (lf 1130534357749841932) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1827027) (lf 1153002877862707212) (lf 1827027) (lf 1827027)) (lf 9445872513899808129212)) (node (node (lf 1006739467) (lf 116561923440716) (lf 1006739467) (lf 1006739467)) (node (lf 8523341879) (lf 1130538756467507222) (lf 8523341879) (lf 8523341879)) (node (lf 6778560549) (lf 1153051257985663012) (lf 6778560549) (lf 6778560549)) (lf 3260711)) (node (node (lf 10256777044238822162438) (lf 1144052855092527228) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57729796874249) (lf 1130517868833275972) (lf 57729796874249) (lf 57729796874249)) (node (lf 1135037413527748780) (lf 1153051260267364422) (lf 1135037413527748780) (lf 1135037413527748780)) (lf 3211625)) (node (node (lf 8486322021408760414342) (lf 954875276826345536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430134419) (lf 1130534364192292972) (lf 14430134419) (lf 14430134419)) (lf 69826975260727) (lf 13087604808))) (node (node (node (lf 9463472261) (lf 116559775957036) (lf 9463472261) (lf 9463472261)) (node (lf 1107989974220161174) (lf 1044920335231418382) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832804045) (lf 1153030365788028942) (lf 14832804045) (lf 14832804045)) (lf 17249042680)) (node (node (lf 13758734477) (lf 139654889193596) (lf 13758734477) (lf 13758734477)) (node (lf 1630403) (lf 1062939682415673380) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 1153052357631524902) (lf 7047274535) (lf 7047274535)) (lf 3391803)) (node (node (lf 1269899) (lf 94564442964012) (lf 1269899) (lf 1269899)) (node (lf 59928551661581) (lf 1130517868967493702) (lf 59928551661581) (lf 59928551661581)) (node (lf 909417) (lf 9076861061328427384936) (lf 909417) (lf 909417)) (lf 3342711)) (node (node (lf 15772000427) (lf 698134917183275016) (lf 15772000427) (lf 15772000427)) (node (lf 990909030104334484) (lf 7231754255613330292744) (lf 990909030104334484) (lf 990909030104334484)) (lf 140204310421719) (lf 95662343831587))) (node (node (node (lf 1543626759) (lf 139649654702126) (lf 1543626759) (lf 1543626759)) (node (lf 94905178124558540946620442) (lf 1130511268542185492) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1585320401323098192) (lf 82469278122006) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211529)) (node (node (lf 1171597) (lf 954857690277511212) (lf 1171597) (lf 1171597)) (node (lf 1026932878448541828) (lf 1044926383417786406) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15503777959) (lf 140753863868472) (lf 15503777959) (lf 15503777959)) (lf 3293511)) (node (node (lf 10773348927598900822020) (lf 954858784151830574) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8117504253868195217548) (lf 1044949473161969744) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 112434676557187077582389332) (lf 1376419)) (node (node (lf 3154436111) (lf 1130517864806744072) (lf 3154436111) (lf 3154436111)) (node (lf 135804116164807) (lf 747672310840082440) (lf 135804116164807) (lf 135804116164807)) (lf 66528306077785) (lf 1135014320695902262))) (node (node (node (lf 7305658333200028598407) (lf 136351656640566) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9224227824150015983770) (lf 137998776074262) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1990887) (lf 7674728330355460833316) (lf 1990887) (lf 1990887)) (lf 3293463)) (node (node (lf 1220629) (lf 11275075648) (lf 1220629) (lf 1220629)) (node (lf 57729259987013) (lf 138002668585016) (lf 57729259987013) (lf 57729259987013)) (node (lf 1941613) (lf 140750642413636) (lf 1941613) (lf 1941613)) (lf 3490139)) (node (node (lf 10846928735012479320070) (lf 1144013269855109172) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1071978771065159878) (lf 138004682096728) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 136905641074869) (lf 13690830915)) (node (node (lf 3691421747) (lf 140754333794312) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 9002902895471056437256) (lf 66526963769429) (lf 66526963769429)) (lf 1024123) (lf 1135024766928781398)))) (node (node (node (node (lf 7158066364012550996100) (lf 1376328) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1098981675319459988) (lf 140747891376140) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728715) (lf 1153012773467504652) (lf 1728715) (lf 1728715)) (lf 14093884496544365527102)) (node (node (lf 1155085) (lf 138552156323916) (lf 1155085) (lf 1155085)) (node (lf 12819292335) (lf 90170355810340) (lf 12819292335) (lf 12819292335)) (node (lf 15638241477) (lf 7305793449980110340134) (lf 15638241477) (lf 15638241477)) (lf 3195179)) (node (node (lf 12282159239) (lf 783720897994670124) (lf 12282159239) (lf 12282159239)) (node (lf 5167996939) (lf 1130531062973005892) (lf 5167996939) (lf 5167996939)) (node (lf 8523735087) (lf 1062963868517204048) (lf 8523735087) (lf 8523735087)) (lf 3285391)) (node (node (lf 128104447402121) (lf 1135023662652096576) (lf 128104447402121) (lf 128104447402121)) (node (lf 48933972254741) (lf 1130538762238869612) (lf 48933972254741) (lf 48933972254741)) (lf 113039213253971786519461942) (lf 117660831776854))) (node (node (node (lf 10000375941) (lf 138550008840236) (lf 10000375941) (lf 10000375941)) (node (lf 66524279136309) (lf 1130534357884059662) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523620447) (lf 7674584206371291693076) (lf 8523620447) (lf 8523620447)) (lf 3219847)) (node (node (lf 25840603750411) (lf 918828887084204062) (lf 25840603750411) (lf 25840603750411)) (node (lf 46734412161093) (lf 1107975678689460260) (lf 46734412161093) (lf 46734412161093)) (node (lf 7986798663) (lf 140750642249784) (lf 7986798663) (lf 7986798663)) (lf 3506497)) (node (node (lf 303139) (lf 7822230230848925761582) (lf 303139) (lf 303139)) (node (lf 114912724082885) (lf 1130531063107223622) (lf 114912724082885) (lf 114912724082885)) (node (lf 893009) (lf 1153055660864077932) (lf 893009) (lf 893009)) (lf 3219847)) (node (node (lf 3020201997) (lf 698140414741495816) (lf 3020201997) (lf 3020201997)) (node (lf 1098999269653250196) (lf 666607517547266056) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 140204310192311) (lf 954870335063883822))) (node (node (node (lf 4764917767) (lf 112162266251316) (lf 4764917767) (lf 4764917767)) (node (lf 1548443) (lf 137998642118676) (lf 1548443) (lf 1548443)) (node (lf 827427) (lf 936831191771381782) (lf 827427) (lf 827427)) (lf 3326217)) (node (node (lf 1712271) (lf 819750800967778350) (lf 1712271) (lf 1712271)) (node (lf 56630687899719) (lf 1071947981182058534) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835915945) (lf 8707755023276515573828) (lf 136904835915945) (lf 136904835915945)) (lf 3391821)) (node (node (lf 125905692598437) (lf 963865983540854830) (lf 125905692598437) (lf 125905692598437)) (node (lf 8707854109071898083468) (lf 1071971070926241872) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 112434676543674628493180980) (lf 11678277678)) (node (node (lf 131403384938639) (lf 1130531058946473992) (lf 131403384938639) (lf 131403384938639)) (node (lf 1108007568553951430) (lf 74772696727560) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 13872496543863466164312) (lf 138551552344128))) (node (node (node (lf 1188989884648439812) (lf 13690830912) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 8389140541) (lf 1130512368188047382) (lf 8389140541) (lf 8389140541)) (node (lf 1925283) (lf 891802892078989348) (lf 1925283) (lf 1925283)) (lf 3440927)) (node (node (lf 14295408787) (lf 117659019165768) (lf 14295408787) (lf 14295408787)) (node (lf 44535120453641) (lf 129752774836280) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 1153055658179723332) (lf 7315497005) (lf 7315497005)) (lf 3408225)) (node (node (lf 100617059377319) (lf 1144014369366474806) (lf 100617059377319) (lf 100617059377319)) (node (lf 1071978771065127054) (lf 17180876888) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 134705544077493) (lf 14362894422)) (node (node (lf 16308936883) (lf 747682759690207244) (lf 16308936883) (lf 16308936883)) (node (lf 12691900407449987498056) (lf 1153035862943596552) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 2056435) (lf 11543085086))))) (node (node (node (node (node (lf 90119) (lf 13690830878) (lf 90119) (lf 90119)) (node (lf 31339638464533) (lf 1130512367516958732) (lf 31339638464533) (lf 31339638464533)) (node (lf 680011) (lf 1107960283043397640) (lf 680011) (lf 680011)) (lf 14020088513050138345532)) (node (node (lf 11342520455) (lf 16912449600) (lf 11342520455) (lf 11342520455)) (node (lf 16980091061) (lf 1044920335768289302) (lf 16980091061) (lf 16980091061)) (node (lf 7047258181) (lf 8781587017975575740452) (lf 7047258181) (lf 7047258181)) (lf 3227941)) (node (node (lf 117110136283269) (lf 1135019267558703180) (lf 117110136283269) (lf 117110136283269)) (node (lf 57729796874309) (lf 138005084799032) (lf 57729796874309) (lf 57729796874309)) (node (lf 139104127590573) (lf 1153035867104346182) (lf 139104127590573) (lf 139104127590573)) (lf 3539297)) (node (node (lf 127004935774343) (lf 9371909859828724056118) (lf 127004935774343) (lf 127004935774343)) (node (lf 6510223433) (lf 1130534363923857512) (lf 6510223433) (lf 6510223433)) (lf 9298262528114529304756) (lf 17046683715))) (node (node (node (lf 4630585349) (lf 17047027838) (lf 4630585349) (lf 4630585349)) (node (lf 65424633159703) (lf 137998239203342) (lf 65424633159703) (lf 65424633159703)) (node (lf 9224371956932425629850) (lf 1153051256375050252) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445881521099733975230)) (node (node (lf 9887797121270128132100) (lf 139652204838996) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1441187619047702584) (lf 1130512369127571492) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16443547845) (lf 1153030367398641702) (lf 16443547845) (lf 16443547845)) (lf 3359031)) (node (node (lf 1237141) (lf 810742497369554988) (lf 1237141) (lf 1237141)) (node (lf 1925323) (lf 1098986071620747332) (lf 1925323) (lf 1925323)) (node (lf 140203773452463) (lf 1153052360450097232) (lf 140203773452463) (lf 140203773452463)) (lf 3277173)) (node (node (lf 1044928033423917192) (lf 1144052852273938496) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 134704470319301) (lf 1130538762373087342) (lf 134704470319301) (lf 134704470319301)) (lf 136905775538359) (lf 107213927022636))) (node (node (node (lf 13221798021) (lf 11677532206) (lf 13221798021) (lf 13221798021)) (node (lf 1405189058732695604) (lf 1130485979774369812) (lf 1405189058732695604) (lf 1405189058732695604)) (node (lf 1827031) (lf 1153035863748902932) (lf 1827031) (lf 1827031)) (lf 3350935)) (node (node (lf 1171595) (lf 4832362526) (lf 1171595) (lf 1171595)) (node (lf 97926090784102505085681668) (lf 1130511269750145062) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 140751447654456) (lf 15638257863) (lf 15638257863)) (lf 3227973)) (node (node (lf 1400995) (lf 7822239238048180518958) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 1098987171132375110) (lf 114912724033677) (lf 114912724033677)) (lf 16577880275) (lf 3539325)) (node (node (lf 846771849111306380) (lf 85221278416904) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 65426781003847) (lf 1153003977105915912) (lf 65426781003847) (lf 65426781003847)) (lf 2039929) (lf 1116991674574110772))) (node (node (node (lf 13355786375) (lf 138550545711156) (lf 13355786375) (lf 13355786375)) (node (lf 2056383) (lf 1130537656821645332) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 1153052356557783062) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3244303)) (node (node (lf 114358739894408) (lf 98967321378868) (lf 114358739894408) (lf 114358739894408)) (node (lf 98531217821732469624815622) (lf 140748629696550) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425576) (lf 8560226106682844512324) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3539287)) (node (node (lf 125905692565637) (lf 963869282075738164) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040845521) (lf 140751448268880) (lf 16040845521) (lf 16040845521)) (lf 139104664576213) (lf 12214255651)) (node (node (lf 1071961176664227982) (lf 1098963530357309448) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 9076798001593970114710) (lf 8560172030501967134728) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 141303956300009) (lf 139651063988296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16912449566) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93091568025198314593337380) (lf 1130531059214909452) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1810635) (lf 1153052355618258952) (lf 1810635) (lf 1810635)) (lf 9445872513900345131228)) (node (node (lf 11342520453) (lf 16643981384) (lf 11342520453) (lf 11342520453)) (node (lf 4362592287) (lf 1071941933532561430) (lf 4362592287) (lf 4362592287)) (node (lf 7315693605) (lf 1062939679261392932) (lf 7315693605) (lf 7315693605)) (lf 3162407)) (node (node (lf 47830836371475) (lf 138549740404832) (lf 47830836371475) (lf 47830836371475)) (node (lf 57729259970569) (lf 891820488761327684) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135037413930598572) (lf 1107994367903858758) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3342691)) (node (node (lf 6715398561535624495238) (lf 136347495497792) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16309199059) (lf 1130538761970434152) (lf 16309199059) (lf 16309199059)) (lf 69827109511223) (lf 95668787241006))) (node (node (node (lf 2483200005) (lf 11543248940) (lf 2483200005) (lf 2483200005)) (node (lf 135801968320663) (lf 936833944174329870) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 1153012773601722382) (lf 8389402717) (lf 8389402717)) (lf 141304291885304)) (node (node (lf 112711552835723) (lf 139652339056726) (lf 112711552835723) (lf 112711552835723)) (node (lf 614467) (lf 90170356072484) (lf 614467) (lf 614467)) (node (lf 7449944167) (lf 140748629147686) (lf 7449944167) (lf 7449944167)) (lf 3211577)) (node (node (lf 10067542152) (lf 819749695013699628) (lf 10067542152) (lf 10067542152)) (node (lf 59928820162629) (lf 140750642962500) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976913) (lf 140753326932056) (lf 7449976913) (lf 7449976913)) (lf 3252619)) (node (node (lf 90068884478223274941366282) (lf 1117009263874277460) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 134705007206549) (lf 140754334679156) (lf 134705007206549) (lf 134705007206549)) (lf 136905775440087) (lf 1135014320024813612))) (node (node (node (lf 1543577607) (lf 11677728814) (lf 1543577607) (lf 1543577607)) (node (lf 1007677) (lf 1130494775867523092) (lf 1007677) (lf 1007677)) (node (lf 1585320401457348696) (lf 7674584207470803320854) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3547567)) (node (node (lf 11745222795) (lf 94569274802220) (lf 11745222795) (lf 11745222795)) (node (lf 125908377247941) (lf 1130517866820010022) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 1108015258624950328) (lf 16040911015) (lf 16040911015)) (lf 3211591)) (node (node (lf 10773132750418740527108) (lf 9371765740242601426990) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 121509793800333) (lf 140754334302278) (lf 121509793800333) (lf 121509793800333)) (lf 68727597867061) (lf 3506559)) (node (node (lf 8707709974640019669132) (lf 891797947497889800) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 103366625961301253300994070) (lf 738665111585325064) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 66528440295513) (lf 918841538581725238))) (node (node (node (lf 11208417415) (lf 116560447045686) (lf 11208417415) (lf 11208417415)) (node (lf 1400987) (lf 738675561106538518) (lf 1400987) (lf 1400987)) (node (lf 1876163) (lf 936838887815708708) (lf 1876163) (lf 1876163)) (lf 3162391)) (node (node (lf 14161191059) (lf 100066833006646) (lf 14161191059) (lf 14161191059)) (node (lf 1035945575395639430) (lf 108862053597240) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16040960235) (lf 1044942872669519940) (lf 16040960235) (lf 16040960235)) (lf 3342681)) (node (node (lf 8412526037914533249156) (lf 963869282746941492) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 16040845511) (lf 129752774836312) (lf 16040845511) (lf 16040845511)) (lf 139104933028053) (lf 1597504)) (node (node (lf 532527) (lf 140746615382024) (lf 532527) (lf 532527)) (node (lf 53332287348809) (lf 891787498916200456) (lf 53332287348809) (lf 53332287348809)) (lf 136905708437736) (lf 116561319559252)))) (node (node (node (node (lf 1335431) (lf 12080971828) (lf 1335431) (lf 1335431)) (node (lf 1098981675319574676) (lf 1098963530625744908) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1827019) (lf 1153003977374351372) (lf 1827019) (lf 1827019)) (lf 9335178535360133824700)) (node (node (lf 5033287691) (lf 117661435084876) (lf 5033287691) (lf 5033287691)) (node (lf 4228243487) (lf 140747891458070) (lf 4228243487) (lf 4228243487)) (node (lf 107598678076773038304034852) (lf 1153052357497307172) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3309863)) (node (node (lf 10256777044239291965446) (lf 6641611587432091074604) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 57730333745161) (lf 107762542116932) (lf 57730333745161) (lf 57730333745161)) (node (lf 1957999) (lf 1153052359779008582) (lf 1957999) (lf 1957999)) (lf 3260777)) (node (node (lf 8486322024707295297670) (lf 1135019264605519936) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309182611) (lf 1099008061853302892) (lf 16309182611) (lf 16309182611)) (lf 69826975162455) (lf 112161460944931))) (node (node (node (lf 10000343173) (lf 117659287601196) (lf 10000343173) (lf 10000343173)) (node (lf 1107986125593821334) (lf 1130531059349127182) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16980353237) (lf 1153035863346249742) (lf 16980353237) (lf 16980353237)) (lf 3162371)) (node (node (lf 112711552835717) (lf 94569274638366) (lf 112711552835717) (lf 112711552835717)) (node (lf 1663171) (lf 1071946881670430756) (lf 1663171) (lf 1663171)) (node (lf 7986864231) (lf 891820483057057848) (lf 7986864231) (lf 7986864231)) (lf 3350935)) (node (node (lf 10551960982613777399830) (lf 1116987273641459756) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 100344827939109294114947140) (lf 108862053744710) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 909393) (lf 1153055660595642472) (lf 909393) (lf 909393)) (lf 3424633)) (node (node (lf 11745452171) (lf 1130480481410842632) (lf 11745452171) (lf 11745452171)) (node (lf 1098999269653364884) (lf 1152998479547695112) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 140204310421687) (lf 95668450951214))) (node (node (node (lf 2617368583) (lf 100067638165556) (lf 2617368583) (lf 2617368583)) (node (lf 1564861) (lf 891797948303196180) (lf 1564861) (lf 1564861)) (node (lf 843877) (lf 140747555143702) (lf 843877) (lf 843877)) (lf 3227913)) (node (node (lf 14026924173) (lf 963864889532268588) (lf 14026924173) (lf 14026924173)) (node (lf 1026937276495052932) (lf 1130531060959739942) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1908841) (lf 7674737355146901635140) (lf 1908841) (lf 1908841)) (lf 3342663)) (node (node (lf 88255274414894044026257412) (lf 963865983540789294) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707800064226900869260) (lf 1130531063778312272) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 112434676557187077582389300) (lf 11543273516)) (node (node (lf 7449468967) (lf 85221278679048) (lf 7449468967) (lf 7449468967)) (node (lf 118211661586583) (lf 1153012773199069192) (lf 118211661586583) (lf 118211661586583)) (lf 66528306077753) (lf 116561319460928))) (node (node (node (lf 1122313) (lf 138550679928886) (lf 1122313) (lf 1122313)) (node (lf 1548349) (lf 882790749182656534) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 882795692824231972) (lf 1892547) (lf 1892547)) (lf 3326231)) (node (node (lf 46732801122323) (lf 138549740404800) (lf 46732801122323) (lf 46732801122323)) (node (lf 40136939708425) (lf 10402594872) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389501035) (lf 9076861041537218084932) (lf 8389501035) (lf 8389501035)) (lf 3539291)) (node (node (lf 10847144912193109418018) (lf 963870381587300406) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 999913480043151502) (lf 138005084799064) (lf 999913480043151502) (lf 999913480043151502)) (lf 139104664461525) (lf 13691805772)) (node (node (lf 3691405331) (lf 698136016963354636) (lf 3691405331) (lf 3691405331)) (node (lf 66526963769417) (lf 9076689871766028861448) (lf 66526963769417) (lf 66526963769417)) (lf 1040507) (lf 138551552344160)))) (node (node (node (node (lf 1089541) (lf 13691584588) (lf 1089541) (lf 1089541)) (node (lf 1499191) (lf 140754333827084) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 140746884055052) (lf 2056403) (lf 2056403)) (lf 115457101795695841518534718)) (node (node (lf 42334217674757) (lf 139651667968076) (lf 42334217674757) (lf 42334217674757)) (node (lf 17114325175) (lf 137999715598372) (lf 17114325175) (lf 17114325175)) (node (lf 15638241445) (lf 7674728331454972461094) (lf 15638241445) (lf 15638241445)) (lf 3211569)) (node (node (lf 14429642887) (lf 7527055302971760164908) (lf 14429642887) (lf 14429642887)) (node (lf 12175328511995280900106) (lf 1062957274601717828) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 17114718443) (lf 1098992666073038928) (lf 17114718443) (lf 17114718443)) (lf 3457393)) (node (node (lf 128104447385737) (lf 1144030862041055296) (lf 128104447385737) (lf 128104447385737)) (node (lf 64327403610133) (lf 140753327317100) (lf 64327403610133) (lf 64327403610133)) (lf 113038991888536552793096246) (lf 783720904101576748))) (node (node (node (lf 11074117765) (lf 139649520484396) (lf 11074117765) (lf 11074117765)) (node (lf 66524816023607) (lf 1098963530759962638) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510338079) (lf 140747420925972) (lf 6510338079) (lf 6510338079)) (lf 3227907)) (node (node (lf 9961448981879698046982) (lf 95661806960670) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 55531042086981) (lf 140748495478820) (lf 55531042086981) (lf 55531042086981)) (node (lf 7986798631) (lf 936857579513495608) (lf 7986798631) (lf 7986798631)) (lf 3522881)) (node (node (lf 319523) (lf 810743596881182766) (lf 319523) (lf 319523)) (node (lf 130305886871749) (lf 1062958374113345606) (lf 130305886871749) (lf 130305886871749)) (node (lf 860241) (lf 1153056760375722092) (lf 860241) (lf 860241)) (lf 3375485)) (node (node (lf 7315234853) (lf 738675560167014408) (lf 7315234853) (lf 7315234853)) (node (lf 1761367) (lf 1153002877594271752) (lf 1761367) (lf 1761367)) (lf 9372063017957968363734) (lf 107214061436974))) (node (node (node (lf 4765048839) (lf 116560312827956) (lf 4765048839) (lf 4765048839)) (node (lf 2056381) (lf 1044920335634071572) (lf 2056381) (lf 2056381)) (node (lf 942183) (lf 1153035863883120662) (lf 942183) (lf 942183)) (lf 3195149)) (node (node (lf 1155209) (lf 95668786495534) (lf 1155209) (lf 1155209)) (node (lf 47833655336967) (lf 1130534359494672422) (lf 47833655336967) (lf 47833655336967)) (node (lf 136904835899561) (lf 9002902928456405270596) (lf 136904835899561) (lf 136904835899561)) (lf 3391829)) (node (node (lf 99517145063557) (lf 1116988373153153070) (lf 99517145063557) (lf 99517145063557)) (node (lf 14027415751) (lf 1130534362313244752) (lf 14027415751) (lf 14027415751)) (lf 112434676557187076642734132) (lf 11677491246)) (node (node (lf 855780147877691534) (lf 1062934733338279944) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 999917328870719638) (lf 140746615619592) (lf 999917328870719638) (lf 999917328870719638)) (lf 13872496543863466033208) (lf 116561319460936))) (node (node (node (lf 1188989884648439812) (lf 14227767360) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 4094074925) (lf 936833944711200790) (lf 4094074925) (lf 4094074925)) (node (lf 8929278100447367282850) (lf 1153030367264423972) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490079)) (node (node (lf 117110136283283) (lf 136350717116488) (lf 117110136283283) (lf 117110136283283)) (node (lf 57730333745223) (lf 138004547862584) (lf 57730333745223) (lf 57730333745223)) (node (lf 139104127639757) (lf 936857580050448454) (lf 139104127639757) (lf 139104127639757)) (lf 3440993)) (node (node (lf 96218610196615) (lf 963870381587365942) (lf 96218610196615) (lf 96218610196615)) (node (lf 1071978770662473870) (lf 17181925464) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 9298276040563618513108) (lf 786499)) (node (node (lf 12282388627) (lf 85221546852364) (lf 12282388627) (lf 12282388627)) (node (lf 778333) (lf 1044909887320686600) (lf 778333) (lf 778333)) (lf 2056427) (lf 11677319198))))))
set_option maxRecDepth 524288 in
private def p25950 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xebe1d7860b0afd398e73185be85c70b8c6414e65827e13040bd4e638c42395a6f6c13f04421a366f6808085c731ec640868d05c631ba730ce5f18f5170e0ea817885c7171c02982ad0ba617640408c8d1916322432e865b098a151435b86f90dae1a5c7308c6b0b8608bc1718c4e8b870ab42e18e0d077e321c25c82e69cc30ab409f84c102f60b9c10f83bf0b8537fe6408053191637fc72d468d98f632143468c6b1cbf014c0408e5d8cba394e35b86d71bf51a3663d80531902020432e86b70dae396c64584c9028a1a346168e53189e08bc0cb81dd1caf14c4643468d98f6014c64080810cba1adc36b8e5b19161bbc32a873d0d8a0ab403b80bb1cae313c073868d18ea009c165839d1c8d1a3611784c9028a0acc24e804105ae0b541cc8435015a0fec00e83bf01da03c41db85e50d19396e15684bd07820b9a72cc5e71919395e63d80531cab3204040865d0d6e1b5c729c2ad05c70f0c1714e518ca601fa727c6f90d2d393623c852c9c97136c724cdf91ba21c4a723c127187939160eb81789c87143c23c857e9c830aac248839b059538fe32e86b70dae37e271ec2ad05c50f9615a8dda87c70f8c20a83e49c7701140974e39887a0a446d94db7825a01cc26a82b505de322461e812b088e0efc01d8c8b189e31bc6db8c83093a0b5c71ac38d07c136de25885c901d6150c112859f0e6a1adc33b811500aa033461646ed99020ad403384d505de0efc0a284d70bb638d41fd86eb0dda1ba439e871d0e761c9438b866f0a6a321c1b88523185a04b461e8db7189e01540758115044a322c71b8c89090a082c2ad845f09b538de2a284a708fd38d604782b507320b5c2538c89073e38ce0968c3c9c630e741654d4985663522711c2271c4538be0128021183138b625e83cb05cd38ae70d80530e3201fc714c6f90cb508e6268806705dd08de11b82610471389e1c683b89c4b015404a800e9b8f04f46e34e23827e3882349c6930ccf1cbc3334e21896a016c0bd4e1f827e03ac110817b022a1a5470ec71d0ce508760af81070433087412c82189adb01cc6b64d75854235d2321c49d09c11626208840b053e189a2c1c5ad0c85145619083768a271624236858288d7145423585129c3712cc26d4e198752109a70bc29d04613856234846b0a59384e35b871a82a704f401581c302a538462a285849c1f051439cc4d3032d1aae39c86aa9c1b132c31085c09c1717042df822f07bd38261c785489c0f1cf43924e05828e06cc00e4e038c4214b2700cdf91bff377c0404de380a6378a6fec22302f537ee2608df9855a0b926fbc045076d1576156805f05cd055e24981570aba37d634487278e3a1c9a6f9c1f904e937c612e826f038d37be0a284cf08fd37b60bd8deb8d7e194a6f4c07d0d0b1a146f3c73d0ca91a8639786a09bcb1afc3894de3855a0b946f0c07d1bbf1b3439d86529bbb2c1c1038a669bb700ec16b4dd988fe17f42a384269baf011416b47418986138a39bc00f0d061cec31b46498e82192437e844e8c97192c39b4dd5885e180a6e9c2ab05910b8615682e09ba31cec3664dcf882610941aa4dcd844623ba6e5c13d02a5180e2fa86029b930aac24383070591371e1038489005e05526e2c4870616136a6e1c13f00b608840bc8dc184861a3c39d86ac880715ec309433b8e061c1435e43398672100c19d4dbf88560fcc2264dbd8bf210dc2b7861687a30f44371c6e30cf9185621c86149b770c9c2ff844b0a3e18a413184f29b7317e430986150a8a128423f463d801e18f431d4db7825606aa6dac5fb0b46189c20a85489b67114430e8db188aa1bea6d7c2a10c5536b624e82d29b57127c0cd84e49b53020c1fd8d830cb11ac624481528c870a7c31246398d5a1ac431c86430e561c5c6d3c59f08b2136a6d2c20104e9368e21a83589b430ad426382ee9b3f07e41194d9d9b161aba6cdc6430dda0fea315c5fb0c55366638e86b09b2f0acc16b4d958566050c023801c9b2710d42134669801200043344d91947a28ec2134d8f9b161c526c6c4ab008e0b52364c6f90d9119a607c866907f5362e39e86849b130efc1fd468d8a8a170a323c6470d19361e09a809a9b071c74376496d841625b26bdc3651b0519e66bd86789b0b145c0f246518cf2194437d84509b070d8c0f24d8189a606526bfc09b003935f60a281969af71d2c37d410381fa040c00e4d79836207926bbcd6b08a135d62fd844b0a5618a26b9c14509aa065a6b3c6c70cc31cbc330466b8e3a19aa49ac50b126919a66b386689ae317e430a4d6f8e7a1b126b6c4d503291b863a586e09ad7350c37e46e58e0a1b92371c64b0dc535a636486f90d15359e39e86ea8c4b17ec312400b8016000424382c909b63596362873d0e29358e2a782810c0913ae0d881e089d313a423484ea8e3f041c16883bc8c9b193438f4d6188aa1cfa6afc147029209d26aec1b10399356e2fc82890a16185a6acc285036205646ab834b03911a6e31c869b035d355e0ac8285038d1a963a186a49aab0adc15c84269aa70e2c1e84d5185a200726a7c1f91a9b06c414282749a97350c35d4d49894e0b5a6a3c6830d7f1cec347464f8c9e1afa384c6390e12119a6a2c38d076d350e3a187409a831ae43a4c74b0cf119fe3a787050cfd11563a5874888a704c421f828f026d0ffe22a83ff08a5) (q (ReplayFast.packedGroup 6 0x320c2638c6f1cda39ac0ce84e70936322464085d9059304b41644e6d92da320c04d8bcd19020c347364df786f6103c19082d51bee36b2305cc830c1625b2734c20b0b9a3a524b6c96d18f6320c04d8c8106022f346378e69099239cc6354e69813632041798c7519060c045e68c6f0b8e3a7c635805f09823a8c64583c10446020c34c86b70e6a167c2a18e689d4739646414ea18642109a74fc49d06fb0674272437986f2105c1be4e9789220e842ad4e95844637040414e9181863a1639d866292db31ec04d8c8118de25b46358301179a39ce74a84c100be0f0c72ace1f1c6525b6640809b19060c041798bcd1cd631d204dc09b1caa25b2736ce2718e93956039806d185a019c5e68071009631ac6378c4f1c2308847084e27898e190a708c13f03aa00046f5817492db25b404d4d7f81d60e7401880f88b8704fc2e1496d98f625b40328063009631ac2608c6f189e0ab474248ef878623ba4d4c499010125b65e68c7b009625b40378c6b024e30f40118e1091df0ab4477496d989e012c63d8e55179923be2608e9f077b088473242c9990231d461e839d18de322410c83b912d9026e1648bcd19060ef426382b505de026c0488c6f0242257c635888f11dd257e0a28d6c8137024404d84c7056a0bbc637895f18d6223c74b495f856a0bbc2238aa9028a064c6b6829d0b6608d41f0826903fe107404580df01b235fa3f1c693018518ee04185430b3e39cc34c41238b6608da04dcc6f098e0ad4177863b07b6322c64085d3013639b42738c75093632241cd89a90252389a04dc4c7056a0bbc1ed8c8b1902174c3f18aa9033a023463582231302048c06f80d9003a30b419481d5013606dc4af463b98de313c31d8c6b0442024474b463b98de131c15a82ef033a39ac2738c750936322464085d9073626a40968e26877b0b245e68c83025618ea1dcc3b9081a0ef26c4c05f1d2119ce02f8d89010518ee6278c7b0c7631ac6378221098201741568c8107860b9c369871d0ce6389608a80eb1c6518ee63d8c4f099206740a28195043e18ea338c5b307c518ee02e82ad025a037c06c8c81187a306461683c301d600a408a86710ce61cf438e863b0da6389423182e69d3f393c1734e9d9bf23a6e0618e998cce1b42742c22119020f0c74282e69d2f31ac06c8c2d03aa23bc46f8e17053a09a40ef4e958256313a735c4c9033a39aa749c73b0cdd117622e84571cff08840bd4733856639fa22dc45b08b2115c1e58e2d044a1b54399859e9d23396c72780829d1f0c841bd4083827e020a744ce891c5d223e1118221111e322a746cc3d1d1703ac08a4e89898e0ad45568aa9003e009c0118c75187a127416a82d7069e0d0417783a91ca53a1e15a849d00820b5416b834f003a0e442134e859cca393e72786d49d0712f46fc4e81856a126473fc04106a20b52729c447084d362672986988d1b12e46fc42c999060b2422e84571cfe322c6c48c6b18de0144111868c9ceb1a3c6ffc73b0ca600026c4ce751bfe31ec64080010cba1adc37784c90b8e12046c48e689bff37fc73fce591ce939f60298df89cf7168c23f4e7980a6396a73ac4810c1639d273bc4571bc539d663d805308ae3802739c6b70e691c2e39e870b08cd1cce37c87329ce305140ca4e6f8e761caa736c4c71cd712742734e5d9bce01ea72bc0531c23397403d45a1800a0452164cc83059238442d04d89856a0bbc6eb8d889c233204000865d0d6e1bbc72b85c7098e0ad424c82ef077e38441fd4e699912399e2f48c8c9baf0e646eb4e61990e0dc46164dfd827e0144041c4bf1bf9020627785108003020400080829caf131c72b45a18b42398463545a19906399c63d80531902020432e86b70dae396c2d04e67990613241648e57893213821d7c1bb0a210b8e2a286090afd0b266418c8505c60ebc6358c6f00a2131c15a80810cb61be434b82c91cae08841118c4f1916398e1ed82ee9caf04fc0bd84bf0b43396464542c98b42320472b82c9189e26041118c8b07b63682164cc8100a2020432a873d0d8a196c37c8e570ca61cec33786b30cba1adc37782210486080c16445a19902395c26385a09caf171c2ec8c891b53126c305488f87b6313a305c4c709c10ebe6378145190a320426382b5075e35b46b9860b111e137c17783bf1b52000400f8027010231d432e82d70d6e0e6437783fa9b5336a4708c399191a17a46448dd787360e7c63a8dd71879383615a82ee8c17320426382b5155a171c2e985d9191a322c644849b0a8a383423f81b9064e13ca1d7c4c7075e16862d0860b189d379e6f386c48c170ad409082ee8b43087c640804f0102195432e865b0ca61cf435b86f90e761b1437787350d6619bc122824304060b243058c8b078a0fec1fe8117085610fc1478e11191916762d0845f0b39384655585e91912150c2cf859d096e36ca305c4c7056a16cc17744f1804e3902164c04f190201dc7088c750556009c16582c909e20e641ce8335191630f460c83c5007a182c08a4e118216131c15a82ef077e04bc1fd8115008a0e64305c0e9021113c601382cb1c820e64644849b1c210ebe10f8c81028a131c15a85c70ba617646458c89045e126c2a28c4f08fe013c04086530e7619bc6458c890a8a126c64684c7155a2aa473183bf07aa0f6408a80eb187a0ebc21384f11cad) (ReplayFast.packedGroup 6 0x3a31bc637001d1916322800e8ddb18242508e428d1b016434646eb80be399211cc2b504711b361808e788d8b17f47044153891e054a359c05f1bf518562fc86148d330acc6d64677899236aa079c13301e515262fe85488c4717ec31146278bf6189a314c5fb0c51064e0a28192832305140c84171828605c20b7c14302dd05ae0a1816a82db050c0b6418f828a063a16cc2b305b113ce2ff84f28c2717e430946118bf21842307c5f90c1d05a60a181688c2f17e430b42d585660b52169c2b305a519d60378aaa8cdb112c336409b89a2026a1d5c0731ae50e9e1598d8c868f10e46ad42ef868e0b52122c26904c608ca0e8c30b1905024e08b812b012505ee25a813f179a05ea049cc4f0126091402e80551afe31ea0e5c1cb04b60742122cc81022e38cc556811715521b34122867709aa019415a82ef088e024c1858c75074e322434c8c6f0bb60efc6278e8b041619d437c86b304850e9e01d82b5094e0f9416a83ab074e3a8234cc6cd048a19dc26a811700ca0ad4177844701260c2c63a8c6f189e089464583d5022e00ec15a8aa901262ab429d8535190a321c251836b07ca364c16a4677822e313c635805b0d9a024c25a8c6f1902395415a8677022d09166408c4f0d9a0ad408b809318de176c1228c6b027e12d41108e210d321adc377871b1b8a136c63a848107ca0e641fd8677877e0f1411c8c8a848b1b3426a8c81189e31bc04985db022e019c15a82ef077e36043628c8b044a091435b86771c491b1626a811700ce0ad417783bf012631bc2d9895f1ae61bb463a8c8118de024c2ed8117191a178c644839b07f61bac39e86c50e7238ca6c0c117012632042ed8d6d812223fa6b2c09501851ce601887388e67128c3994d4f853a353a61ec6b70d311b3608b812d0d991ba619083588b3b132c2ce46cd98f6024c6378c810bb60bfc61e84b3055a045c6b28c4f07860b9c366873b0dd20fec1cc839f073a322463a84a70566376a6b2c12b022d320e0188dc51aca1ce2616c5d101062f366f284da955705141178d80922710741f3488f8dfa1b7e3a186de8e730aac2438e308cdf0ab46164663875a3862122c4b104890b2e15582ca8cb704fc0bd4639827e12d473f459d8c4216fa1fec06f028a08bc39c42e389420b8a172c4b31bf10a8e001807c848b1c6c39a8da6822f2f3464082e5077e198c63d8093062e135c5558c6f0356045c62783db19160a8c4af8c6b00a2223c04186990d6e0912151cc6f022e048462742458bb612c431c86ef0e6a0fec1fe85350856167208bc093062e013c64183bf0cc631ec0498317028a35b4000821f009e024c2ed83bf062e2aac32e865b0ca61adc37c873b0dde1cd4359866f07f60ff429a8245022e10ac151843f0b3a36cc64585b30b7a244a331c093062e0ab425980530cc60b9a6dbc4850baa386a6d4c02300fd033e067801c9aff14d4730496d9d22194a172cc81179a31bc04984d703560b9415a831711fa35fc6278071024e0bbc61e84d5004631ac028896c9aff0ad40498317078a013c64584d105de01cc641cc6b096a37b2616c3c305cd306609f8e4492db0ad4049807f0cb61be434b853512da321c26682ee92db024c039806d18d630b4395c4b50b850b961728c7a8e4b12cc72442e5979a014c049830309660ab433182e48e1f13bc304850c8d1f384c32e466d8a5636ba331c093060618ee6ff86cc85af1a6423386b70e1d0b26347873b032f194c03c409b856a01c47314093812631ac16b8c8b097e065c2e38c6f12da320c26382b50136019c177888f077e04fc64685e91912150c2cf87310e3a1a54164460b80b6387a273c435076d0b5e7518196859305ec0bb805703ae39820cbcc6f1902065c64485d91906026c305849d0591065e4b68da91905026e0498c6b18de25b415a809b19062f340288197002201c4627822109ce322c25f8c81078a0c340ca8e1f18ea322461e849d07620b5a273cc831cb239b20cbcbcd012631ac6378c8312da131c15a809b155a2aa417783bf111e111c0cb8c89032a322c1ed83d519020c3463a849d025e0fe602282d705aa0eb475041979906399c736419580a212fc2e6863a812731bc641896d098e0ad40a2807305de139c2e38093033a064c0ca85b31916065c6448543025a30f41058db7187a32246408c751d2e1ca409086b7189e19b46bf41979cce320a049cc8109ce171c4b68c83098e026c15a807305de0efc0a28c6f15562f34744830d18ea12747358c891bae39cc64585430e56145c1b8836b185a013403c86550cba196c329873d0d6e1be439d87250dde1cd4359866307f2024c06181d3032e087c2cf859d08ae10bc2aa409392da320c26382b500e60bbc2238145155a2aa40498095183116762ce8e39048937de21e8db28e5739cc6458bcd1cd6320c640809b061a31d424e84e70b8e25b426382b500e60bbc2238c6f0e56089462783d71bee320c4b68c6f09ce171c5e68e6b1ce61cac10f84c700e6051406681968e57322c64384b71912150c6418c8101360c3463a849d12da01cc26382b505de0efc2cf87350d6e19dc395838d07ae0b5c6278045009e3a32395cc8b190e12dc4b68c83098e0ad403982ef077e32242a1859f0e561cec356844707c2090c1058e469ce7320c72c84e69cd7320c73384e698333a1c60c44e792da))) (q (ReplayFast.packedGroup 6 0x5d439081129d9b01e432986bf0b85053e103814e9d6712ac7594e258926083403c868502a934fe7128d35187625b42678ccf1a7e19dc6494ecb833605ba746c18f1d1a302a69fc18f1816009402680790caa362c7538d3b1d6234fa764c6591b32090a763ce2900f13b1602184a9042205ba712cec51c4a344a762c18f18160c0c2598c3b009a38fc761c18f0002302a760c4891cd53afe255804705b13a5e0c78c0b05ee3a5c2724ebd824e08d275cc021009a01f2759c0471b2d38de1958dd292db25b471b4ead892a391a69cc49d1d6925b60c78c0b1d5a344c4b683011a5925b669c8ead1a2625b470f8cb092db3acc67b8d391d5a344c25c818f181625b45ce8b9b00d63ae46498ebb804a378a75cc0471c653ade0228c809d6b01041774eb39a723ab468984b9031e302c757c0271bc53ab64b68d3906ca3aba748c18f18160c4c6964e33833638ca60cc4bb183125b661d8ccf031e302c69c896d184a3ab400f8003004a009c6498cf7093e34b4748865300020c4c1778d249d23063c60581d9009a3a42756c18f181634e40268ead0caa194c6c586bf1d6632c426486771a7e324c7588ea71a753ace25d86f69d4f08247534eb1893617a42704eaf8a6e34924b6c18f181634e40ec804d004202544b68ead831e01e46054eab86563aa624a8dd29d4f124c0aa4ea585ee37e2635c49518d53a8e25c80211bc53a7e08282169d370c8c2794e9983f208d26cecd9d048536ce6d986529d2f127467b4e9580fa37ac0bc4e8d861a34b2744c6d51bf13a1e04a81db018539fe26a81929cf301346f0868c9ce70e04198835711a539b66d98cb09cd700ac0de8dca9cd300c410381549ccf36641234e65877e0ba2730c05b0442196a72cc2f500ba37ea6c7c03305ea05546c78e1a8e6f07e414e823486bb102c1f0418f86ba34d4712818e86bb1cdc0c7835d1926127c26384e49cab04146a24e4b823603ca39bc18f06ba324c0cf8e251a69063e1ae8c931a5a344c7308d3505fe037c0c781991c9632c20c7ce5906ba324c01c873702de0a140c747379a5a344c7308d3505fe0d7464984a91ca9063e72c8d5d039a34b46898e611a6a0bfc1ae8c930072063c6588e630e6d063e131826900ca063c0c9823508ee04647024e6383aa237a730cd1306ba324c6968e6105e60be467b8d2507120e9a730c73706ba324c0cf849f1a26037c61280951c1231d469c4e5986ba324c01c80e51a4a14fc69a819f093e05b272acd351a5a34ec2ea85ef11fd392e477873781b230ea1aec0d90e6e0d723c5c38d1ca51cde06f8c3b00aa04f40a58c25039600ac0de8095025a312c0758091199e081c3c587369c9300cc24a8e47040e1b2c32381549c8f0e741654e459b3a091a712c53f0a6a38946924e4383fe08d271bce371a6938e624a8dcb1ad20b2a71bc5351a7138ce264849f1ce2064c0b78d4f02d938c6255816e8e6f1cdc0a74e2d895605b2715c66f0786366e6cd86d29c4b0d8c69c4e21888e0f72478c237044223c21aec12b18c50d5e1ab840f06b9387e260805f03ae1b5a6ebc0311bad38660ee84cf1af91ce60ee8738822703ac089466f80ba19ba709c56108fd382e22786410df9382602c868d03b23a6a362c2010d8937fe20d842506ed37ee25984871c95359e2468095005a07040528d671ba5376e261849909c5375e1ce82c69b9317a43764db786420d4a31cc05b0c7116762a285e30b3936ce6e886b29b5b13bc37a4dab890e176c0bd4da781fe03ca6c6c4850bae136a554c02d1551360624882ca9aff196c72782e6990f321c0614d738076358e24e82d48d2707543494d5b81863a641744d498fc605d2646c3c30c15322e1108aac9913115c6e94c878cce18fa642c32106a9320e25186e899030ec46a44c7b80ce368263ac4c309c931be1928d86954f2a94553842698d70cc46e94c4f89321392395c0570e5530b625a8178979b13347064aad8d662aae72786ea95530cc46e448ef80b21cf236bc6d70d651d2e25182d48e87105420e83768e7b1acc26081d50dad1cee10f85c48d27030c34981788daf1b5c61e81788e73133c0c947318e6231f41788c768e630c1417c8c72801f19ac007472f89aa3832390c0bd0c790fe615983f88e3f134c705471d860638aa0abc13d02ad1c6e25a8c2c8e23014474a445b80ba116a386c05f11dd0bbe15982ee8e0b0bfc6db4703809a1caa0cac22303291be60288e688def01442e1445d80b6117237ac2b31c6d1bce1568e2c877b017c1de46b1827a1ac2201c5f908051bc621a871e827304c409c4151827a05420a7c13d029d055609e8154858b0aac16242c785560b1a166c2ab059904ee098813a826f04c409b4175827e05d2173c2ad05cd05e609f817882ef04fc0bb461f8bee187a30dc5f70c351b062fa8d628c0b17d430242e9855a0ba2303c5f50c0d18762fb861c85c7178c17146818d821a0234ec7050d391ade38287028cbb1adc32e46458df2191236ac6f90da9125e39084968db31c8436c46418e86190212ac74304a91b763a186dc8d6b1d2c35a46a78e961a9a36dc71d0e610c7e397831e835f1cf40d7465f8e7a197a31bc73b0c6d125e388849688cf1c3423344098dee102235ac6f108111a7637a84088c831bcc204431f8db60c7a12ac6b504a906be34e81ae801f1904007463f8c7e) (q (ReplayFast.packedGroup 6 0x3bd409981351d12007477d8b1f08e20b5477ec42508260e241ac4efb84ba09bc0e68ad902862ad450881bd084a104c15d8c0b06b61a0c3d486bf06622d6477d8363167d3bee260805f1df53a2612e826f039a3bd456c8a11084a104c15982b506b62c7c59f802d0982017c7448ab5037a12543d58dcb06621a0c5ac86bf1df7170c1b48a389d132b6415a8b3f09820acc58f802d08de05b47448b81033e277c17b8de29d132b6415a8b3f00be13041598b1f05ea3bdc74486970e5614fc51c80db16b13bde26b81a89deb04cc09a8145003a0acc15a846f1dea284458f8b3f005a3bdc55a816d0332066c4ef8b81061e3be62598de29def06f43d3c7a717020acc58f8495037a00b415a8b3f0f1a06744ef82f71df11e9e15a8b3f05662c7c17a87a69deb104c21282b306b63bdc0df87ab1dfa3bd4209842505660d6c0df87ab1dfa133c12e84f91df6287277ec1bf0566133c12e8413066a14ec58d84f9165e3bee3d78eb10c2d3be6029834e9def11bc1598ef703821eac19a8aa102da066c29d8b1a9def27ec0b6819b1deb14ec50647a1826604d43d0879f00393bce0df89fa880710dc14384029b370f046cd8e5a9de304140974eef85720ad41ef4eed828e05140ef4eeb836e0792774c5690af211fa773c43d0e9636c4227474b852a1d2a20bc41d082e0f82772c1391dc719e42274ee188aa1d2414d8ecf0272145c05d837e9227111c489837e9dbf060c11b4d3584b6095c0bf8d349dbb05fc0d041e78a56078e0f3826303c53b6e223811b07c13b662d5866c9da316f4768413b821602ec09d4ed7854218a276ac2ed0a293b4e4af83789da3048411a4ecf8536111430e4e4d88ea3932761c4330c0d361605d8d849d7f16b4313444d88560fd4226474b887a1d2a194c329018e361a75dc1891c2d3a5e148861a9d230a042a986049c7f02c471f4e8d8362033429582a103c939b626484e09ca3147430e4e3f8156007270cc159034138462518d969bbf162c08582369b3b04141db46ab82e608a233ec6ab0cf935fe26781909a77115430e4d358192077a692c1590429344e035801c99ef1d1435b844c999f02d40e64cb184d20722649c4310a9a1812640cd610c091a7634e874e98a7166430d474b8b1e186a372c6e50e9d1606022874a88f312842c084790a19312e085858b04692f0e0be81de82d7127c0b54bc198962f0c02f805d17812f0e6258bd300b62f0a625c04f00a2014c6294c2580a20c04260807f1bbe0b9a605c4951cd52e7624f896d807205b21fcc49d09c90dce75382091b390db624d8d3e831f013403c40fd9cd203be342800081db12741fc40a381de028c4b6818f18162e745cd837306da03b400f8025004e008c6498cf71896127c3318d9681db03b44b680a306e2344c0c78c0b06d2349417e80fd00f903b64b680a306e2344c0c78c0b06d2349417e80fd01de03b432a86531ade362c6e886b31bf232c422b819b1926333c73580251d4e372c0aa8c251a7606ec1038099189600f46408cf718c7374c19580b8987713040bc434f9bd239aa07ec96d0146063c07e8c0a81df028c4b6818f181603bc07ec053187503be051896d1876063c6058d35003e009c67b8023189600846128c63192603b4051896d031e2e745cd81a900d602641598143003a03bc07e8ebf069e0d041b984269a6b063c6058d35060612cc71f8d7e9b0301ac70c4d7f831e01fc6054c63831e302c69a8c631a260c0c2598eba991700946f48ec098c7028c1b8896c81db028c4b6837118c6063c60580ed192600944b680a30e7232c40288e511916344a69fc4c30bd2138a645cc8b18c7028c4b6818f18160dc468983031a6a25b42618e9681db028c4b6818f181603b41b88d13060634d4261849f09c903b64b680a301da30ee1b88d1281db063c60580ed1896008c4b680a30e72395c658474187423602076c96d0e82063c60580a30e7232c40288c3b01da322c3298c6300fd34b61df821f1afd322e4b680a30e7239b2631c027004233dc61280991b291d06051806900da344c0c78c0b0e8234d41818c3b92da028c39c8cb118c6322c667474192da028c39c8cb100da344c0348c630022127c0b78203199e0ef411086951b32090c2e387408e7301ac39c4113896a176c6e240a3999e028c0c78c0b1876013469f8cb1022638446314113824e044a051c0a31d1a33da390c09502ea0f5e05f810d0c79028e0518d2c875b194c35f870286d7197400040a3814630941d68d351a723494748836a875b063c605831706d73b0c69f8cb1031e302c61d86530d7e0dac3818d3486d7194c6e880a3184a044c0228d3f196225b45ce8b9b093a34e46928e910d66344c16a8d9706820dbc33140a38226011469f8cb11876063c60580a31a6a12d46408d3b090a34b418b85d51d721a3c26d40a3822634b40c78c0b06d6344c180849d18760254010804505aa0cac75c86550cbe028a1b5c49d0226011416a8321022612740228d97075a0b544b6809d06c60d62089cd3f1962063c6058c3b009a25b45ce8b9b1896008c66780790caa044c6b78c630e42115c26084b51a2634d40388d2d1d9a33dc24e8bcd06c60dbc1b583d7084e039c020834f05a93b36011830d1c8d1c8661d818f1816013469f8cb11896008c76641138ca63a4c35f8655027e398411080eb08c2) (ReplayFast.packedGroup 6 0x272c02289250656104c21086990ac60eda45ec193017a11c412e826f039a0ccc46d8363139e275c0e0801f13f21cf40a986870cc222f4535c095014927e6212841305760bcc1ad8938924b14ec4ed48db8a7a274a45ec36913710cce4da803b007200dc744853b141a0ccc2618eb114390cce4fc89fb14060974209826b0842285c10d83bb1179064e05e8193066628141b18f028667064c23883330602282a199c01f00a601f432a8d6f1b16236c4fd848f0665236e09981351b2a010c50189f9091a3b3450543339d12372c4fd4193817a11c40c9833311b6249429d836914692496029801f0a76249458d80471562054c495cec70d15249617b8d6691b7007c1b18b3b11b619541b4818f1455236e24184250266106c2098421026a35bc6c58153154e36545878335061e374a3d3cdeb1d711616760868b1c520dc40c78a2e86db0c541b88b3a81df03bc7604333832614f429d8b54832702f4238801f0326123c735868b1c520db446c848f1cd61a2c71486870cc2070400f8079000e013405283330b090db60c9848f1cd61a2c71480bd08e2007c1b1836d069e3ae4029836914550db61b6848f1cd61a2c714801f0f4e23660298078919b0da451447a784ba070413781cd168e052c12e841304d6108459b830d161e011410d8a57076e08341cf892486db123c735868b1c521a1c33081c1003e0db43b046a18d422ccc1898b368d430bf41808b5086db097413781cd06da01140e085628b0b28bc1b88b328ac70cac34c84c304ba190c75885751b7a1a84585820714d50db619a84c31d622cba0c9c1c108e2007c12e826f039a10940998413084204d40c9836d0ac63654021849f02be0d6c3d38833066a2bac562805100f2194c35f8083165615142f283b50b091e9e209842506b6097430b8833066a2bac5938a5304161a8627c892a8ac701dc0d0436d838202f412e826f039a0db42b1849b1a7e2afa2b1c4c3084a0974209861711b613e446983f906b50db605e847104ba09bc0e684250266104c09a8d950086127c0b5835b03820974135836c8327070405e847104ba09bc0e684250266104c13581351df6158c0c98d950086127c0b5835b06db085c4698d3f066a2cba0c9c4c30326074c7388739038209741358a230f4e2afc04a865706da3bf4350821511b207cc12088cc8ac702f426181c108e2007c00a84130842066c7858a231e0e025478286550cbe029419583351542011424e86430d3237bc2b183b69e170da429e80929e0f3bec05e84c3038211c400f8a23012a3c1432a865f014a0cd455086431dfa148c6be4f05803e063a77ec5c70382007c10f87a70caa196432f8d99014a0cd455080451492090c1058abf0bd22ae277dc6771539359e19a8d66917b0e841068924817b11c405e88bd0a62278c01d8b22917b097413781cd084a104c15d835b117a14c44f18039156d22f60df85311426278c19a808f11a51cf639e8047007626fa39ec9cb00722a8205ec26f04ca02f40f28471003e1cf445e848f0a6214f45098b5d06ca2d0c029834f06022dca779c36516b922f62988ab6817b11c412e826f039a1cf429880bc8f5310fc77247a7803e109420d8413084201e4029804f154e29bc090872e817b3a24212841314262adc05e87a713c600ec1ad87a916451e9e509801f02a61a1c34586610f4d1ea619a88d28f4f38a43d387a9142502f62478a13003e054c343868b0cc238a436480bd0076278c3d387a996ba0ccc3b047a7884a106c2098421031e01e46c8805306ca2d0a3b0c0a5000e01e205eca13003e1094209835b16460cd448f88bd1ba602f404789e2817b109420d841308420bdc18480a516862d7405e83651b211cf612e826f039a10940998413026a36541ad85311646284c19a81c110651a3e347800088e3097413781cd026604d439e87a702863bfc00e84710ec20704779476184de09945c987a903c22b640eb87608f53066c29a8b8088e3097413781cd0f4e04d40998413084a36541ad873d04ca1ea42388a1117262c7c1988b591df61e8406e81e49df7076477ac0dd147111c612e826f039a104c212813502661e9c6ca835b0e7a11c477a47a78e7a097413781cd0266099409a8efd1d121ea478281e503c2051400e82b30f4e037477d47a79d1228443d38ab49e0b3a2409981350f423bd42388b93156a075c56c81450f4e0072238c7a9066a04cc09a8f07003a11c416a8f049e0f0acc782c53116453bd65088ef38a62284a744ce891de62842744c1bd03822ad23d1c7a303b2075456e47a3884a106c2098421144a075c6c8473d84ba09bc0e684250266099420981351dea3a2478281df0f46050c6ca8eff003a0d6c15a8f0713fa27dc5018a0500ae1cf417a82f7141a067c4da4f0783823c2c3d047a384ca097413781cd1dea3c140ef8e89084a04cc20981351e0e07043d187a1003a0acc1ad8f0b8f520cd4784cac503aa28a2783c9fd13ee27ec0ea81bf0f411e8e132825d04de073477a8f0503be3a240e087a103de1e8a77fc133026a3bfa782ce8904ba09bc0e6842508260da41ac8369026604d478281c10f523bec159801d08e20b52782c3691e0714f45044f019bd601f277fc16d028611bc00e47ab851e0a9a3d4c133026a1ea43d5801c9df73bec199832f14053bee504833516253a2612e826f039a)))) (q (q (ReplayFast.packedGroup 6 0x34fa582c2f71acd18864ed8b050c42014c0268d3f96760dc451a4621894a02041958211163601f432a8d6f1ba6115c1b18de316750306003826f04ba071c3108d3f141a2c1409a81331b2a2c6c15580211b7a0d8c59d8053018201f40e9865306d23a146b28a349b7b2dac5c68d511acf0d8c59d4d5180a6378436640c18042014c03e86531d0a374432a8369146a378c71e86b3012a03042318ad50c7a0ff40878a869a7f02f412e826f038e129458281350266050c69f8773003934fe2618bb182b61392310c007017a13bc12e826f038e12945828135026636540a189b51396276c2618363139e275c310801d08fe010c0ad89bb09c60e742e38bb11386017c69f89d7139e366c4f54bb18b8e275c4e78e710e72169c4dc89eb00b2366a310c3630986129431089c30336138c5d88d3f8bce27c25d8c9d7139e106c2108bb08c4318844e74bb193d60f741e0879c8c4313044eb89c71b1227ac31089f0960b04d40998d9506c60b8c4e789cb0b0b0bcc4eb42e385c60bdc1868b3685c72c3c1808b16800f02f4137813304ba04d400382e30b0a28c46ca81c7042128c61b18a31061e0c0c3874a31939e0bd44e54585800e16144e9831113ad161609a8133000e1f946ca82e3062a0c0c5048e2f0126161459947e58fca0c3c18a8b128fcb274c18389ca85c7001c17183170fc903be29a8b22800f03bc00387e58a6a2dca381c535168503be0778a310fca2c1401081350266365405e84a509de1c0c387848706d20d8c51580951d7219546b7865f1ba60cac28881bb01411c0e0778a310fca1c0c582c1350266365450185351426009c58247e5946203bc29a87e513f6284c0128b0586c63be450248cd9406084625182108fcb03bc0038021119a1f945574a418a7e2822518c0070a7e2d42466cef909ae109420d841308422a9c645853500a201345a18ac9145606ac39c47e5991614d40268b7306e228c2381c0211df11a3e212841b06e903be07782e38a6a278a084c0951c1103be05e89f10212272c4da82e301dd17261b880e685c700b41b189cf096618844f584b309de121c1b482e31372172402c89e71bf2128430486cf0a1a35bc71b462189de132c31083690a5a26e40e9809500b23a72171c3691bf601644dc4109817a09bc099825d026a36540e3853513c613bc2518511068a03be29f89d2800f02f4137813304ba04d40848007136a272c2518d95038e26fc76085351b16278c38a84ef01de17544f389f10c12143a077c135026636544df84891c36359a003c0ef000e280c34785350a7e2c8c5898b2f05c6194c6e887030e1f0d8c587470389661b3438284af16562c9c1df859c85c73ae44664007817a09bc099825d026a36540e380070d1e04d40998d9513f6122429a8e1b0a7e284c50283631411001e2518007026a04cc6ca84a30a6a14fc55b809304230d140404007804206f47608c8b0a6a1a1c345800700a6198471480a5065614fc288821109de2d0a077c0bd04de04cc12e81350bb617542e78aeb1b2a071c17180ef16090b8e50d8abd191614d4029804d174a2d241b88a4081df04d40998d95056603bc1718a1d157e322c29a80511a7d03be09a81331b2a1c0c50e80ef157d1c0e30484a3056604cc09a850f08d611f46a84109817a04242ed89c7017a042400080270b9e175424386551ade0b2c29a83ed0e0612cc25a8027090e0b2c1cc8925056a374c1958bb10e1e2aa450b47038a6a009c24386551ade0b2c1cc87e50ca63744257853f0e0624923f2cba517520b8c5d14703899a13bc15a85350ca61afc32a8d6f090e2ec4381805102f2074c1b8852d1486188452044af80a60b9a108c21114122d7475c8371145d08461b1836514263ae451d4109890e04cc25784db03a21c5438c8d6f1b1638a400089b5137600b460582cb1c8226fc1cc89e70086084408444af895e12cc3f286551b7a00046b3c9cf0a7e359a3f2cd6f0fc936f600089e28fcb12d425984b1095e121c29f87e51762278c4e78d6786c6274a5d8c02709e2374c165832b073224943878ba306c62d82387c4a11a7e2e943878bb09a7f12842a282e317522b9c4fcc4ef1bdd24965a48b4d05c62d1a3f2c2b50fca273c5a48b4d09e2178c5a348db894611c2446c4b10b9e136a376c60904de0974376851302c7058c0e34471868a0b521adc05300fd0cd61ce890486670f0461241938ade0eda05ec47104ba09bc0e68425082602f4508819306b62c7c19989df00723a2419a8b3f111a28e406d8b5906620bc449c488d81ca223245ec2f316dd223605d8dfe8e7b106c1bb4335817a097413781cd08e2064c58f833313be00e47448413084a0d6c508833506c62d641988939060a2dba19ac0bd08e20ccc4ef8039156a097413781cd03262c7c5088c0b0d0e198400f8e89006e298c5c9833504ca104c210873d16b20d946bd8a3903b229ac1da82bd12411cf60478e72866b38e41ce8b6e866702f42388193163e007c5088333156a010c58f83350d330c345b7433594c62c7c209842116de0ed41ce888c8667302c3458e290002063c17b83090665064e00f8047007601147448ab513be298c0c9833516dd158e0278078866b00040c7830106260cce51c8b3f06ca2d620c9c6551b16053c57e40bd88e2022c12e826f039a11c405e81930666070445e83350e7a) (q (ReplayFast.packedGroup 6 0x27f2310c6210cae0974137814b038e20c232bc049000e03042e480bd084a09bc12e841b0826108432b81c7154e014c01084991d4601f455b865309de26a46e8893c8caf008402480bd000e03042e484250266104c09a8d9506aa195c58788f903362b24577805100fa19543298d6f0d7e374c163808309220e6449246578042014c6f08049000e03042e48053026a04cc6ca80210cae19dc3598df919122b1232bc0531cb9188600086531ba21afc0de81bb009202f400380c10b92126431086571d46246455b84ef135224f62878dcf122e1acc54d49178566130c12e841304d610846f7891709c124660dd84250266106c20981351b2a0d54376c9a906e9195e0de81bb084a04cc2098135154a36541aa89a916863064564819b103d18860248007018217242128133082604d4029805115922a946ca819b06aa23e22e4ca0d13b62d5459d85c905fa10940998413026a18845588d9506aa222a310c05305fa008408345c980a60bf40108133026a0cc458d8d951562041e73b834e8183012400380c116aa041c29b8b84820f01242e440c1856a030402480bd04de097413584210932041c2778def07f2066c0e385110a1e373c713872f0b4a12e62b0854887f3126415a84ef1bde1354212841304d610844af83f91bb6169c1aa85490ac21432083c4b90092041c19a89d713a60c144e54335866a2c5c1848b50866b0c341898b12820f01240838b670a6e2ea2083c657084a012420984b906aa04d409982b50182051400e801f017a108419a8a031416000432a8d6f1c82285c2f486090dda11e408383b4866b195c25c80bd093204d409982b50182051400e801f09aa012419a8b1316a2000432a8d6f1b1639046058b61012617a40cd84e2866b195c25c813502660ad40608145003a0cd429b8b22866b0cd4198801f0a6e000432a8d6f18d6375c55b804314c912e609a8133056a03040a2801d0092109420d804506f612e404d812e89731cbc20d842107c2033409083aa866b14dc5b940c1809218844e989b5018202f424c82b5084a04cc2098421026a246427784b90286365400e83551396010c28883311376056c4eb83b5066912e605e80c1123213bc0248499084a09bc12e8413038e12e41aa85109233188432bc04913a614dc4f146218092030426380bd09320ad4212826f0266097420981350c4227f402889190cae0d540b58a0300fa19543298d6f0d7e306450984ef0a2214340e38a0b0286390400e847f142e056c2b08dda923f01f46f58c18923318840248a090612195c50146218c420ad406084c70cae0084024842508260d5448c891f12522b341848ac4925301441648c18923f2d741848b22923302f424c826f0266097409a84ef0a2213940e3815b02860072310c0490182131c05e8499056a1094137813304ba104c1358421026a195c1aa862109de144428681c70286007423f815b1bb6245e2b085490bce184a310c021056a04cc09a891702860074021862100a201f432a86531ade1afc60c8b5d164629941988dd716e5245e0108917159a2b1454d8c0b1ad231aa48bc02100a201f432a86531b161afc60c8ab718162c8a32bc0c1026604d46ca84b88c432b3429b8adc8973131c0d083f8818301240038b550a6e17245c24049800e01244ed84b901820d945068a35012a2e140ec804d0042030c3338657031d12e6003804913b6283401080c1170a2cec25c8b6b0602378a024c0dd0182109420d8049098e0dfa024c0dd04de030412e8049038e02f424c862102ad1ece4fe8add159204245124621828604cc09a82b5176200720c9ca03140a282c2788e5b142e179450d416b8042009c5014157884a106c1bf4049871202f4235841304ba055c309813502661264288847b08fa00742398193018209bc132826b08420124310804302d6057c0f083bb09c2179c06e82330f461ecc42281f1123e246448b892104760af457547b3923a07c44a84643968e2e8c3468a3e809309740ab80bd032604d409984990a2211ec23e801d08d6104c3098473018209bc13284e509c206842f380dd03ca01222c2c4b91bc516064ff8aef15d62a740298495069d0b4e50d8b2b18162af2024c26504d618846be8ebd0091055e05e846b0c1204d409984990a2211ec23e801d003e11cc0c980c104de099413584e10bca055c310804901ba079475e8d7c82af02f40c98157018203742c08ba515ba28ec25f82d28b032b9c25d8a4305a7013437b82d30d2e02547148a0b14060c3403e42d3809a1a4a0c9c499082610841a2858105a6144423584730326190a0abc0c1017a26d40ab838908d5055e4e589e3093209bc13281570c42078424c86211386075c4f88609138e050c4e584130842279c0b585850086057c4dd83bb0742082c49e4585826604d400e87a103e21eca0b5c25d04d605ac2c28efe8c43097413584c90336138c0b58eff0ae21616021821682af26fc2c281bd0c0200b412e826b138e27c4304862113ce08541048157057a248a310c9c7137e0974135860913ce08542a1820913d6179c49485d913ad161624a8e6b092a06f401686870d1619843648a6b1ba626e41b28585139d03060608b050c4134fe012802113f52c1605e849907120202310c0bd018208440038a0d13b62c6c01086211562302c24a868b1c522c141a78eb900a6) (ReplayFast.packedGroup 6 0xe0404e80bd00a205cc03680690a891eee56c806b000d1e261ed8a39013a1e221edc3db13be02ec1c08425013a106c1bb806701790f6e05d8381084a027420d83db000e196e039837687b702741ed8381084a104c1ac831506122e0458f849d05aa004405e43db812a013456c83db1516008475c865303aa11821edcad9009a1e9475c86531ba21acc59f87bb0d7e196c10f83da8f7712fc04d8b9a8f4b0c4c5b743db8ca6374402681330d662cfc038812507b6028c0418afc88c304fc74286bf02f205d405f8461021a18da3d0c44502711e2603080bc86db0bf41b646d19c5a2ad2367cb5d18322b32349cb43151e2b741fc8b728d1f3504153466780e639fa2a2cad915162cfc57e8b5909820bf46f6445b800e116c4dc8069137a01ac4e1806d139e271c1de86970daa130402582e90786275a007c00f01f1116e22d89cf000e01cc4e18071136a025402589c703aa26f41108d4888b7275c16d80bb084a106c1bb80070d1e270c03789bd0786106c21082db07be26d4137825d0cce074c0ec89e308b607344ef81c103de24ca22dc00700de26d4137825d0d26116c4ed819b038e26fc0de878888b713bc03789bd0786012c00c82ff096638f436786d51b161c647608705137e279c2528def138e15142ed89eb08b6136a349c4cf09de14b403789bd0786012c00c826b084235fc10f86931c7a1b3c3698d8b1c3a3a2c4dd86d113b63b044df84a51d8a37bc2db85488da313bc132826b0932376c6f785a704691a4e17f87a48ccf001c34789c300de26f41e1841b08420b6c1ef89b5012a012c349817f031a1e8406186670da20ba425987a5989e276a3d0c3c3136a09bc12e81cd13be070446b47898422272c17989bd0786106c21082db07be24ea349c41b08420b6c003806f07be26f41e1884c8d1f001c26089b5012a012c349447186021c321fcc3c31849041e02b86928183128c01d8470811b0e7447d4007800e039400380bd020e1a3c04680c116aa06741fc40c1800e041c0a289ff011a2c4c09981350f42030401c801d056a2ccc17a879481830234083868f0f42001c0a289ff162602f4277842508260d54137825d0842071c3c480c111a600dc46882bd0a22235425083ba8f43001c083814513fe02f434784ef084a104c1aa826f0266097409a8199038e023c00e846f0a2102360038107028a27fc09981350f421e940ce8199011a14fc58d8ab116760cc401681bd092a372c1788d691ba51e9629f80bd020e10942098007028a27fc1aa868f07f21ce43d0826f0266097409a8b1b066237fc15a801d0072071c55881bd12720c145b543f98e72109420d83f88f43041c34780bd084a106c3d087390a7e28341fcc3f906ed1e860038107033a1eea3c7c53514251a3e00381070d1e109420d8375028a04cc09a808d856a023400e468f820e09bc132868f1cfe03340f24789941206f4049475d8f42280a376c1210b6608d2083c6ed020d1726212841b0826108450281bd154d041e12e826f0f12071c2e48007017a09940ef878f020e1e8c3ae8917037a24f4760868b0d921e945548f088f4b128c01d82d513fe128c49a87a4927b28d40ea8ad4926b13bc28781ef070e24d248bca9b03aa288a3aec4ef084a097420d8413093226a42618dcf0a1e14b41bb83e5127a389a083c26504de077c3ae81068c432a6c3958ab0820f17243c7826504de077c083825d0f12071c00380bd084a04cc209813513fe0d5448b8621003a27dc50b81bd15420c1c5584a17811a232a4fbc425083627da4ffc133026a0acc01d801c922f1724132826f03be041c00384250266104c09a83550c42245c00e49f793520dea48bc08d11bd1e3e137810704ba1e240e385c9000e02f421281330836104c09a8a05056a0dec3c7801d00760d5448b478f800e099413781df13fa27dc0ea80910f1d24f62b789258c5a184a48bc9a90f7714fc50647a1837a2a823c6c42505b61cf23c4c007084a04cc20d8135028600e400e82b506ee1bb606c80068c430ad40038a05161e0cc406c82b5159209bc13281df145607543dd45c9800e04cc09a810716660ad42e48143007200722e4cacd1412001c137825d04ca071c04981bd01b2077c51781d5119602343d0410785b6001c212841b01b20dda060c133026a1e243c6801c80930b6c3474007809218844e980c11666014c48b8a09000e1724212841b06ea0ddc3768e57159a249408380928ddb012406086210d42274a310c0bd000e012406085c9084a09bc099825d083604d4310832b0dda245c1ba83771352071c6ca82e3124a24f41988b0f1cae2b1249eca051cae27f248bc133026a34fc6ca816a8ddb18841958007009203042e480bd084a09bc099825d083604d44da8331139636540e386ec8c4302f400380490182172424c84250266106c20981350c4226d44e78917137e36541aa89cb005a0bc434784ef0a1a0ddc4f8860913ce12446e986c31ba21acc4e1892583361ce248bc0c10092109420d837504ba09bc0a581c7017a001c02480c10b92126427784c31352143c6e789170caf06842724621809203043508049000e03042e48621140a014c09981350cae27ec6ca816b1406246603e86551ade39dc6e9465780a602f424c826f04ba052c01281c700fa19543298d6f1ba23aa45018537142613bc28789170d66))) (q (ReplayFast.packedGroup 6 0x2fc01a83f90212069410880210f1d0846003804b00fa194c35f8c2d03ae001c03580690d250696003804b141a2b545c28021123d042610881090da22cea084c303021102fe0378369000e01bc03583f9017e069459d8a0d15aa0db60108e56834b0fe403780bf1cea0fe403780bf034a12cc6f18021148106961fc806f017e069401a800700d201ac5648a7b1c462d24265815716990696003806b0096074c0d28b3b159239d461641a5800e012c0d28a0d15aa00842608e94834b001c025853f14122b340108f01185902fe1b68b5506062cca037c3f9000e012c00c8035017e12940378b3b1456281404a81091d72194c35f8e850e562b2406181d303b22d0c27784cf1bde13bc212841b1c9a0ddc0d282e7871214320d2c4ef002e006412e8413030f04f40ab8db8827b106c132826b08421524304862682130c54599830f08c22c3a037c007009601bc25983031c0101d62438dd280df001c0258a0d146a0084368807d0ca61afc03a8a8700de2b5426086f680eb00d451a8a0d000e1b440848b8509de012c010807d0ca6374405f84a507f2005c00c807704ba104c08586f300ea2e34267813d03a6055c6dc84ef084a106c286838906ed055e2778e02827b1b44025802100fa194c7428d64817f0fe4003804b006a09bc1328df11a7e084403e86550ca6362c6e88187055a055c0e981df03120794037817f017e2ac45068a35150e04f41a781bd012a18f422b88b7021e0b9a05fc2ad000e012c69f807d0ca63a146e88df109660b9c0d28a2313f629bc04a80bf021e04443c88636834b001c02584b3006a322c29f8eaf119a28220c3cb3b0b921ac4552415782ae34fc01a83f904223be40038077034a061c037804b1a7e00d41fc821100fa194c6e886551b16005c5588a0d146a2a1c605834f02121bcc58d8493170a2e346d68b88842337c43688b3b062a0c3c5998b0f04221c0a368c30306022daa0abc3f90da2055a346ca230d1a2ada368c3f91bfe00d46f882110da2232c2e4875d05ee237a368cdf103de1a660f688ce87f3001c039807703520fe232dcad50a6a2b722cece290ac511f66bb860688c735ac3034461868a0e9a1fcc00700da01cc03b83f90f4601b41b180e687f30994003806d04de01cc0ef8814832309bc132806b03ca06420b6c03f02d90f6e1598aaf062e051421281330836104c2108135008a1eec00e8aa700de12cc53783c30cde1b4c6c18e1107320ec41fd85d5157105b625281c502d90bbe06f8085000d02f6099813508f611f400e40878ba6366a01ac0bd07f200d451c806d00c2118a01ac3f9017a00d4545806300e2118a01ac3db163e02f4008803516b2118404389df004a008455a8a1109560bba043c46107b62c7c05e8011006a2d64137825d010e038450881cd00561b42230c65b0b3a2b641ed8b1f017a012c008803516b2021c4ef86991422065e04a81d508c2065a34ccd3905de12ac0d2465b8176167456c83db163e02f4008803516b209bc12e826503be075407181cd1c5a3a24465459d87f202f4039806508c72cfc4ef830116dd0fe61ed8b1f017a004401a8b5904de09741fc89df0b3a01ac039806f14722cfc54580e3039a28440108eb9012a19543298dd10cb605fc23188c1117607ac463465b91a238b47444463855a012c32d863d08c6378a32dc10f1c79167601a8b591dea2b641fc89df017a16745458071167e130401a8b5901c628443d386f68b3b2b641fc89df017a012c01a8b5901c628440ea80211d720254230865287f300d40728b5887b702f41fc806513be009c0398b3f07b6012c008826f04ba04d403e86551ade362c2ce84570966374c5c0832b0cee2ad40e48dcb01723a222cec0bd07f201cc59f83db00ca3abc4ef43f987b602f42ce89df004e196c56c89df167e0fe45b7465b95b216744ef802707b602f4025803516b201b40388a391516075403e865301c6118404a8a1087f3012c26083f9151601a451c8f010ded167656c83db017a09bc20d82650842018403380631472077c59f8a8b16de0f7c0ea83c312b90f6e1ed869913bd15160ea8221031e37ac0ba43db817a019c45e8b3e817b02f401a80e316b100d601a83db01be284201ac5451472277c026865b156a00943d2807d0caa194c57e8d8b1ba23a9c5cb8035167e378c3468e3d097a2e4c1df8b9b0b3a2e7a01ac65b13be151451c87a507b62844137803500820acc13287bb15b2077c0d08e628f7704cc09a814500e6007201ac65b156a2c7c24a80330702104c21283530a8a28e41ed8a11026a00d44ef8309009a01f43c48655037635bc05c803d14c63b345b7403584de097409a8035039202e23c4c49500661cf66f48dca8cb70f6c5088133026a050c01f865b15b21e243dd8d95003a2c7c15a8b3f0e7a034c4ef80271cad1cf61ed8a11026a00fc1c0842502661eec0a1801d056a1cf23ddc7bb0702109420d837700c2277c32d8ad90f762cfc3c48e5e8f7701c403687890cb62a2c51c8ad904de099413581df15fa08c40ea822112851e263c487a513bd1e263c48067167e0be45b7478987b6284401f8143026604d46ca801d056a2c7c1788b3e8cb70e04212841b0f1201ac32d478987b6284401f814307021094099841b026a007415a83770a8b0f6c06a8a1087b702741ed8a390f761e244ef83db1472) (q (ReplayFast.packedGroup 6 0x1e8c0b581c501720cac0d2802700fa19543298d6f0d7e0b1c6e981930732115c6e4817915cd069653b8ac516462bac25d8dec8327009c6e98457092205e457040fd802e131c15a849909de14b423f80fd09c105ae0b5853716261b3c0138f0082d704d455b8b23004a1e2403e81bb0caa02e46b78eaa817f01040248007017e05aa040c081000d05ae0258019166628243dd807100da00845668a7f145e151457940bf800e01dc05f806d01cd02fe003804900de00d4040853716850126020806f006a0b6c02980490042055c0b580071412282c00086531ba2396c50d84c50a6e284c05f8a1c82d700d4020804902ae0b6c077c425083603ba0abc025004e04d446d816b15420d2c0d2414f833605b2024c04905b6109420d80e301dd042604a83d68093001c16d806f006a0204024803500de0b6c003808100a601f432986bf0082126446d8109029e1324029807d0ca6374433b868d0caa362c6b782db09c2160475386430bca064c1698c0b1aa22c5a0a7c2db0f661e8c61d4109800e01ac72b814e8103005c00c849904de099427784c308fe139427080fd0a5a02041b4817f03bd03f620d826504d610842d186271d621522040c4250836020429640ef81aa0dda05fc4250836055c040c0d106ed00462638011000e09bc132810906e2077a020c011000e00fc01e8041003e02fc04080ef03ba03f402983af07f211e403f82d90ca637443464479964639e451443f98022001c01e801f0b0a29921d7c58516010b666f482d881fb2c3c52b8aa501fa2bba0eec011030f035400340ef8022001c02082e2810300d403780ef0992106c2128011000e04240ee80bf09320ddc1a580b1010103be07780bf0022001c01a806f04de09940c384c302120eb606681de830f00440038041158a2b2417b801f029f161456e40ef8022001c02080bf05c605cc01f803500de126403b80ef0986195a08bc4c10dad03be00f805100fa194c35f8dd118321acc5a140bf80de01dc01a80bf02e603ba084c013002a126412e841309de11fc29681870a1a02dc28740bf80de131c0088035093209bc20d82650842045c05f8da11af613841d585b302420f8205fc06f0022001c01f80bf0082007c08483ad000219546b78d8b029e2bac7568a9c829f00440038041007a00fc12e826b0426108420983b5003e00d40a78aa10e82375c55c832b157e17a43048478829f00d416c814f1d4e06ec5938dc9165d0eb658b8aaf15ee03f624a80fc85b312547344109817e0044003803f007a29240208a53092a007c0378035084a106c00086551ade362c7548dcb065606ec4d48108822f02fc0088007007e00f4020801f158a293454d8495000219546b78e4715a1042606a837a81df131c0088007007e068462740bf817e0c34568806f002236842638007008200d424c826f04ca09ac19a8d7b09c21bb41d540bf8022001c0208ac50022001c01f8041154200f4529806f098e007c01a849904de099419a83651af62bac2708a290756081c2e3818f043e3b22037c077006a01bc05f873302120c3c3f28a3101dd042605f806f006a1ccc58d830d16d502fe05f83f915aa045c59d82d90982042216cc0bf07f22b54028806f00ee00d41d682d91561045e05f83f915aa014403781171636009c01a8135075e004403683ad146a01f455886550ca607146b786bf0172170c1958c88875f0ad405f806f026604d41d78ab1028600fc00e43af80de0fe405f8ad500a2045c58d802700fa19546b78495075a00f41d78a5e87f302fc037811716360fe415a87bb007a00fc52f8ab1092a00045b586551ade3b321fcc1171636009c01a81351676014c1fc8ab1038a00fc05c832b12310fe6029811716360eb401e8a5f092a014c013807d0caa35bc1d7ce4716d50eb608b8b1b04231254013813500fa1e2432a81bb1ade318a08bc733006902fe0378077006a04d410882b50a7e02fc00f8027004a1eec2e483ad017214440e28116817f14fc108806f075e0fe405f82b505b61eec020870f16250fe60378211075e0ad41fc87bb008203ba288c4a31d690ebe1d7853f0422144405fc363159a01441b18371017e28ba288c3af07f314fc10885110f460fe4026807d0ca61afc616865a875f01bc10882b50f7600f429f83af14b614d41b18a64875f084415a87bb00de00fc29f8035000219546b78d8b0d261d0431084ef06c6024c5b086b109420eba310c2b50f7600fc03b826f04ca14440f281ab0ccd144605d83f98a6a109420d841308423bcc6c843db86d61b2a1d6caa105b306a40b6421180de00d41fc8511003e009c0128023042214fc01a81350b920eb405c81c51542292425182d907622abc1ed8ab90c42379438245118a7e144477c86368d270cac03a85c88c6f00d409a8b330696035c05c8a2b037607140268aa500fa1a143584511806a13bc05880b3007e00f402085110caa0002288c0351b1618dc5298aa109120554288820d09422c9a31bcd6f006a3be452b8741168e128428843f980de0fe477c8702875b172409a83ad0172035c0e280928b930d2c1a88b1287f300d400f8027004a14d41fc4211884a106c2098421026a2a9c1088b0e87f304d45918211156d0eb609a8a29144608461a881a5838a02e2084c01f1bc502fe1d6807c80df001c037806b017e196c003806f00d6) (ReplayFast.packedGroup 6 0x27de3a484550d41279e13c89e693d70a0434d4041886e010205bc15b016e072a4f3c29113c7090415349df887214142b6860e8b7b0a7c2de46158872185430984ff0a0a384a4edc4c708fd052e2a5814a93a709ac1348376939f07fc1bb46ab8b161aaa4e5c18903bd271e0ff82749387127c0b7420f8e9211543c882690d41052e0a5820e8f1f0a2c15346a185361e3a33ec2930d41157e26285c48ab3011c718422b8222110c115867d026d00fe15c82b3076500f601f803d042511662af84590ab11bce29086f2937f085c0218214937b111414d813693770a1c2bd84370c2d0d2e14d834a8f430a6c3d049b9893e126c10c49b58a2e02ec0f1495d9da6078a0a3c147028a078249ec4a50a1d14a6291852908fd24961438571124924ee1ca84268293050c0a482148f23111414d874908aa1e4249cc29f1d7d24d610984a9042d247e2c583e6923316b411a491789a2170246bc1f90b09235620f84110769234e2c8838b05a7110c16948cb8a3e232a468c11d1d75133e267852c919b112c31486270a3e1b5a465c5251dd11e8e2c5810b0f45231e1c985a50aca1c92460c1f90461103e205840f06fd22f6211837e9177111c1ba48b7898a17023f2c077025d05ae225819302d618a233fc44305360d34088867e8f77019473847b98356068c0328e0e8e070a84381478d873632f22d8c1f90f1a353c2fe85b08f6f37d42ad47b584fa18122dec5bd0c5516c60fc8d4f053a17fc2d847b38aea1e9e08282188e07149c29087028b1318b42d685890c251e960dc870e89e70c9c28f84f286730af419c47a3875e19fe33f81368f230ebc62581368e0b052438246d185221b423c7cecf1b0a1e823c6c28502ca15cc10a46d18e7e1d1c367c34b0d9d034636882d8819f0344067478b826607ec6a647899956317c1108cc68ebb042c097474184d2096c10a472f81f60072392c1fd0a911c8621988988e1f0c9c279470583f60072381c2851a9a357c0fe847e8daf16ec36b46f782ca072a2a3c54708fd1bce293847e8daf16dc23f46d18b5a19b2367c64f054d1ac62908e9a8d43044422181368d3713e47614693820a0ee22d8c47f0b62062c11945b18b4e16c423f468d82b206aa32dc44706f5195e0d881c88ca300bc712464385e21c9231bc5f71bed03f617a80fc81df00bc077454580a21512310c05100fd0d6e180835a892b12546c7461b861636aa2e4c2991ca10bbe19082ee858f10ec16340bf888202fa03ec49300f9170e0298ea48b0b0a7c7684563872a3b6a011c0230ac516061428d248a2300cc71c44f180ae170a0a0c1410d3506be0a081ae863f0abc18f43af888a0eba1a6c2950699084614382108327112c0c944e380be30ea218c4311d2111e618684f088b700c43a04441856a1eea212c0471c59106e0cf8b9c87f301cc39743d785361d2422a8445075e04dc2c5810b07c10f46216838508a10ede1d38733038d0ebe14d861a86fb0a1c082857b042d0dde0be8e16869b1104629434b888a1d2422a8137044a186a19fc43d089d0cd62ba83b685df320c1aa42d98c6a35d2169c3d1026d003e04a8029001d0b2e2278db10c350b1e1f48d5284d70a745e142658aea3672108c5710c2102660f081e50132344a0eec285196208520d2c28502b232c469241938a4a16a431141918b5617b20bdc0450cc638420b5c51f08fd055e3288138829f16a473d4117867e0d342134109894227e207ec027090e12cc03f871d0caa194c6b78dd105960fb425740f9804a122438e40ef873e083407c40d798f6111c24e83e51ae610d41c68ea0817f127416a80731b2e368405cc43506421e2a040c4c906f901f61068154809708840bd40418ade184a01ac3450a19004601a842504de04cc20d8265026a0104177845b13ae02044dc804b13a601f405c89cf056a3a044e58305017e270c0ef81d500221edc00e80fd06f50046212841b00220dea05fc04105de275c02589d300fa116c01a80b9139e3a044e58305056a1eec0a7803d137e26ec72489c68173012c040878c80fb0bbc020807d00970bbc025408180820bbc06a845a80fb274c29f89da80df017c08b404b8082038c22d4049806612546e54041806a0104024804b05c6236c350404b808201bc01a842504de106c13282b50f7601f4003806d03be03f41bd82b500821eec01a804911b6012c562830d15a1012e0378049056a01043dd807d000e01c4036803504ca09bc0ef80fd11b6055c040804b01720c344948b2281732a0c2a28af6810328944948a3a80fb035402480350e6601f41b1833480fb109420d80e306f50126020803504de04cc1328135017e055c02482b50f760d940ef83630f461edc00e804b00e2038c132826f03be1e8c3da87b904d601f432a86530d7e3a140408c1913fa289453881090462250a040c4250836104c2108a1315ba36443908a8e8093106c0248413084a108401a806f008202fc46d8b0f017228140ab8007009601f432a8d8b18162a9c32c8d990ca61afc24c80811686306456484c903363b2c0c884e30406087c2e3824315dd02e601a81350696035c05c8a2b038a01341088aa4817f05ac07780be82d70ad40208135026605ac00e8041056a1eec03780350286131c24c80770cad05ae05f806f006a3a0415a80410f7609bc1328135009601c403681df01fa))))) (q (q (q (ReplayFast.packedGroup 6 0x1e260cf816c8c07179c288853d198d144616684c509ca1ca42f385e5199a1e3465e819f18e214440de86028e5317942f38cd5197a124466682cd098a0c3418282f317be331c6618365013630c462b836300aa334c272819f033a31c464d8c190d22362c735860381c2307a2a6ccbf05e632e2271cced05e6341a166c49d0932127c2f285e7059a1abc6c584e319a2325467c8af71a79138e2f385e50902127c24c849d103a2bcc16686af1b16138c301854d18f1180e182878889c7138c226854d05e600cc6618ea71a31153665e8cfd041206fc0a842cd95e6207424e84990bce153416684e399f20bcc68a42cd8a9a2bcc3da881d09be127424f84810bca13142f385c7089a138c179803319863464753845907361a2c27c82cc89c7338c65e8cfd041206fc0a886830d7e091c12181ef043e138c3dd8ca28a9b2bcc3da881d09be127424f85e5098a179c63d85b30f762c04182854d0e52191c3014b018136171c476ccbd19fa31e462c88ed19451536579881d093e179c182854d0d06180e301878995c2024c1b18531192d180e24e8499093e17942f385c7192a180c0f880488a9b207457983050d7e153426284df0f6a31ec2d987bb0bce1e22476c2210412090a3c4c09b0a6223b43c48c6706c6317a476ccab06c632d23c4c09b00b623b4110878906c6334a476c8ed03de05d22a6c6bf098a137c3da8c7b0b661eec04d849d0932127c24085e50bce171c6688c950a9a32cc69e8c6504122bf62ad845f1cc12bce24c85e715e62bf429e8d2e95fb34bc69183630a6234c2579caf30bce3442579c5c70bce13142f2849f093a137c3da8cf515e61a0c35f86891b3234cc6668c91041200cc1b98247043e07bc3dd84e3195d2bce2f385e5093e126424e8cf515e6323c6648d2b15ef00cc7534af399222b860df80488f6b12742f387b519ea179c3da8c090bce20743da8ccd09be127c2f2802705ee171c6488d3306e6087c57047b5903a137c24e8499093e12042f285e70b8e1ed45798af718222f445ef845980660e6c10484591d4d2bde2f385e50902127c24e84df103a12643da8beb15e70c041868c7919fa32f42e38025041205541b986830d12087c35f87270aae117c671809b12be328c7308c5895df37d40aa47b58f6a30341868cf88f6b171c3da8301061a32f46718cfd18f2026c0128c5906e6087c110895f19451ed627d84f917a230445f5839b009200cc3da4aeb998232dc1868bda903b137c40e4ae19a22026c4af8c61044232ba3c6c78d19a928ee21e8a3b1d2d2b765ec82f317b52b6621f84511b620eba56acbc905e62f2a568c2f718ed15362a68d3c859b1b241664acd841a04b461f4ac9886a0eca562c0931a5208246634abd87f216cc4af4ab9816a072a3dacd690599180e69e8cd1192a33e410480331c8a3a9a2a6cd2f073633e222ccdf508b1113663f82f318f10cfe13e833f05961bf43838d430c9e1ed42e682a6874707e474f432d87ea153421985f5071610ec22686fb0dfa1b7c6a183a30c0a180c126832d0d692ade2b88aa08c4b0a8431243758a4a112c1ba4a2b89fe3a6a3d2c27913c51c8621d83f1089d03f602980fc86b700941ad46b1851228aa291c1b90d6101f62178720805f00bc03e426f8a461e9212ec26f002213d412e81cc828f00940494099828e026255ac4451dc123c608588f088fb10bc23e4a9d887a2a742274671824219c23f6c3ef07e61fb21cac0fb072925064a089590cfe255a558c41908460dea557c44707bd0dfe20a837e8cf319e42284aa989aa11fa553c67507b92a962348e0c95430a1c30b4a3b94761d3a54ecd3b0df52a6e21e8e96951f098412b821495170a4431b4a6f8832108c1ba4391872229ba532ca6519de0bdc6844a8794ca2f9417a8bee94cb0c0c1878cd8932b10b42158994872b0e5453248c182422302541c49b093e08524cec42f085626724d0c58f0b32268253fcc551996089c64c4a7b885a10ac44a4a778b1e21c2538c2871dd2185a165c43d0595086e130821a8e5f050c397401385aa004c23f498d931a0fdc4d040b381660072537c1fb1b4d25b6252896c94cb07ec7254a63885e10b444e4a5f885e10ac452472f828a068201bc0370e5d296e13d827d1079295e0888a528cf319e409b4a53887e3b8c09b4a4d84420dca0eec16509360772524c1fb01f603ca034c06900d62302520c9570cfa250251fc42f0f69265e217842d132d28ee35b8450947310fc1478156933728e44cd83f3131d28e61fb83f5131528d621f828f1dc90dfe20e837e94631adc1ff43cd88760f32350c4550e9206c414e86a0830b024426e8184945f0c8405a83891b4526c61c48c84875b05f41d649739ac2181a08ec11d031208da2f5c499094217aa0c2c185035125ae4b589b112e525ae2a7896a848b05f4122826a8a8f35542a384269457141c2b6861082bf057c04781a0845707d4149822a945310dc1d949cf8232273a512c5751d3d288e17583e2841f0a74107496b8a9a25aa50dc44707ad0b5e09f82d702ed285e13e8606942713446ec4a1187160af41d14a0d833a17c23d1c29d02fa0a6c22283770f4608ca505c2890ac2184a504c4a50a19281628085070dad280e2d58e3493ff1b6c2cd49b18aa226c24fec44b08fe1b5c292862a93f708ec3c74397872e03ca18cc2bd0631) (q (ReplayFast.packedGroup 6 0x1ab401486bf08b900ae6998d29175a0c4c06b8c108013008c2f38005000e026c0108221059a171c10484930012365c1cc824300531abc3568e070d7e2bf2010cc5f18c22a5c18980d7178d005e1f78d2280270c8c3314009803e0dca003c0050566008c16685e5098a179c12f85fd0bfe2dfc5d78b6908fe0c4c17c8143028a05244fa8b4f15822ba463d809b041216cc54c82210f81001615982cd098a179c69c800506ca005c003826704be17f413885ff148a0d8c23f80131756050c0a28345039e2b0457481e91742070c0ed879e800f005c0028365013634e401185e700122a5c5218029017e2b9c01089f100ce001a010c0210a8900a6022803b025d00260028029017e0022014c00501ae026c71d4017800a0d9404d8d390bca179c50f8c29143a305c60980d700aa2edc00b8c1d0cee02fc60d80450ca2305200bcd390bce008c002809b182e28742f28c29143e171c0b982210012007c0238373183500261b0809b059a179426285e71b2e0b5446d8343067a198c6a28da1002e0d8c02640059a721b2c01182cd0bca179c2e380090052067c06080051852308460d8c27183a082424981bf02a21a0c35f83bd0256305a002c2cd005235cc19580c10d96067c2e385e70bca008c004800518da32cc01581bd02a61a1c3308a6b01b630ba002c0291ae60cac06086cb033e008c2f38005005600ba002c2cd005200ec6cb8d730656030436585c70bce1794011800900f201ec6998d191a7a070c002812b18d101ee1cc85c704123a9c3448d990e4e1a1c33086830d7e01ec095844c80f7017c05440799ae60cac06086cb033e008c2f3802f80f6324464a81c1000a04ac62840298b8e179c2f282cd00461b2c0048d390052029c02880eb00420b2401485e71a7203ac2e385e5059a008c3658009005e008405380510dde3acc288892b1d4d00be01485e71a7203ac01085c70bca0b3401186cb0012029c017832b00a21bbc1cc82d100f2195432c865f1b16381c6cc8ea70a223064054820302e206ec53580ef0602045661c83691a6103be3238369186902a6054817908ae117c2ad40a9848e07ac05440eb98460c04610402f8dde0b541d3801f0a223a9c3458e29005d029e6578301194d00be00f805100f100a62f385e50dde171c16680230d96002469c84c517f22f5c5db89f113ea30242e381a10e5e118475983a7181a0cac1a1833d038200145e38127177e139c6a2820b082a0e3c2a3800d043e36ec2e2400d9b821baa002c05f07860ef411086910d2a197c70e8115000a003405340099a72067433b85110dde002402282d511b60cac01480251d4e1a1c34586611c5223640128c21037a1d82014cbb7181a054c0de802b0d0e0dcc330821f14d62eec6c08531181d002627180ef00122efc5db8029005e0dcc34480eb1ccd002601280091d4d03be6048d111892014c32840eb85161a24393866b0d06124c0b9858b001227bc4f98bbf176e0a941cf80ef037a156c00680eb03ee11945e3822d07fa1aa40e9814104a900263458e290d1219ac1ad8c4501de002432846ef9a6630441808d188d970b3432ec4c509c9191e65389291a2d180e30186471a220bf4691464786020c4c683460398122ff417c8bf88a232f44648830118fd045e08b8d0719c60c1468844e3840e0824626444d9a32329c5268c5a86d70c340138caf0a8a31821a8cce3061a34421a7cc39061a30ca1a0c34117d630241828bfc86830d04189830d19d90d0667a83091a45065e012837282ab055460482f719e90556179830117d5045e08b8cf505e2348a08bc2db05f2138a052c44d192101ee5608abf01ae31fa026c43509ce351420a841f071e151c74d826904c608c431485c480470b3426284e500f605542f285e719aa3334166804d008a011c01d8c3f18e22f7c01783010d16330c714809b0046315a026cb0d014a2f7c1898301198e330c75a8365013602fc60f8c3118ae326c010804d032d02965858b0d01ae067c0ce8cc318e2326c17c805f0982331c0608d3919a2307c0a986830d7e13c460c8c3106d2334a03dc5e700f62f7c052812b18ad02962f38b0d02aa2c2c03d8bdf01ae330c1668ccd0bca335428884c50b8e13940ce8c9b098238aa03dc5e702aa33341a78c5700f6330c2f28cd5059a171c288860306d61bba03dc5e7161a055403b834f18ae38ec05f8c9b1ac60cac02782cd022e331c75a88db06ca307c6688c310042025403d86550cbe070405241178bce0b340aa834f00ee38ec6b183810fca365c5858b0d022e0d441a08cd10cc60dbc2978cd2822f055416685e700ee0d3c62b8e3b1b2e13146b187e5075210d40278b0b161a307c3748021022e01ec1ec86531c1a3a14036836f18623a1c669451187320e7c6cb8045187d0d3e2f3834f0136330a1a7c5e700a60d3c2888c9a869f05542f285e719aa19d40cd8c71092600941a78c1f1a721ccc663853d19a114462f38db300a61442301c3c307f514460938da9187d05562f38cbd199a179466a815517be11e4365865d004e1ca403d8053009e330c04d8c5682ab1ca42f285e719aa32f42488ccd0f1a0b342628511198e055460f8331058a1b2c323860309c91576260855c8c07067c7358c7082ab179c39485e5197a33343018cd119aa1e2463880331c821b2c323849102aa33543c48acd18e1) (ReplayFast.packedGroup 6 0x17c56140d38ba2173c57c40bf8e261b0c0cc819f00da2bec56b80d3167a19cc0cf81990e2601b456b86c301a62cf4037819f171e066456b85ff0bf6074c0eb80bf170d05062ff85fd02860acc255847e81df122c1cd832f0589034e0cf819915ae17fc138842304e610641338411083e050c15a8141163a03bc5c78a1309522db41d98b8b073639040168a0f01a6077c51b81d512b503be0cf819902822c7415582b515ae2bec2ff85fd04ce09b40a1858b097e088c11980ef08fe120425284a917062e2c2e68543028e2e1c0a4815183aa0dc451b414995ae088c25f806702ee1a5436d859f077e2f320a3c1d709da0b5a077cad7044609c413384cd01dd050615a8ad715f617fc13884230bfa09cc20c8267082209b40a184ab142611fc5c78233099a088c077c1e1170e075c4a1406d807217fc2fe814300da0ad405184ab08fe133429d85350a7e2e5446d8b5e814717fc13882670bf6028c29a8b030a7e13342968d7b15e9028e15a85ff084617f413984190822050c0518a1308fe12b426680ef022b14d459240ef890e14d426d85d1174d035e29a8b948147129425480a3096a14ec56d40a38a7636345cc406d84e2099c06b80a300da074c0ef80ef022a14fc1b48ace822b01bc5888113167103be2fc85fb15e22bb405085c70c5e2c32036c06d15e22b0c29f8af506d223bc51340ed896612d4565406d8bfe17ec03680bf899614b2036c0bf00da2cb40898b7880db1744111806d090e2ab458840bf95962b1c57285d10141028e2ff85fd02860acc255847f0996028c29d8adb018214fc56740a381da02fc29d853f014636245a080c11669028e05180c116c902fe584888d090614fc05f40ed8a7614fc05440eb8a6a2d1206bc53516062b7c29d8b9501ae2c94060853f16bd035e0898b74817f2bfc0608af481532dc40608b52814f121c2428b28814b0e1427c847c8143121c17a8e1a80f70e6c248855a80f30f0425e859e80db12d426d404d80ba0f2c174403b852210bc19f402f8a3a18da015c28309f611f2014c5fb0e05008e21f847c804313a440e865c801308fc3c740078642364a002c1bf0e79000e01185e50bce171c3658005000e000c004819d01ca32aa004c5e7000a0024009c15506a22fe2004c6cb0e5e179c2f28023000a000c0aa834100120b3426285c7056a0d941b0801318122f5c01d89f5182227c41fc807317a20d7c2d285b307aa383c22c847f084e09bc0dc8d7b0c020d2412b846b01c6071a009c027061a0d3c6998caf031e19dc32a8c911b163a9a004ccfd19462fac671867706ca31e46198025031e1a1475340038b8e179c2f280230d960014004800719da004c619805703aa00840aa8beb19c6026c62c82210a8a05d400187e2804333f40cf8c7904120084671809b18b20d8c6e184bb19f500862608dc302563162009ccfd06ca338c0aa819f014a0824095800d04423162004c5c70bce179401186cb000a001c004830d05e6004c04d811717f234640cf84910736029401982091d4e1a0c34486bf0e4e156c22f84f101b630d2009c5c70bce179401186cb000a001c00482f3061a0b34010839b0026067c1a08bc717f20d94014820304162efc02181710376016c1108bbb03aa05d4348865f01c62edc0168095014100862e385e70bca008c3658005000e002418680911821004e2e385e70bca008c3658005000e0024179839b0026029462d82090051004e2e385e70bca008c3658005000e00241cd8491061a004c01982091d4e00a4341868918be1afc39383650ab630ac22f84f08027179c365809117a100260b98cf51a66348c00481551812344404d836506d60d3a004c19f192200cc75386830d7e002404d8d110982017c2788c19022900265268c60800f0e041a08117033e067463d809b077e001c0048cf51a66324463080330442016c75386830d7e30640ba8d3103aa0dc461c4009860a33f463c88ed18b21ab4110805b1d2616841b9400799460c1465740058d96008c2f285e7000a001c00480131a6632bc0ce86770c063024648809b004202fc02780450ca23122009c01305f200bc04d802a8077067c0cd8bd6805f180c0ce8ca6805700ac0ce8ae701ad00ae1898bd71c7602fa009cd291956067433b860317fa051c049809b1d4e00842ce868a801300143658023059a17942f380090c0600ec0cf8d9700262b1469483990b8e00a40958c5e8027179c00280090c061b2c0cf80230bca004c6998d1119220824249802b0d061afc1de812b18c100ae0a88e6b037e308c3998d2e802700142f380090c060b34365819f004617942e382f918fe3464104849300261a0c35f86030076365c1cc86890e4e156c22f8e610256316a009c1511cd606fc61087331a29002600380050d9617942f3802b0012004c5b38b7b157e0c4c0cf89f08027179c2f28005000e00ac004809b0042008c2e380131a46324475983990052082c62483a901da0dbc29b8d308027179c2f28005000e00ac004809b0042008c16684c50b8e00bc189809302863acc1d383990052082c62383a90026383403680ed06de30dc69385450976000c08340138566004a017c00701ae179c2f280050056002404d80210046171c5fe8bd11d660e64014820b177e0ea401740138b4a0f64009847e805f035c076836f0a6e303a014c2210486))) (q (ReplayFast.packedGroup 6 0x66c4ee81bd139227642ed81c30e26374425985ff0bf214ec4f084a50a1a00d419589cd00160b920e1ce1b0142120401a89cc837b01340cd806d00fe27740aac2ff13b101fe026819b0386055431d807f028212b473e407f80a6070c026819b163a009c03f86531ba219546b781bd16da11e43668b8b171e178c5c841bd80a6194c6e881bd1d062e3a0dec053037a0efc71e41c3860612cc0298e00838317f42fd84d3045e17120dec5fd0bf6134c2df41998bfa17ec48b418f85ea116a01ac5ff0bf214fc29d89d5006a27820bccb290baa2c620bac36301ad041e1b1811481d701440758b3d06c60d945c38a370976306434b81071c520a8a075ce1f11de03ac5c3415586022db204ec141099a2e1c04e8a0f038a14c45c1409d828213345c3827104be02740e6846101db14dc5ab404d80da01340d440eb86d228da037c5fd0bf616fc2e083bf043e05e2026c0eb01da1064133826d083e050c24f8149009a137426284c3046605541ee85fb00de05d40c7898312fe16345d9418f8bf608fc4c989a1176505d62fd8981135a26ac2cc8bb282ab09b413382330286127c0a48419083e05545a583dd02e905561808b7f00df17e42fd862e809b050c24f814901d603b4026806d0bfe17f40a0847f00de2c4401380d90bfa17ec0aa818f0bce2d3a0aacacb169637f434b8e290c4101be20c82670bf609b420f815505ee0664119806f0fce1f342cc83dd0fc101be572806f1c3e2e9a0ccc15505ee104420f81990bce17941d987df16fe0e6c5d741998bfa17ec0c7c5bf024217020bccaab0ab905562fe85fb158e13040aa8b2d02f216fc2e083bf043e03643758e4f095d05e62f38b3082ab2b1c6fe86970daa1b3458c40eb81d603b4036814313ba127c0a489d102aa05040bc89cc82ab2714260805f04e2099c2fd826d09ba1314261823313da07844f280830446075c34b81550daa39920bcc2bb029227444e2817913da0364260805f0bfa17ec0c785bf1a5a17020c7c5e713e905e64e889c504462ab415d80d8829317fc2fe82b513b503b6036814915da05040768af1098e06a2076c14915da050403689c905b603ac57d84c509862c2407686970daa1b3457c414980da06a403689c902922bc417b8ac3031e130c0bc418f958601bc0bcce1f160501be2ff85fb0a5a074c03741498bfe17f40a182b501d62bec24f89da81d701b477b40bf96da0c0c4ec404d84da099c118806d0832107c0a181a9093e02fc07584ad09ba130c26383e7009a27b45848ae5152a2d2c2388b78809b2f04133826d04620524026817584e2099c0f085fb15962d141118174809b09c413381e10bf601345398adf044a0f2c0aa851d130d01362fd808304461a5c36a804d152205d60eb8155929a25242c6894e829309c413381e104da08c45618a7515e22c0c11383cb02e903ce59882f713e903ae0a1826d04ce08c403681a9093e02fc2ff85fd028211fc15a80d90832107c15a83e704da099c11885fb0f9a1f843f3859916122b941108a9481b303644ec8b3905ee2c6206cc0d9139a0c0458840d985e60c344e840bf8bfe17f420c85fb098a1714777847e80db17fc2118273083210440a1819900da02fc09580d901d60ad42688a13028212940a3836301e5051e0bc8b19060e2d4a079c177061603be29d8b2081d709b413382310bfa10642fd841f07be171426580eb05fe05da076cac31606051c60c40d9825602fc0368199033e036420c841f07ce03b41368267046203bc0a48b391d662bc45658a7d1696055411083c50c16261452c83b10bdd03660cc812b017e01b401c8419083e050c03383e1179a03cc06c8ab082f30c2c1888b1481e7019c20c841f07c22f347068469095a0ad4138842304da0d9409680f3003a361c75a817706162cb453c8ac715da29541e2860a82ef14d45ba417583ae25220b8cb0d0ba22eca0aac5cf0bb62c220a8c53516bd052617f82fb0a7602a2077c0ef05ea0bfc58c40ef96720c2c58840bf8256067c0cc8ad715f62a2405f8b3d098204b45b68c8d14c102fe0cf819915ae01b409580bf15ae2bec54480ef06e22e1c25d812d16da298430583bf078a08e45c740ef95ae2bec544822104da099c118827103be03bc5c3812d14c2052425d860b077e08e20a4cb6d0832107c4a583e107de2522077c2b50bfe17f42088143099a0d8c0a0847f16ae2c742528db717060cbc4a240bf83ae03ba036c19f033201b405f86bf15f62b5c0a4812b1511052602d83bd0442306459e817501df05445c3406d817e374435f819904ce09b403687151ade04ac1188149096a1cac077805b1cc230645138b0315f219bc1b88af081df17f420c85fb083e29d45108a8502aa2a540778a7d07be017c2e28c1909962a42077c5ff084609cc20c841102860ad42688a13028212942548a79151a2a4c07783651501055654282231b1205dc53e81d706e22a420a4c199025602fc6e88a73029203b4565805d1bf10526095819914e62b0c1368267046202fc03687171b0639bc20c841f029213445728ad307c20f14112897e8293055415a85ff0bfa050c0a0847f158e12a457185d702922b9411285430b3e0f1456941498bfa17ec2e283bf0291055615a85ff0bfa17ec0a184ad0962050423f8ae5158e12a42e285c115c60efc2e3814995a60e6c1fd414795e2) (q (ReplayFast.packedGroup 6 0x23602e80310a7a2c52018c05d017e00dc005808d0062014e19788f8806300c424f805301ea017401b800b014223542fe85f90afe161c2e385e504062d4c5b28af5073a021a050c0f50822107c1dd80a916c500c6046805301ea017405f800b082217e420f803109520eec074853916c60e8405040e996ae2e2c19783a1120900c6046848d00a600c402e80bf055a00dc00585ff0bfa17e42fd814301d22d5c19789070f321e5c4848dd309ee11fc361852f095a1afc5c387091bde132c56b8b8f0b2a1baa074c53b0119034e5048b5a811b014c07a805d017e00dc00588d501a612a404685ff0bf214345b840d380a603d446a8037001623ec1ce83a116ed01be6f78a6e80a7002c208841f00de3b141d98052815323ec1cd8b52814f14ec5ab405380a601bc02e80bf00fe2d6c0058ec516c617e45a9839b0143242c27c890480ff17fc2fc8a0880a7002c0378ec500ba02fc2ff85f900fe0cbc029849f0a1a127c01b800b0bfe17f40a18b99014211fc26484c315b6387c5ca40a18f360e6c5b8405386620cbc0058ec5006e23ec15f82c1025a029c5008a19141e26dc2eb80530c860282053c00b1d8a05b457f8b83173227842eb871c80ff002c02e80bf006e23e2037ca5d14a200dc005825f0bf209b40a188d500de12a449a810714cd01be16d8419083e01bc1ee8a69078223f2037c06f078601fc52384c10cea293a037c8d505b6106420f88fd07be19d4527806f0aba298436a8719022501be2ff85fd098a11fc037879b0bca0e6c533407f8bfa17ec1df83c3148e19d4527805f1bf22ab436a821f0e32171408984c514c1017601b800b01a602a425980a71d8a03a42e3805d1b8a07443898dd10cde291c03f8a690cea1acc527407f896601fa02ec0a7095217f4069800b1d8a02a425982db006e17fc20c841f0286295457680fd07be29e402e83c30cde1c343ce86d3158e11fc70e84d31d16089459640fd814e12a4069800b1d8a050c01b8a55025627340298da90ca637440b486cd1659029e05484b301a600dc00585fd082217e42fd841f02860ecc05380fd02f22ca426d87130e2e37446cc866f14f2051c1cf8a550252273408386cd095e080c59683bf15da05a412184690e7503f605480d301fa12cc01b814707360e7458389e914ce176c0948dc515261c4c6e8866e828f107c20883b3006e002c47d40a981a602a401b800b0822107c58e814707662e2c1cd88fa828f02a458e80d3006e002c76288d5011a2982074c4a901d1021e1e08669010d034e01b800b01a605540a88b1915f2175c5bc84b31b1a1c543898d6f0d7e37440c7817514ba27640a38ad30cea396454241478c72051a0bac4b30b8505a66e885ff0bfa1e5423f84d30d662b1a0aac0d316f22ddc25480e90bc62dfa083c90111f6154c47340d39632054408380d316e905460548b6c827f08cc6e640d3890e00dc0058af901a602843898dd102a22b4c39c813e82a3017c38d414782522a1209fc03705ca016451941158a762e82083c0a90a6a2db2074c00b0bfa17e476288d50afd0386481851d11bd02a606e841905b6002c24f8c75117901b6138825f0151010e2ff85f90a1900de036803700863acc06c40bf8016108c208835502da0d4a021c0e1017e002c02181051385038605f800b09d201b401b800b01c2156406c40e18822107c19a40bf81c201b401b89dd167a0c0405f40e180da00dc070830302e903860aa89d0815303840e6406d81ca002c01b84230822107c03684250ab20e9c75980b504ca0d6427484f5015203a459a82ff16ad03a618882f9167902a659c8b6d05f602a2036c06d01d22ce41788b5281d30c141798b3480db2c4458a82f9163100de01b806d01d203b4083836307120e9c08a4107806e01b407480ed028e00dc03680e901da0504266853f02a103b6005804d04e2097c58e842502820e9c26680b5170e073406080ec80db00dc026806d163a0276026800b013a1092036c037062a0c5c083806d0281041e0838b1481df088c47940e9806e27340a084cd13ca01344ee853313aa002c02bc425095609c412f84611d6a073201bc057006e0c2c0a185fd0bfe0ad423f806d899a05da02bc03706160c3c15d814700ae019c4ec405780ae00e44ec405788d238341b284a513b20ad400582710846097c0a180e11b0e073400e839502d100de0268057094a2e0c01b83630a622e1a02bc00b009a073c4ee806700720ad40a181c502de2b5c007803796ae0c145b6400f827e080c15582710846036c0708a37141e361c02b801d006e03a4530800f073a2db2026c143093e0522005c06d009a066c077800b09aa05040de81c313ba073e1868b6c83870c3c18589d8837b273458e83171631002e077800b009a066c03689d1167a05d618b8b3881df070c00580ef166a01340cd8b3d0bfe17e429d8b41094a0b9a077c04d033606f40e18143038a129425480ef02ea2d5c29d8b5a82eb073c29d8174839f009c5c58b6d07b63902077c1cf001601340cd814316222c740e284a501dd073e005804d033617fc2fe8143056612ac6f781c5168a14d459e41c58bfe17f415a8aa8838714f429f800b009a066c2fe8b3d170614dc15a84a513f22e1a0dec00b009a066c03685ff0bfa050c4ee89d1056a135423f84a50a76278203fc3c105c1002e036807f009a) (ReplayFast.packedGroup 6 0x4c01f80a31a1900fe15a80131a1e015c1598cd908de11dc05f84e100a6152c01f80590fb61fbc15e87eb068e07c43d6403f8a9611bc23d82b50fee021c01f87ef0aa61f14050850f0f5a13ec68540a188ee0ad400c85811ab207e46be87d304463292043c47b08de0ad428680871a15004e15982b500ae02fc23d847708de0c0418684e109ca171c575801300063ac46708cdf01ae02840538059007e14340438cdc81af150c1868301056a0acc1f783f3032a32740cd8c73004a124c75382090f6d02fe5328301062e0c3466d409d85660ad4009405d8892109a02cc56f01ad014e029805c80af11dc15a82b300ae016454380a317fd016615a82b300ae11dc02c82f30616028c5f840878fd613e43fb405780b211ec23782b5013a0efc02b82f307de029c01f80d70fd614343fb84f917e5015e04e847708de0ad400c82b3150e2ffc27080bf010e087c06d803f0006015c603859904461fc45ea866d1af9036e04380bf08de11dc15982b5150e2ffc270809d01b6035c00985e70c5a301c2cc87f081b711ec237850d0f0a300427c8776810f02fc23d846f010e1f4401f80d70f9e14343ea84f91801021e237847705660ad45438bff09c2000c237847705660ad45438bff09c213945ee80bf0b8e01646028491013a2fbc16f82dd180e150c04386190b361cb439a8e07187a156c041820917aa066c5e7408788de11dc15982b5150e2ffc27085ed17de02746038c050a8602fc2e3805909220b7402e808701b2036c01f87510fe218c415482b70572180421c8555084e1c8c1b387090a32300a06dc2b508de11dc1598a8717fe139405f80d308ee11ec2968c0308de14c4600850d01ae1f5c0f787bc81af0acc15c8a2881a7033412240bf85660ad40098c0500b20e845de846f08ee0acc15a8a8717fe138404e85e7056a2fbc60383cb024e2f12054ca8f1b3d02763be809d05660ad45438bff08de11dc27082b50572111c05f409d80b211ec23782b505660ae417980a9014e00fc1d984370a1a02745f940a988de11dc15a805905e60c2c5f884e117ea0acc15c80a90766102c05fc00307b902a62378477056a0164179830b17e21384272839b0ce22f6c3e887d70b8e0ad4179830b17e20acc11d800317ee150c111803917a6066c56a40a78fda1fcc1f587ee81473ac400940a1856a0ae4710409d8fd213e43fa405988de11dc1598be5056a2f8417f8be709c2004c0018eb117d20f0404683f300b21f643eb83e3024e0ee202cc2b308de11dc5f282b517c20bfc5f384e100a6000c5f483c1097a07bc06e80e317722ed402c80951ab5023615a82b91c421fca02ec2b5056601745f28bef05e22fea02ec2b50566017415a82b319ca0bdc67f4087856a0acc17189d6810310fc149867880ff00b43ac407b9a8e3a9a03cc053056a0acc66b830b1a02067c65f8093056a0acc66b830b1a02045c23b846f09c23ac42e380031a0634141048543007101b604182230d2a1b6c03c405380a60ad4159806c801b0acc2e385e9000633c467982090446003203ac4e51a1101be2728d0080db01b45f082f917c501b618282f317d9017618482fd19b1014e186805280af0ad41598add17b900fe21a803e80a70ad415983130602335a002c48f0009013624c84c50087000c2704039892600cc577807a806f15ec1d1402d850613ec2178606801f175c1b9400b805a002c2fc85fb0c622da2005c00b00ae003a01ac5af07b900c658685db172100b629f802d006a003c0a0800b0ab200dc7598031020a0e64101825f04da085c2ba84e915f629845b6803915ae134c5c785d3010d00e66c48e1f171e132c5c34035801e0aec076402d805a003c0a0853f013a00c659e84c30a6e2d12016c2db070217fc00782b30bfa12ac037800f028212ac01680350a6e277426189e4805b14f401b800b0a7e14dc0188b9515be05b41b6802c8063003c0a080370016130c5c18ad702da0db4507402d9c3e2852007c02d0a7a003a016c02d0062013401c8b828063003c1c080bf006200dc0058b1100862d040b68a07066223e2021c0311622003c1c080bf006e002c02940398a7e003a016c00f070202fc03f400f8062017400784f5005a00e402180e513b9010e02689d100da106a01cc02d006200e459e8031093e00dc00585ff0bfa050c021879508fd010e578826704da13142648b4b027e2b2a01cc04d005a017401b800b04e2099c04680eb15ad00b602e853b001f00c40078b111682002c02189d112da06ec0b68a07005a00e459e803700fe0cac03a86c70cc229ac06d8a2c8087002c0b68a07005a00e459e84a5006e17f429a8b4500fe010c1958acb00ea379c31040438f2a27e201cc00b02da281c25280370bfe17e4021832b127a06ec01c89d1010219dc565408180a2188432a86530cbe1afc5358c19145a0da45a24039806e002c13882670bf6020463a8b4503c20382007c037001617fc2fe8143056a01340508b1d170605b42528a0f038a11fc0168ad7095a13345c381d70146277401c8067001e05ba051c0511d2902861b180370286028406b84a5038a028a050c7130d7e050c29a8b95094a071456f872b06ca28f2046cd7b0ccd01762ff85f9017e034c0188b35009a029a018c08d00620174050408d8062017405f85ff0bf2127c046850d1641028658a853f1639)))) (q (q (ReplayFast.packedGroup 6 0x16c4fa85fd0832099c2fd826d083e018c11a80f90b8e1c7a031c00b1582016c4fa8061045e05c407c4061843e002c560805b13ea099c1368ae9046608c404d8b4f0dd61a5c714835b16fd016e58682710832099c136841f00b60184032806700c629140ef8ae9169e2a6411881d5044201a45d983e707962522041c5fd0bf622da02dcb7f00b62ba406980d70182020c5bf8b0d1766174c20f80d307f210641f08145038a002c560825f04da067424d8a83025217b427188ea8183016c57480d70182067400184e88183016c57480d701a62dfc041cb9106220c2c5b48b3106c6030404140d7828a034c0e283f916fe106420f80d707c203645c880311ada17cc250811481b3097c2fc826d033a0b3424d8a83120223fc5d7854f11cd035e0a280d3038a12045bf8b0d01362ecc2e980d7033a126c2f688fe81af2dfc5868bb300162b045c8888d0e2a362c6e3812714d9034e006814516fe002c5608b0d04be17fc13885fd083217ec20f8b4f01a6035c06c83dd09a619d438f822f08fe06742e385f30942129c5c88ba103922cc40df8495125e08ec49840d996fe2d3c06980d7161a07045d985d3078226ac50688fc81af2d3c5bf8b0d00162b0412f841904da107c54c83df078604b45368213040e259a069c00d028a17fc2fe82ff05e62e4459884c9093a11fa02dcb7f161a04ac54c805b169e0ef438686911b16034a02dc00d1532016c586822104ce09b40b982310bfe17f406b819909a2036400182cd0f9611fa06cc17316fe002c58685ff1722068c2f9861b0f261bd459840d7953205cc5bf800b161a106420f8bb307c20f146d081a311e1034e0058ac105f20bfc1798b6917222cc469c80c1143e054c5d04069801617f42fd88dd12861ee400188b6807b003414e81b103f2353c3c5813504ba00f400e8069139502fe1758912816709a412d82128153003405680b2814f003425289f881470a3c52940a18b160b1a04ec6330805023621e85c8805f0a64017408787ea3b9a041cbab0a622e8203fc6490c0d01d6138807480f70a5431b407992e63b3a03ac00b039101be14d8a9c80db002c138825f0391017e13e869a80b30cec153405781223862029cd4b0f55014621c8924809b15c4021c287042d00fe0fc829f123100ce0ac8218804f0a6454e401985220b2a00ac6fd1a8610c2006c00d0ee5004e2ba8692801b0034009847708de0ad415980190066009c17c8043002a153427284e11d6206742e385e719d2327c675854300be01b2013c04300660064006801308ee11bc15a82b3002a335c65b84e509c23ac40cf819d0bce337c0138c9d19c2082411183870f8a02a43e94033801a11dc23782b505e60c2c182804300f201ba00cc01301ca0ad41598116802b0ad4159801519b60c4466b401585fe0be4673400d807e0acc021801508ee11bc27082b30026006401f8043002a06740198ca100a6067c013800d19e900ce159803f00860064009801500a6067c013819d08ee0ad417880331952017c02b8d1d022e01347588d2100a2347a02bc03f0086004c00c82b3002a06741788ca900a6067c0138ae10d061afc1de812b18b9014e65d82f11989014603d808280870394009403f8032004c15a82b319b2010c652819d007d010e0218019056a330463e817303463444237847709c2171c15a82b319b200cc75885e71a1a343c111837280870ad41598cd90032004c0cf803f807e342200cc46f08ee0ad400c8075056a00641598cd9002600fe18380e519fd006623b846f09ca0062013c2b505661cc4049401980260acc0728015802a339417a8d1a802b0bec1788cee802711dc23782b50566015c05f84e500260acc15a8057017e11dc23784e10b8e010c04e8eb10bce005430c80190336009c01f82091a1a0bdc678403f8026015c15a82b315a231f2013c2b3056a015c05f846f08ee13842e38043013a3ac42f380150c3200640cd862d00a6009c3ee87c903e21d043d780e31aad009e01f801300a60e040138a310e89009e01f842f05660ad402b80bf08ee0274758876f04fa181c27a8765034a01fa00cc01300ae0ad415980271a1e343465285431bfa088c25f8018804f0bdc6798cf1194212f42a18dfd044600664ff8694802b0acc15a8057017e11bc23b84e1013a005402c8630802b0acc15a8057017e11bc23b84e1013a179c7588043007e171c00982e301b2006400a86310c020234043802705ee343c6868543014231f47198ca500a20b246fe408780260acc15a8057017e0b8c029838101b2006400a8cd919e633c42a180a118ee38cc0438ca10416088c0ca87d108760f1c2158dbf111e0e92050c0251d4e124c10486890e4e155a046c2b3056a015c05f846f08ee138404e85e71d62010c2e3801305c6036410f808d19e202840cb8c7681430acc678846f08ee13842e38019002a38cc11b80870416049c620408d843e0acc15a8057017e11bc23b84e1013a179c75880430b8e004c17180d90032005401382f71a1e34341b98c7d1c6608dc65286f9024e310a043ccf30e22328201fc03f0087004c02b82b50566330417b8cba807f004c02b803f05ee0acc0218cf30fb602340f881ef0f5a1efc0698e8d0fa616643fc404380ae11bc23b82b3056a010c05f403f88de0acc15a8057017e11dc270800305660ad402b80bf08ee) (q (ReplayFast.packedGroup 6 0x75e2b7834703e21d5a0eac5f503a30ac415781311c15068e13c827b0ec6068c3ab41cf85620abc22781cf0df6093c12686b4839f0ac4157805904a2094c705406780ce2a941f241c3838602e20e2c1f90f45018e031801d05a20ed20e1c133026a0aac1568b37162e0bb4168801c834715ec1a34005800a067605c80ef0196061a0cac195078a0eba0ccc50101c1065609882b1055e10243408136831f0ac41568111079e1b9c340867c83131644149811105a505de14385710b11010e0fc804282db25ac4b889af0aa626ca0aec29104fa00ec21782a70ba617646408a9a829f0a8427541279516041e298847c81f3053c0e1400f829e003a079c14f031d03be0a7819481cb053c07740e3829e03e2070c14f020d037e0a780f2807b053c01e40a9829e02a2006c14f001903760a780e481b7053c07040d9829e037206bc14f01b5034e0a780d8819f053c06b40c1829e034a053c14f019d026e0a780c08133053c04d4095829e026203fc14f00fd018e0a7806280c3053c030405b829e016a01cc14f007100760a7801c812710bc67b843080eb042c48f40738e9211544de8ddf075d01b60ae865680cb0e3422382eb0069012e4af8aa68093015404a8c86804b01cc0d14007871e001a001c5ed000617ca007c13300b60972000c1b104d6206c012829d1dda06c40ef8189038a35e428b81c304d6012400089111d1a2454147890f02ee2a74376890d07de2402000ce8d053a3bb40d881df03120714000800f04ba09d413b8d790a2e070c13588270f221cfc4108177151614f43034049836209ac3fd4025836209ac01287fb053a3bb40d881df03120714000800f04ba09d413b8d7900ea09ac746881704821eac35c820f104d00960d8826b1035003e14e8eed0362077c0c481c50002016c099827504ee02d46bc8075038609ac3fd882510360a7440f88170d361cfc3a3820f0c9e209c3d58241023224644114001836209ac3fd825f053a17f4053806d0bfe35e40d881df00961424251849900ca13d42fd8eed00ea06240e28517038609ac0008817001e049c11a858b104e0a3c222861f0e9a350c40f816d104900060dd81d311ca002c01280df01c607cc34f86a31b1638a40248199033a024c1838000838b0a7412c81ff0402016c05341c3853a06c40ef81890bf20a240e1805b0266271a0e1c2890bf20a740d8825d1b4a029a03ac28500e9070622485ab0c5a0a8431341bf8cf61d246a186fb037b285c29e8450833f145c0bc413f852604fa012c025033d069e14e83ac8347002c7194037850e00da0cfc00b1545067600589c08333002c55940e1853e03820cbc49903b9033e14f80ce832b0e2405c8dff026a04cc17680a9003a0b446e7418f889236bc08a810682f30c841c4865a808318b40204177885e20920bac7b3084a004a02cc059089d05c6144850b199d05be150827482db10cc50b416b8f561ae43a4845502d1014e217827d0482014c360414f829e1d5209fc111027d05a63d089b51d9d056e1fa80ec82ab10bc2274153800a02e20a8c28309f60e1c23e414f81221cba091c121024505262248a02828f18cc6b84145847608aa047c08f02b606820a1c57b1ca905060be8d9e80d3079403481de80eb07e401e85fd001601d40328214827f0fb446941298d1e04da08bc013074e1eca08ac1b91455044e1c486e8821310ec07641078b7216d401c40a7836235e40ef8d5d014e071a081c2bd066d03f6224862281f3149428f803881e70a2450586b11ae2140401c40ef89de133401c40ed8856113a075c44b064e147c1bd400d801a29c2074c00d0e0903960068a0481c300344fe40dd801a185206dc00d0a51036600686f281af003446540d3801a05aa067c00d1199030600680ce80530034014409b801a16c204cc00d0dad020e006809880ff00340a74069801a27e2032c00d0211018e006810280c30034774405b801a38fa027c00d1c09012e0068dee8073003423f401d801a0072018c42f087a01fa002c0050bf217ec318402595da0824594400f8016003c54f8abb0416292a007cddd04120834528400580162b04586805b13ea00140078025172212240188039169e066404d8b7f15320c5c027804b15d206ac55e4039801603e45604031804a2ecc2f8802517220014007805b13ea002c56080f9169e00c40d5895e8063003c586800b15d2069c0774025800a003c586800b1582016c4fa825f04da2dfc0188bb3004a2ebc10a85ed0412150c4b487c70e2200e41808ae916622d3c24e81c4804b00340188bb300b627d45bf800b158200942ff85fd0936018423f814909922d3c1998ae880c300c45d9805b13ea2c345bf8005001e002c560814515d2088c38887cb040e0c345368eb7166100c60068005161a002c56085ff0bfa097c13684c501060b342f2800308fe2ebc10a82090f85003e58685c7001e020c5d985d316fd003e0188b7e800b016c4fa8065172201840a28063169e07140058ac1161a009410f800f175e129c598830f09422e841fc81211532013c002406580c205140318b4f038a2c340058ac100b627d4012849b093a2ebc5988ea70d161b2423c8b7e80c70034030814500b62c340058ac10bfe09c42fe825f04da018c5c884c908fe126c24e849915062ebc0798ba1039208240df892280c70b6c030800b1582) (ReplayFast.packedGroup 6 0xd54177804509fe011c06780e101fa18ac304821a80bb112421c85f906420e247478515026603ac17680a906b20bbc07180e1072604f402e4115889603340c340d9854218b44ef81ad01b209640e480d3022a00e20e4c62d0ac236d20d6c4730a4e07fa0d5c0a90dd1029e3098d710942029a0c3c52b039d040e1c18102809301240c3416b857a32ea0a5c6a504aa06b40a5416584c204ee13481fd00d1037e065801c8097257c1bf8447009608aa019c033110501b60f283a4806720840d582c100da0afa00dc571011204ec00d803280db057440588730cfe22a4041886304f208ec0364083872a04ea036c44705120a440b582a70d720f5c1c9806c8037006c0a740298c5a037a006c289036207246ae82a10bf61e2c0b280830a4e148401484130019030631680c0812b07e414485bb012a01840eb40db886e185c06d81b5836a13ca0e8c62d03a1062e042801c82970a240a5413b836204ea0c3c3830671053e07d8101003901fe31682110ae2140403f85ec81bf0a8406f840b1dae189c290807e8277022414040d583620a8414480f901aa03240c38d5d04da04ec01080d30316053a0edc0d31dad074649c85ad0b06105420585270a42074401c856d0bd6183a0d5c1ab1105033e28f80cf01c603840ca41b383660ca20d5c8b3058a0afa0c9c3e10ac60aea0b3c1830402013a060c6b10512064c06081db04c206ac6dd81670c2106ae20685010042183403f85488343056404881ab0342065e0cb8e6c859307bc47142c59d1a0b060f7884e857f07c441c41458b32051215dc393009d036e2b3857701b509ce0f888b8829707240a5861684b703340be81e6842f029442941a78a0e182428080dd0d8a036a0d2c1b70565063e134825b042d05760d881a682ab350c13e8a3f0c0e152c27a81a51031026627a8462807b0264139803c807709f4148843d007605740aa86bb08aa350c0c78a9a85730e1c4c442b78a5636bc35581e280db06c422a83af0b163b3c28b87490f4202ec4de810b00ea02fc4af80210e1e01b401c42b5872612e2159c29d1be5027e064801c8093027c02442b183e220b2157c1f110550ab610688028557257c03a41cb819a03e2049c3f30125059e2b08038809f016c01081cd039606d402781670071076626c81d90a8101d622a8749088e2ad44de83af083a01d2154c3871115039672680e480ff18b403f40c188960302084c3e90211001e2fe800684cf09e413341d18b4e0742012c4410049050614e814082530a3c094403d850a00f2146c28d05220a3c46142a5885e09f402c42a384fa22720e1c74d0cf6070a14cc42d1091079616082bf03c90a56421820d10810a2e26c82bd06350a0602d8d5684f7231c2b9803881cb38540724265885a0992013c51d004d09de28e806e84eb0e1c0174271874e0edc0e4405d8bf60172137c4490b7902ce0ac80b31aad09b60e684a5038d099e140888684cb0e14017425f8bba08942f04143886e050a129c24300422ada118c57d046101c61c683dd00e238d2128c2390ded093e21c800c849b034c0794247885e221a117c42b10fd04ce099893a815f08bc057801c82df17ec0d8816e82af10fc0ab424585221bec3678706848710341ae42398a12140c01c422f845e0072119c571068d05ee1aa817b06b108c61678ac8845f013c637422d8b5e288a115c37f155d089e3a48455137a0ebc085858b07c6257c0b4422382421cda044c15901123b72106c27913f5082e383864f0f49081e08f820684130e3421a8264840f046c00e407f8d6201fa0ffc07f0c49037e31686b101be282c06985a90c49076e31681da83d710b444b40218a0e140401c40038bda000c01085f283cb07940f541f7915629dc457413b8bfa3692024c13b009107ce09d863e83d704ec23341e982761c2a0f2c13b0c89078609d863c83bb0a0405240c18c5a1ac431385a30181056e6498d6b02b5076e0c980de83af059410a41558d721bec39f82a702aa176451f41d58122039a021c5710085070e76787a1137a0ebc28b80bb0216162c0e141d1840212e20e7c3891d1d068e1c68a1a832b0e4c392418f8b96181209dc18f0efd00d622382eb006a0f8c09d837e831f06542158779085e1e0c0c7842d0eea075c3b64195832a063e0c78780832b1db40ca8787039e1dec76c81a2839f1db40ca87870ea610fc0e7866d0345073e15882ad0b1616b43b481110cfa1b8c1e9418f831e0fdc3b841958ea6063c0e7877b087a17dc0ca41cf887a17dc15882af0ea604c414d86410e9a1bf430e85c90ebe07441e887748387105c32d419585620abc098869d053606520c7c18f0ef61dfc0e7842d085610bc3ba87790f0617e40e140ef819a03ba0e8c517019a05e20e7c77f039e10f40ed8752839f1db43c381f10eae3a340d1c1ef0ebd063e3b6877f08761d4c0c787690346076c3c3829f03aa1e0c14782b1055a0744529844f039e042c37d86e1079a162c74c876304821e043168b7c83b717dc0e841a38efe0ac415681a3079a1b9c327875303ba1db20d1c76d0efe10bc3c1842b0ef210b43ba81db0eda1dfc217878308561de42c88769006e1d8c12087530efe1db4216842b0ef21dd4217878303461eac35e86b707fe0e1c3b841dd8efe10ac3bc842d0eea10bc3c181a30876063c1478769006e1d8c4f181db8f02))) (q (q (ReplayFast.packedGroup 6 0xa6c16581c900b6162c111883680ef01dc07f4043850e17e4050804280ef07c443f8081005603642b8888900e210ac14d843f089e0b2c52986fb0e02162c08586d90e6e21ac33f888100ea03942f782db10f601dc43e84d706310366215808101b1018622a874913ee05a40db81b9030205fc030814f031d0366444899b110a0a6c1658ee714a6162c435810b0e6d033e14e80e2810307c443f802b006a266c2158035087e113c37d86e1110a0204440813f10d6015c40d40818ed610fc215844f0dfa1b740e988d7019e21ac43e82930f52294c086887b009313f40244035854218b42b8892501b202042058629135217ca015c02b0ffa04ec09c843f0056297c41f882f14b6204c0e28035105904ee09c843f005620bc52d80a5022a20ca09cc83d005700ac07f4123910a056c43f402b805607c444340ff83e22012015c0ff03e20804015888881ff0b640f88ed9040103d60f281d71155038e0be88c081c30b64408405783f2050402b8376819710bc41e40c7852604440c4840114a502f60888128814307e4468814f026a0692045c5fb05421e2c14280b5011609740b7408b850a06c405a80a900f20734136808b0039015e08580a0800b001401c402b887e00b402b802a815b229c33f886e815306dc0628325015a361a045c0c90275021e456867d10ed0206316821080f306c4142816280db16ec2db81ce80cb0e1c4c8405b905a20ec043883480af0e046a181c280a3022c0c540478bf60672022c42f101d00be0178079004900e621788ac805f00940f78045004a20140238051132e00bc4cb8395052e10fc2d5807708a21bec3a48137021608b41f182ed0072016c0d9814f003a022c09740398b56231c23580390a3e038c13d85ef09be1a6201cc5ab088e231c315826104ae098c387827b00722a0c2f740518ae2050c0408995005f01dc0178888808f0094022880507120144002822f008e18c402b8071133e09d44c54057804e348c1c38992808f0e541c485710872015c06580c7029e02a400e8219008e3212028c29700a201944ce839500da02e643f807187e621ea036c5ab0bf60c841c48447118e294c3d4810b017608b412183e102f201b4075827b0842038c05485ef02f626e2032c5ab0bf6111c4638575071a019405c86f100e208c405e8038810318b40c84045804a011403cc1ef110101160128079008a07bc040809d910a0fdc43d4081804a18d414b843f110e221421787a9089e1c04326887b070e020443e84f903b102061c48d22808b011402ec1ef0049015e22385f9087201740704045804a01e40228057004901de1c282b880af050c1178297087e221443e887f070a0f441fa81570e021b64326887b0516076403b84fd105e206c0cb8056808b221402283f501fd0116022809d111208bc13b4079804a07bc402406d888e0e2476a40258026210200cc5370a7a01e2009c0190026009442287ff051a10fc13e842f0c02085c0df88490272205405a83890176075201ac2450da206f2012c1a10032004c3ff8845006a009403689470f66056446e406d8342006400987ff108a0094036828f04fa10fc21780a5037e114c09c867d021602ec4b18961072204142ba86f104a204ba036c1a10b56006400987ff108a009401a843f085e06fc229810b02920f8c1d5805711c1009601a8025108500d621f842f007e042c0df8452804b0a3c2178025109a0fa452b40258b5600941f9821f087e10bc0df845302160f8c1d5805711bd009610f828f087e10bc52982a50216089411083e3075632b2009c1a1003210bc12c843f004a0a3c01a87b3002610940488ef1021606fc09b403584b20094126802503e2093c1f9891c804b10fc48d815112a100660d0822b10a608cc08b807f04660a643ff8177004a0a3c21f813105321d6c425884d10aa212409183e9071604242fb8043146a294c00c8a9d1c161bf407a8055021e164c2cb8519012e1b7c0364025804a0a3c21f807f04660a6442a884910860e141e8808100f62b6437d810b0a2e162c3a4803482ef10fc09882330f6225544a9838507a21bec37e87490dbe05dc4ac85f7053626f456c86370f42042c02a858b0a2e146c28c803512ae25041f4838b0b26043c0218e0b01ea025c0364035918e00d412941778ae218b40bb81911481048e42a867f108500962b8828703f219c42d98123137e085401285ee84b309cc45f4251810a02ba127c43f085e113c37e8d43005a20a2126c1f1124108ae10d88448343211410d81a11029065e0cb868c81cb01bc07287a8843707c4414403189f600c2100c887105e21fc440802d1ad604220ffc98d07e20fbc4c741c987e207220f2c3e907e2228a07fc14310fd03c61c880ff01e2139a0ebc3f107ea22820e7c251007103ce21c850b01e507262c682ca835b10b444d41ab8856228a0cac599069a1b9416341878aea28941d185f30bda07f42af4063886a018a0a3ca2f000e08e209ec29f0b5a046608c8e4280d701ac1bc400f8bf203e46a780c9001d04ce16488f4822702d42858439022503f60628eea81e70a1c55b814681c30c8407040e58176067a070c133088e0e240bc851501ca0bb40d540cf819e13fc282824d01c215a40ca40cf88722a84291824f0af2149c0794045850e112421c85f906420e2402e8133018e032c054801d0dd2) (ReplayFast.packedGroup 6 0x10dc05381a70512036a009c011087e004c1e886fb08aa10b41c28a390176002408980f90042215c01488650e9600de746886880531d2400480f910ae19f443081b1051200a443481a30696216c138885f07e605aa010c009085a0e1451c80bb01f210fc1e886fb05120a3c038800d004218cc2018045007600dc0448159029e03a41094037887e0f4437d84550e920e14216882715b205a415581f6804300240068a39017603e40d884550e9215c400d882715162b644fb81690a2e162c130895f009a00ec207837f029e2a84392818d0041004e004811310ba004c01280570092227c03f889b07e2010c43681f9006e0a7c53d80a3021608d403dc0dd036a0252024c08d0cfe1d3c43686b7006e042444a401380120034007889f10da19fc44b8083103d0046400801103de004a008c0090022203c13e8049100e029421e80799d1a2042024c1b1016a355c3fd4011801206c40b8800d001e201c024881110060e1451d807b0b1e166428b80cd101a20240f1801b009500362fd82a100e21e2c006809b09ea141c0b280111a9901de37d86fd08aa350c03489eb0396221a031c387012500d62fd8449071a052408d811f006a018a038c0b100f100be1df802e80df169415a405b804a24fa02cc1bb0011015e101802e807702ac0d94031915a21dc45a80571149007e2a88a10803310bc00c4015802a0422004c01f105e002406680c48057193c156401f8012033402d401d94c6227444f803b11350026004802b003d002602c843f005600740048859105e09fc0188071022a21f405283d1110e1bec3a4806f013901c621f888900ee21f4038888702a221ea03bc43f085a0e141e88ad90df61d240d189bd078a2202038c5f901de2204032c3ef10f500c6004802b10b220bc13f8059087e00c443e80a507a2221c37d87490d4e019403788851036096c0f3866d10d605cc2c5829303ea08f4114406f8382074404040658056016421f803110fa0f4437d801d111211540d18881041e01a2018c115001200ac42c882f04fe22240328031110d019601585f900ca0e1c43d406580b200ac444829b087e00741ff86fb0e92115409b810b01de206c44089d300d10166402802b8056016a01ac13500ed00ae01a802b00c900b610583d0805700d421f8009005a07c4065882b00b200ac228402d805a00742fc81f101de20dc1f78830809310b4403402d806a027c0f8805907fe00ae1c38830803b0074015801f818a20ba00ec02b017200ac43f802b045e0074402843f089e1bfc32586fd1a86074c0048859105e21f4016801f0cda35d42c5862d110a15442ef881b047a096c435401f805620bc117843f089e1bf43b5800910b21b7c36e86fb0e9222243d089bd10f613f415e81030092101c07b83a4803b00ac117801d003e232408a899f0536262c1f783871332067c31b401f803a00ac038401d81520cac015822f0ed621fc4028131087e03b437d874908aa045444485f7053601bc3d089bd075e039428c80550b1622041c58069021e382c00e8097063e007c0f940bd847602f2032c43f013e07c441983d100b31bec38387490c9e114c1068064805700d402c81f100550196085806480b3016404f40c583da211202cc059085607c441a4059851e10fc13c8a5300b2042c11d8064813f0024157406580b601944e982b0803b047414e8119003901de21a8427064a018a034c889069a21aa030c23b048221d202dc1ef0435015e0888194805b00b444340098012004c0f68009002607bc4174045877e03d40228a53022221d40e48878808b100421581ab031221ba01ac1f10ff900260048057006a002402d880d00c20114407803b01c1018603487fa80b7201401ac009006a015e0ba806100b601dc2ba8057024a03c408b4061820a15d40c780c902fe34d40ef82611449016e0488ef0806b00d40f8805b102500d60308009087e031401b8247013e002402d80c503f200dc14e88cf0df61bf43c88d4305b200d2062c0610143221443580431101027e0ff844e810321ac33e888080c3016c030806583e2204a030c0090286016c41788f7005a1d1435b8247087e0274227405b80120414048806100d201dc02d81f1087e01943ae845280ef07e40be89cf11a2057c00e80c5036e09aa02dc247087e01dc02d812f02160204016873f0e9204dc14989770e4225e2040c9a30e42269202dc6fd00b6350c01689a3022225ea03bc937125a010c4994069820a15ec20189bb06fa08743d3818f0c6609840fe81fb02c2034c03480fd013d01860488009087e04140a180cf025e042c030845303e2019606581bf10790186004814300b618d41c6843f020a091c228844f00c2019414180770f4e0ee427383a680ef152c2be856b0c0a1cfc3a48137137a0a4c4be844903b5018649b83f71261016e21f86fb0e92114c09b829310d5015e104811680870fc40634035805a269a004c0770ffa002403b802b906a0fcc4184009887e01dc0158835085603b437d874908aa00242b88035008620fc416829b05962a744de87a1069a0d2c2c58517021602ec41b8075017e0bb453f85ef1ce2066c5478060801310fc03b883501da1c1c32786fb0dc21a9c215883b00b620fc4178813001220dc06380571059002651a80bb051e235c224882d001208fc12582b680b701dc41d88350856)) (q (ReplayFast.packedGroup 6 0x400c400383e2005a000c0010022005a000c00f0002000c00984f9003d000e0078e8d0002005400d801f00fa005c13e8a170da21cfc107801c80030004048800a8003001405a83890642039c0668001088e001c004847305d60dd445d84cf098606a40014009816a09741c48147047202d40118356800f00141c480b50002111c12e800f08da11d400380090a2618d401084e11a6e14fc6944009800a0e2405a80e7019a00042fe825d0726002423a8447007616941ee824306e20484103800d011e000a002c03b016a00940668389000a02cc00140258712039c0958051072a29241c8840d0e86019c4d840058076040407d8051000a039a011ceb31571000e00181328043000c0b6401f800622c200ec00310e5006e001880a8033000c41c40178006220a00ac0031165004e00188988017000c41040018006220c00180331162000c4318001000609f4454880b001621ca008c003058100060018001006603441604001800600044ba81f1002207bc493805b02ba23a2000c013000607bc42780cd00020afa009c003115222cc405814510e50046001896f118a19fc4b2400f800600ca006c3ab00d635f2005c443017900261908e52800b00ec06f40038012000c402843f000a002c0068247110e099c0ee887d001e220400880470245004601a887f00c621ea007c01500ca21fc2278099145d003600580050006201421f800905123a3442282970182044c442887d085a0e141e881570df61c0437f87490c9a192c09b810b001a220404e887b09b2076427a800f04be177440d886b0b160a7c1378585046e04642928166801f152c2a88617086e21fa006c43f0012044c43e83d10dfa1b7c21680c1110a0efc1f880a1004221fc00f887a801700140018805087e222414d800b048e221c133887b070e041c31b400b91120024005884504ca044c43e400b80120a24444829b087e06c40b8887d085a0e141e88ad90c6e055c37d858b0a2e02ec3a486a113ee01dc4de886b04c22204085858f00ea02fc44282ed005100160018805087e002442c8285000a003c43e838507a21bec37e87491a86002c44380a509f209246ea81370a96042c74680570cfa21ac01f83a3110a0cb443f400b887e003c43e83d10df61d2442c8009001a01fc012802f01420a5c14f81370216002a007c859001202d4045802500ae0a5c0898247071201943d48a530176042c08880eb10d60a7c0368e98800b00240018859050a201421f88890536001412386310022003c43e83d10df6115435080691102020c113400f8006002442c8285100a222414d8005048e18c40078011911221640128057005e009c0e483e9110a061c43f400f8006002405a81b11aae206a002c0031112201421f800901e621f413283d1108a1bec007845510d61d2c03488851102006c113400380060044002842f0026005c0f78852802f00740048003002200140098a63016a097452f842f04f218c41c481531122006400b80388027000c00880050012004c21681130055004e0048289085a1014214828f087e04c413c81b102e229ec009889f008203540d6806110da1e9409481f5017a1aec08581eb0296112471a85070331004e00481b102e229ec216843f04f2072c43680bd041a07ac0d186b8800b10fc009802d000a07bc42981dd109100160168013000a008c1c381ef108d008e147843f04f2080c0048a3903de114405d88530e0e205402981bf0046193c428813709ea0a5408580b7027a16b476f80ae805b004c002801d9d1a0022002c01d03de214c0028854803b09e4004801d00330e1c44980191121007621f8a3908a202ec383864f041a000443b800510f1004e147843f0012004c74680c1022607bc424802d10a1004e0048289051e10fc13c820300b2004c089802b070a0f4451c81ef0df61bf438087070eb621543a4864f102a279c56c8a8b026e1eac14a88510b1612dc28c85350a62042c0c28073003a060c4268447032500ae0f7884880270024144828f087e09e402c81d3036205c40e58013070a0f4451c86fb0dfa1c04383874908aa193c09b87ab041a01843b3887910322b6454589f702d206040bf858b096e146429a853104c2007443880298ac601bc027401d8bee015409883c9021e164c320831d018619940d781e903c20954161814d040a125a009c43f04f2227c436824505521142008c003002207bc3ff4011801209e4008880f00f210f40528807019a0e243fd80b503a9004603c81b102e2201c21e83d10e0e072c015400b80f63a62001c011087e004c00183d10dfa350c02f886700ba10fc1e886fd1a86017c37d842d070a0024746800908aa1d2451c80bb116a2a2c35081690a2e021c041804a8007004c00880090006219c02e8037000b09f4217843f0032049a001c0130022017400480031d1a002403881b1050a007405a8d5d04da09740e3800b056603341c4804302ca039c06b8085025a04ac1cb80ae8007002401e8e8d0c6200a4001803114be0014531400380123a341c38893000622741518018800700f40d88285016a010c1368d5701ae1594001403180123a3421f845100622a2c28b8043054609144364043819a06c405a83891aae2572018c8af0106209a014c009050a10fc1df818714be00c405681bf021219f40aa86fc8027004c02e40218512) (ReplayFast.packedGroup 0 0x6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25950 : (runProg 6 (evenMask 217) (s25950,get4 s25950 0) p25950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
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
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6025 := (m.poolC false [3, 63] [12] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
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
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h20 h24 h56 h64 h72 h76 h80 h92 h100 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u76 (R u72 Z808 72) 76) 80)
  have u78 := (R u80 (R u76 (R u72 Z814 72) 76) 80)
  have u96 := (R u80 (R u76 (R u72 Z820 72) 76) 80)
  have u112 := (R u80 (R u76 (R u72 Z821 72) 76) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25950 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z5060 u14 14) u78 78) u79 79),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u93 Z1293 93),(R Z6060 u92 92),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2298 45),(R Z6864 u108 108),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3158⟩,⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z5142 u14 14) u78 78) u96 96),(R (R (R Z166 u8 8) u12 12) u20 20),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨(R u29 Z1507 29),Z6264,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2522,(R Z7539 u108 108),Z2522,Z2522⟩,Z3467⟩,⟨⟨(R u76 Z499 76),(R (R Z5380 u20 20) u100 100),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1827,(R Z6518 u92 92),Z1827,Z1827⟩,⟨Z2769,Z7770,Z2769,Z2769⟩,Z3761⟩,⟨⟨Z969,(R Z5669 u100 100),Z969,Z969⟩,⟨Z2030,Z6654,Z2030,Z2030⟩,Z2994,(R (R Z4179 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z5083 u14 14) u20 20) u78 78) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1368,Z6108,Z1368,Z1368⟩,⟨(R u109 Z2324 109),(R Z7008 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3242⟩,⟨⟨(R (R Z268 u8 8) u14 14),(R (R Z5172 u14 14) u78 78),(R (R Z268 u8 8) u14 14),(R (R Z268 u8 8) u14 14)⟩,⟨(R u93 Z1594 93),Z6362,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2553 113),(R Z7590 u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3547⟩,⟨⟨(R u76 Z548 76),Z5424,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6552,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2828,(R Z7801 u108 108),Z2828,Z2828⟩,Z3830⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5740 u96 96),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2156,(R Z6688 u64 64),Z2156,Z2156⟩,Z3024,Z4316⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5102 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1426,Z6162,Z1426,Z1426⟩,⟨(R u45 Z2394 45),(R Z7250 u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3323⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R (R Z5225 u79 79) u100 100),(R (R Z322 u8 8) u39 39),(R (R Z322 u8 8) u39 39)⟩,⟨Z1730,(R Z6400 u64 64),Z1730,Z1730⟩,⟨(R u49 Z2591 49),(R (R Z7698 u92 92) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3620⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5521 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1957,Z6584,Z1957,Z1957⟩,(R (R u56 Z2861 56) u64 64),Z3874⟩,⟨⟨(R u24 Z1111 24),Z5976,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2197,Z6766,Z2197,Z2197⟩,Z3047,Z4422⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5121 u14 14) u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u93 Z1489 93),Z6212,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2497 49),(R (R Z7382 u64 64) u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3375⟩,⟨⟨(R u72 Z392 72),(R Z5333 u20 20),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨(R Z1786 u39 39),Z6438,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R (R Z2675 u100 100) u120 120),Z7739,(R (R Z2675 u100 100) u120 120),(R (R Z2675 u100 100) u120 120)⟩,Z3716⟩,⟨⟨Z924,Z5553,Z924,Z924⟩,⟨(R u103 Z2008 103),Z6618,(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2973,(R (R Z4136 u14 14) u78 78)⟩,⟨⟨(R Z1196 u88 88),Z6012,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2238 u108 108),Z6839,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3078 u64 64),(R Z4568 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z5067 u14 14) u78 78) u79 79),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1322,Z6070,Z1322,Z1322⟩,⟨(R u45 Z2312 45),(R (R Z6868 u64 64) u108 108),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3195⟩,⟨⟨(R u76 Z175 76),(R (R (R Z5147 u14 14) u78 78) u96 96),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u93 Z1535 93),Z6272,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2526 49),Z7543,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3493⟩,⟨⟨(R Z510 u78 78),(R Z5389 u20 20),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1831,(R Z6528 u92 92),Z1831,Z1831⟩,⟨Z2779,(R Z7776 u108 108),Z2779,Z2779⟩,Z3765⟩,⟨⟨Z979,(R (R Z5708 u96 96) u100 100),Z979,Z979⟩,⟨(R u103 (R u72 Z2060 72) 103),Z6662,(R u103 (R u72 Z2060 72) 103),(R u103 (R u72 Z2060 72) 103)⟩,Z2998,(R Z4254 u20 20)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5088 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1382,Z6130,Z1382,Z1382⟩,⟨Z2329,(R Z7035 u64 64),Z2329,Z2329⟩,Z3261⟩,⟨⟨(R (R Z273 u8 8) u14 14),(R (R (R Z5178 u14 14) u78 78) u112 112),(R (R Z273 u8 8) u14 14),(R (R Z273 u8 8) u14 14)⟩,⟨Z1659,Z6370,Z1659,Z1659⟩,⟨(R u113 Z2557 113),(R Z7605 u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3574⟩,⟨⟨(R u76 Z593 76),Z5440,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6560,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u103 Z2832 103),(R Z7816 u64 64),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z3849⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5771 u100 100),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2171,(R Z6698 u64 64),Z2171,Z2171⟩,Z3030,Z4334⟩⟩,⟨⟨⟨Z87,(R (R Z5106 u14 14) u78 78),Z87,Z87⟩,⟨(R u29 Z1468 29),Z6178,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2420 109),(R (R Z7277 u64 64) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3331⟩,⟨⟨(R u72 Z332 72),(R (R Z5261 u79 79) u96 96),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1735,Z6414,Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R (R Z7713 u92 92) u108 108),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3639⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5526,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1964,Z6594,Z1964,Z1964⟩,Z2942,Z3880⟩,⟨⟨(R Z1143 u88 88),(R Z5988 u92 92),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2205,Z6796,Z2205,Z2205⟩,Z3054,Z4464⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z5126 u14 14) u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u93 Z1493 93),Z6228,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R Z7396 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3413⟩,⟨⟨Z406,(R (R Z5347 u20 20) u112 112),Z406,Z406⟩,⟨(R Z1791 u39 39),(R Z6448 u64 64),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R (R Z2679 u100 100) u120 120),Z7745,(R (R Z2679 u100 100) u120 120),(R (R Z2679 u100 100) u120 120)⟩,Z3725⟩,⟨⟨Z930,(R Z5614 u100 100),Z930,Z930⟩,⟨(R u103 Z2013 103),(R Z6628 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2979,(R (R Z4143 u14 14) u78 78)⟩,⟨⟨Z1200,Z6020,Z1200,Z1200⟩,⟨Z2243,Z6846,Z2243,Z2243⟩,Z3089,Z4600⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5072 u14 14) u78 78) u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1353,Z6082,Z1353,Z1353⟩,⟨(R u109 Z2316 109),(R Z6882 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3206⟩,⟨⟨(R u76 (R u72 Z184 72) 76),(R (R (R Z5155 u14 14) u78 78) u100 100),(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨(R u29 Z1557 29),Z6280,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2530 49),(R (R Z7551 u64 64) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3500⟩,⟨⟨Z531,(R Z5415 u20 20),Z531,Z531⟩,⟨Z1835,Z6536,Z1835,Z1835⟩,⟨(R Z2783 u120 120),(R (R Z7781 u64 64) u108 108),(R Z2783 u120 120),(R Z2783 u120 120)⟩,Z3780⟩,⟨⟨Z984,(R (R Z5715 u96 96) u100 100),Z984,Z984⟩,⟨(R u109 Z2116 109),(R Z6672 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3009,(R Z4265 u20 20)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5092 u14 14) u78 78) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1407 u92 92),(R Z6142 u108 108),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2335 45),(R (R Z7127 u64 64) u92 92),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u72 Z285 72),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6378,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2577 49),Z7625,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3585⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z5454 u96 96) u100 100),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1937,(R Z6568 u64 64),Z1937,Z1937⟩,⟨(R u56 (R u24 Z2844 24) 56),(R (R Z7829 u64 64) u108 108),(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩,Z3855⟩,⟨⟨(R u93 Z1070 93),(R Z5845 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2182,(R Z6710 u64 64),Z2182,Z2182⟩,Z3034,(R Z4377 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5112 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1475 29),(R Z6192 u92 92),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7319 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3341⟩,⟨⟨(R u103 Z345 103),(R (R Z5317 u20 20) u100 100),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1756,(R Z6422 u108 108),Z1756,Z1756⟩,⟨(R u113 Z2615 113),(R (R Z7726 u64 64) u92 92),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3645⟩,⟨⟨(R Z905 u20 20),(R (R Z5532 u96 96) u100 100),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1969,(R Z6602 u108 108),Z1969,Z1969⟩,Z2962,Z3946⟩,⟨⟨(R Z1147 u88 88),Z5996,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2212,(R Z6805 u64 64),Z2212,Z2212⟩,Z3061,Z4488⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5132 u14 14) u78 78),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1497 93),Z6242,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2510 113),(R (R Z7521 u64 64) u92 92),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3424⟩,⟨⟨(R u65 Z447 65),(R Z5357 u20 20),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1819,(R Z6500 u92 92),Z1819,Z1819⟩,⟨(R u113 Z2719 113),(R Z7751 u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3733⟩,⟨⟨Z934,(R Z5644 u112 112),Z934,Z934⟩,⟨(R u103 Z2022 103),(R Z6636 u108 108),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2985,(R (R (R Z4151 u14 14) u78 78) u100 100)⟩,⟨⟨(R u56 (R u24 Z1216 24) 56),(R Z6026 u64 64),(R u56 (R u24 Z1216 24) 56),(R u56 (R u24 Z1216 24) 56)⟩,⟨Z2248,Z6850,Z2248,Z2248⟩,(R (R Z3103 u92 92) u108 108),Z4672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5076 u14 14) u20 20) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1357 u92 92),Z6092,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2320 109),Z6951,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3211⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5160 u14 14) u78 78) u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1568 29),(R Z6292 u64 64),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2549 113),(R (R Z7581 u92 92) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3506⟩,⟨⟨(R u76 Z541 76),Z5419,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1839,(R Z6544 u108 108),Z1839,Z1839⟩,⟨(R u56 Z2789 56),(R Z7795 u64 64),(R u56 Z2789 56),(R u56 Z2789 56)⟩,Z3799⟩,⟨⟨Z1018,(R Z5732 u96 96),Z1018,Z1018⟩,⟨Z2136,Z6680,Z2136,Z2136⟩,Z3018,(R Z4280 u20 20)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5097 u14 14) u78 78) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1411 u92 92),Z6150,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2363 109),(R (R Z7157 u64 64) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3318⟩,⟨⟨(R Z298 u78 78),(R Z5208 u79 79),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6390,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2587 49),(R Z7689 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3614⟩,⟨⟨(R Z748 u16 16),(R Z5464 u100 100),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1947,(R Z6576 u108 108),Z1947,Z1947⟩,⟨(R u56 Z2852 56),Z7844,(R u56 Z2852 56),(R u56 Z2852 56)⟩,Z3861⟩,⟨⟨(R u93 Z1083 93),Z5958,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R Z2186 u108 108),Z6738,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3042,(R Z4383 u100 100)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5116 u14 14) u78 78) u96 96),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1485 93),Z6200,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2492 49),(R Z7361 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3355⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R Z5324 u20 20),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1763,Z6430,Z1763,Z1763⟩,⟨(R u56 Z2645 56),(R Z7734 u108 108),(R u56 Z2645 56),(R u56 Z2645 56)⟩,Z3656⟩,⟨⟨Z920,(R Z5541 u96 96),Z920,Z920⟩,⟨Z1974,Z6610,Z1974,Z1974⟩,Z2969,(R (R Z4132 u14 14) u78 78)⟩,⟨⟨(R u24 Z1158 24),(R Z6004 u108 108),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2232,(R Z6829 u92 92),Z2232,Z2232⟩,Z3068,(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),(R (R Z5137 u14 14) u78 78),(R (R (R Z162 u8 8) u12 12) u20 20),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨(R u29 Z1501 29),Z6256,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2515 113),(R Z7530 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3460⟩,⟨⟨(R Z483 u12 12),(R (R Z5373 u20 20) u100 100),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1823,(R (R Z6508 u92 92) u108 108),Z1823,Z1823⟩,⟨(R u56 Z2748 56),(R Z7762 u64 64),(R u56 Z2748 56),(R u56 Z2748 56)⟩,Z3756⟩,⟨⟨(R Z959 u20 20),(R Z5660 u96 96),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u103 Z2026 103),(R Z6648 u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2990,(R (R Z4163 u14 14) u78 78)⟩,⟨⟨(R u93 Z1281 93),Z6034,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R Z2265 u12 12),(R Z6855 u64 64),(R Z2265 u12 12),(R Z2265 u12 12)⟩,(R u109 (R u93 Z3141 93) 109),(R Z4708 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5061 u14 14) u78 78) u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1307,Z6062,Z1307,Z1307⟩,⟨(R u45 Z2299 45),(R Z6865 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R (R Z5143 u14 14) u78 78) u96 96) u112 112),(R (R (R Z167 u8 8) u12 12) u20 20),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨(R u29 Z1509 29),(R Z6266 u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2523 49),Z7540,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3488⟩,⟨⟨(R u76 Z500 76),(R (R Z5381 u20 20) u100 100),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1828,(R Z6520 u92 92),Z1828,Z1828⟩,⟨Z2770,Z7773,Z2770,Z2770⟩,Z3762⟩,⟨⟨Z970,(R Z5671 u100 100),Z970,Z970⟩,⟨(R u56 Z2042 56),Z6656,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z2995,(R (R Z4183 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5085 u14 14) u20 20) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1369,Z6114,Z1369,Z1369⟩,⟨(R u109 Z2325 109),(R (R Z7021 u64 64) u108 108),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3258⟩,⟨⟨(R (R Z269 u8 8) u14 14),(R (R Z5175 u14 14) u78 78),(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R u24 Z1611 24),Z6364,(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2554 113),(R Z7596 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3550⟩,⟨⟨Z554,(R Z5433 u100 100),Z554,Z554⟩,⟨(R u109 Z1905 109),Z6554,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2829 103),(R (R Z7802 u64 64) u108 108),(R u103 Z2829 103),(R u103 Z2829 103)⟩,Z3842⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5741 u96 96),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2157,Z6690,Z2157,Z2157⟩,Z3026,(R Z4326 u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5103 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1437 u12 12) u20 20),(R Z6166 u64 64),(R (R Z1437 u12 12) u20 20),(R (R Z1437 u12 12) u20 20)⟩,⟨(R u45 Z2395 45),(R Z7258 u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3324⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R Z5234 u79 79),(R (R Z323 u8 8) u39 39),(R (R Z323 u8 8) u39 39)⟩,⟨Z1731,(R Z6408 u92 92),Z1731,Z1731⟩,⟨(R u113 Z2602 113),(R (R Z7704 u64 64) u92 92),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3632⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5522 u100 100),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1961,Z6586,Z1961,Z1961⟩,(R u49 Z2895 49),Z3875⟩,⟨⟨Z1114,Z5978,Z1114,Z1114⟩,⟨Z2198,Z6770,Z2198,Z2198⟩,Z3049,(R Z4430 u100 100)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5122 u14 14) u78 78) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u93 Z1490 93),Z6214,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2498 49),Z7390,(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3382⟩,⟨⟨(R u80 (R u72 Z394 72) 80),(R (R Z5335 u20 20) u112 112),(R u80 (R u72 Z394 72) 80),(R u80 (R u72 Z394 72) 80)⟩,⟨(R Z1787 u39 39),Z6440,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2676 u120 120),(R Z7740 u64 64),(R Z2676 u120 120),(R Z2676 u120 120)⟩,Z3719⟩,⟨⟨Z926,Z5566,Z926,Z926⟩,⟨(R u103 Z2009 103),Z6620,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2975,(R (R Z4139 u14 14) u78 78)⟩,⟨⟨(R Z1197 u88 88),Z6014,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z2239 u108 108),Z6840,(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3079,(R Z4578 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z5068 u14 14) u78 78) u79 79) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1323,(R Z6074 u108 108),Z1323,Z1323⟩,⟨(R u109 Z2313 109),Z6876,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3196⟩,⟨⟨(R u76 (R u72 Z178 72) 76),(R (R (R Z5148 u14 14) u78 78) u100 100),(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨(R u29 Z1554 29),Z6274,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2527 49),Z7544,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3495⟩,⟨⟨Z512,(R Z5401 u20 20),Z512,Z512⟩,⟨Z1832,(R (R Z6530 u64 64) u92 92),Z1832,Z1832⟩,⟨Z2780,(R Z7777 u108 108),Z2780,Z2780⟩,Z3767⟩,⟨⟨Z980,(R (R Z5710 u96 96) u100 100),Z980,Z980⟩,⟨(R u45 Z2084 45),Z6664,(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2999,(R Z4255 u20 20)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5089 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1383,Z6134,Z1383,Z1383⟩,⟨(R u45 Z2330 45),(R Z7067 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3263⟩,⟨⟨(R u72 Z276 72),(R (R Z5180 u14 14) u78 78),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6371,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),(R Z7611 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3575⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z5441,(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨Z1924,Z6562,Z1924,Z1924⟩,⟨(R u103 Z2833 103),(R Z7824 u108 108),(R u103 Z2833 103),(R u103 Z2833 103)⟩,Z3850⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5776 u100 100),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2179,(R Z6700 u64 64),Z2179,Z2179⟩,Z3031,Z4336⟩⟩,⟨⟨⟨Z88,(R (R Z5108 u14 14) u78 78),Z88,Z88⟩,⟨(R u29 Z1469 29),Z6180,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7285,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3333⟩,⟨⟨(R u103 (R u72 Z333 72) 103),(R Z5313 u20 20),(R u103 (R u72 Z333 72) 103),(R u103 (R u72 Z333 72) 103)⟩,⟨Z1736,Z6416,Z1736,Z1736⟩,⟨(R u113 Z2612 113),(R (R Z7716 u92 92) u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3641⟩,⟨⟨Z883,(R Z5527 u112 112),Z883,Z883⟩,⟨Z1966,Z6596,Z1966,Z1966⟩,Z2946,Z3881⟩,⟨⟨(R Z1144 u88 88),Z5990,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2209,Z6797,Z2209,Z2209⟩,Z3055,(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5127 u14 14) u78 78) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u93 Z1494 93),(R Z6230 u64 64),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2507 113),Z7493,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3417⟩,⟨⟨(R u1 Z408 1),(R Z5349 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u103 Z1808 103),(R Z6494 u92 92),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R (R Z2680 u100 100) u120 120),Z7746,(R (R Z2680 u100 100) u120 120),(R (R Z2680 u100 100) u120 120)⟩,Z3726⟩,⟨⟨Z931,(R Z5633 u112 112),Z931,Z931⟩,⟨(R u103 Z2015 103),(R Z6630 u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2982,(R (R (R Z4145 u14 14) u78 78) u96 96)⟩,⟨⟨(R u24 Z1203 24),Z6022,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2244,(R Z6847 u64 64),Z2244,Z2244⟩,(R Z3100 u92 92),(R Z4604 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5073 u14 14) u20 20) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1354 u92 92),Z6086,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2317 109),(R Z6900 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3207⟩,⟨⟨Z194,(R (R (R Z5156 u14 14) u78 78) u100 100),Z194,Z194⟩,⟨(R u29 Z1565 29),Z6284,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),Z7559,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3501⟩,⟨⟨(R Z533 u12 12),(R Z5416 u20 20),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1836,Z6538,Z1836,Z1836⟩,⟨(R Z2784 u120 120),Z7789,(R Z2784 u120 120),(R Z2784 u120 120)⟩,Z3793⟩,⟨⟨Z985,(R (R Z5716 u96 96) u100 100),Z985,Z985⟩,⟨(R u109 Z2121 109),Z6674,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3011,(R Z4266 u20 20)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5093 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1408 u92 92),(R Z6144 u108 108),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2337 45),(R Z7136 u64 64),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u72 Z286 72),(R (R (R Z5186 u14 14) u78 78) u112 112),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6380,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R Z7626 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3586⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5458 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1940,Z6570,Z1940,Z1940⟩,⟨(R u56 Z2846 56),(R (R Z7831 u64 64) u108 108),(R u56 Z2846 56),(R u56 Z2846 56)⟩,Z3856⟩,⟨⟨(R u93 Z1076 93),(R Z5866 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z2183 u108 108),(R Z6712 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3035,(R Z4380 u96 96)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5113 u14 14) u78 78),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1476 29),Z6194,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7323,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3351⟩,⟨⟨(R u72 Z380 72),(R Z5318 u20 20),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R Z1759 u100 100),(R Z6424 u108 108),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u113 Z2616 113),(R (R Z7729 u64 64) u92 92),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3647⟩,⟨⟨(R Z906 u20 20),(R Z5533 u96 96),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1971,(R Z6604 u108 108),Z1971,Z1971⟩,Z2965,(R (R (R Z4123 u14 14) u78 78) u79 79)⟩,⟨⟨Z1148,Z5998,Z1148,Z1148⟩,⟨Z2215,Z6809,Z2215,Z2215⟩,Z3062,(R Z4496 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1498 93),Z6244,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2511 113),Z7522,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3427⟩,⟨⟨Z455,(R Z5360 u20 20),Z455,Z455⟩,⟨Z1820,(R Z6502 u92 92),Z1820,Z1820⟩,⟨Z2731,(R Z7752 u108 108),Z2731,Z2731⟩,Z3735⟩,⟨⟨Z936,(R Z5645 u112 112),Z936,Z936⟩,⟨(R u103 Z2023 103),(R Z6638 u108 108),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2987,(R (R (R Z4152 u14 14) u78 78) u100 100)⟩,⟨⟨(R u24 (R (R Z1222 u8 8) u20 20) 24),(R Z6027 u64 64),(R u24 (R (R Z1222 u8 8) u20 20) 24),(R u24 (R (R Z1222 u8 8) u20 20) 24)⟩,⟨Z2253,Z6851,Z2253,Z2253⟩,(R (R Z3104 u92 92) u108 108),(R Z4676 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z5077 u14 14) u20 20) u78 78) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1358,Z6094,Z1358,Z1358⟩,⟨(R u109 Z2321 109),(R Z6958 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3234 u64 64)⟩,⟨⟨Z244,(R (R Z5162 u14 14) u78 78),Z244,Z244⟩,⟨(R u29 Z1569 29),Z6350,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2550 113),(R (R Z7587 u64 64) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3517⟩,⟨⟨(R u76 Z542 76),(R Z5420 u96 96),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨Z1844,Z6546,Z1844,Z1844⟩,⟨(R u56 Z2792 56),(R Z7797 u108 108),(R u56 Z2792 56),(R u56 Z2792 56)⟩,Z3800⟩,⟨⟨Z1019,(R Z5735 u96 96),Z1019,Z1019⟩,⟨Z2150,Z6682,Z2150,Z2150⟩,Z3021,(R Z4288 u20 20)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5099 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1414,Z6154,Z1414,Z1414⟩,⟨(R u45 Z2383 45),Z7165,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3319⟩,⟨⟨Z300,(R (R Z5212 u79 79) u100 100),Z300,Z300⟩,⟨Z1712,Z6392,Z1712,Z1712⟩,⟨(R u49 Z2588 49),(R (R Z7690 u92 92) u108 108),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3615⟩,⟨⟨Z750,(R Z5467 u100 100),Z750,Z750⟩,⟨Z1950,Z6578,Z1950,Z1950⟩,⟨(R u56 (R u24 Z2853 24) 56),Z7846,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩,Z3866⟩,⟨⟨Z1095,Z5962,Z1095,Z1095⟩,⟨Z2187,(R Z6747 u64 64),Z2187,Z2187⟩,Z3043,Z4388⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5117 u14 14) u78 78) u100 100),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1486 93),Z6202,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2493 49),(R Z7369 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3357⟩,⟨⟨(R u72 Z386 72),(R Z5325 u20 20),(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1765,Z6432,Z1765,Z1765⟩,⟨(R Z2652 u20 20),Z7735,(R Z2652 u20 20),(R Z2652 u20 20)⟩,Z3665⟩,⟨⟨Z921,(R Z5544 u100 100),Z921,Z921⟩,⟨Z1975,Z6612,Z1975,Z1975⟩,Z2970,(R (R Z4133 u14 14) u78 78)⟩,⟨⟨Z1167,Z6006,Z1167,Z1167⟩,⟨Z2235,(R Z6830 u92 92),Z2235,Z2235⟩,Z3072,(R (R Z4536 u96 96) u112 112)⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R (R (R Z5138 u14 14) u78 78) u96 96) u100 100),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u29 Z1502 29),Z6258,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2516 113),Z7531,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3462⟩,⟨⟨(R u76 Z488 76),(R (R Z5375 u20 20) u100 100),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1824,(R Z6512 u92 92),Z1824,Z1824⟩,⟨(R u56 Z2749 56),(R Z7765 u64 64),(R u56 Z2749 56),(R u56 Z2749 56)⟩,Z3758⟩,⟨⟨(R Z960 u20 20),(R Z5661 u96 96),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u103 Z2027 103),(R (R Z6650 u64 64) u108 108),(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2991,(R (R Z4167 u14 14) u78 78)⟩,⟨⟨(R u93 Z1286 93),Z6046,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2266 u12 12),(R Z6856 u108 108),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u109 (R u93 Z3147 93) 109),(R (R (R (R Z5057 u14 14) u20 20) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z5062 u14 14) u78 78) u79 79) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1311,Z6066,Z1311,Z1311⟩,⟨(R u45 Z2300 45),(R Z6866 u108 108),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u76 (R u72 Z172 72) 76),(R (R (R Z5145 u14 14) u78 78) u96 96),(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R u93 Z1531 93),(R Z6268 u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),Z7541,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3489⟩,⟨⟨(R u76 Z501 76),(R Z5383 u20 20),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1829,(R Z6522 u92 92),Z1829,Z1829⟩,⟨Z2777,Z7774,Z2777,Z2777⟩,Z3763⟩,⟨⟨Z971,Z5695,Z971,Z971⟩,⟨(R u56 Z2044 56),Z6658,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z2996,(R (R Z4184 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5086 u14 14) u20 20) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1370,Z6118,Z1370,Z1370⟩,⟨(R u109 Z2326 109),Z7029,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3259⟩,⟨⟨(R Z270 u8 8),(R (R Z5176 u14 14) u78 78),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u24 Z1617 24),Z6366,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2555 113),(R Z7598 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3564⟩,⟨⟨(R Z564 u79 79),Z5436,(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u109 Z1906 109),Z6556,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u103 Z2830 103),Z7810,(R u103 Z2830 103),(R u103 Z2830 103)⟩,Z3843⟩,⟨⟨(R Z1038 u88 88),(R Z5750 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2158,Z6694,Z2158,Z2158⟩,Z3028,(R Z4330 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5104 u14 14) u78 78) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1438 u12 12) u20 20),(R Z6168 u64 64),(R (R Z1438 u12 12) u20 20),(R (R Z1438 u12 12) u20 20)⟩,⟨(R u45 Z2398 45),(R Z7264 u64 64),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3325⟩,⟨⟨(R u72 Z329 72),(R (R Z5242 u79 79) u112 112),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1733,Z6410,Z1733,Z1733⟩,⟨(R u113 Z2603 113),(R (R Z7705 u92 92) u108 108),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3633⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5523,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1962,Z6588,Z1962,Z1962⟩,(R u113 Z2921 113),Z3878⟩,⟨⟨Z1140,Z5980,Z1140,Z1140⟩,⟨Z2199,(R Z6772 u108 108),Z2199,Z2199⟩,Z3051,(R Z4452 u112 112)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5124 u14 14) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u93 Z1491 93),Z6218,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2499 49),(R Z7391 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3384⟩,⟨⟨(R u80 (R u72 Z397 72) 80),(R (R Z5341 u20 20) u96 96),(R u80 (R u72 Z397 72) 80),(R u80 (R u72 Z397 72) 80)⟩,⟨(R Z1788 u39 39),Z6444,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2677 u100 100) u120 120),(R Z7741 u108 108),(R (R Z2677 u100 100) u120 120),(R (R Z2677 u100 100) u120 120)⟩,Z3722⟩,⟨⟨Z927,(R Z5593 u112 112),Z927,Z927⟩,⟨(R u103 Z2010 103),Z6624,(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2976,(R (R Z4140 u14 14) u78 78)⟩,⟨⟨(R Z1198 u88 88),Z6016,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z2240 u108 108),(R Z6841 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3080,(R Z4580 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z5070 u14 14) u78 78) u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1327,Z6078,Z1327,Z1327⟩,⟨(R u109 Z2314 109),(R Z6877 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3201⟩,⟨⟨(R u72 Z179 72),(R (R (R Z5150 u14 14) u78 78) u100 100),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u29 Z1555 29),Z6276,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2528 49),(R Z7545 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3496⟩,⟨⟨Z524,(R Z5406 u20 20),Z524,Z524⟩,⟨Z1833,(R (R Z6532 u64 64) u92 92),Z1833,Z1833⟩,⟨(R Z2781 u120 120),(R Z7779 u108 108),(R Z2781 u120 120),(R Z2781 u120 120)⟩,Z3773⟩,⟨⟨Z981,(R (R Z5711 u96 96) u100 100),Z981,Z981⟩,⟨(R u109 Z2110 109),Z6666,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3005,(R Z4256 u20 20)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5090 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1386,Z6136,Z1386,Z1386⟩,⟨(R u45 Z2331 45),Z7087,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3291⟩,⟨⟨(R u72 Z277 72),(R (R Z5181 u14 14) u78 78),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6372,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2575,(R Z7616 u108 108),Z2575,Z2575⟩,Z3581⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z5443 u96 96),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨Z1930,Z6564,Z1930,Z1930⟩,⟨(R Z2835 u120 120),(R Z7825 u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩,Z3852⟩,⟨⟨Z1042,(R Z5787 u100 100),Z1042,Z1042⟩,⟨Z2180,(R Z6706 u64 64),Z2180,Z2180⟩,Z3032,(R Z4352 u112 112)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5109 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u29 Z1471 29),Z6182,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2456 u64 64),(R Z7291 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3335⟩,⟨⟨(R u103 (R u72 Z336 72) 103),(R Z5314 u20 20),(R u103 (R u72 Z336 72) 103),(R u103 (R u72 Z336 72) 103)⟩,⟨Z1737,Z6418,Z1737,Z1737⟩,⟨(R u113 Z2613 113),(R (R (R Z7717 u64 64) u92 92) u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3642⟩,⟨⟨Z903,Z5529,Z903,Z903⟩,⟨Z1967,(R Z6598 u64 64),Z1967,Z1967⟩,Z2958,Z3882⟩,⟨⟨(R Z1145 u88 88),Z5992,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2210,Z6798,Z2210,Z2210⟩,Z3056,(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5129 u14 14) u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1495 93),(R Z6232 u64 64),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2508 113),(R Z7500 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3420⟩,⟨⟨(R u65 Z434 65),(R (R Z5352 u20 20) u96 96),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u103 Z1809 103),(R Z6496 u92 92),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2682 49),(R Z7747 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3729⟩,⟨⟨Z932,Z5635,Z932,Z932⟩,⟨(R u103 Z2019 103),(R Z6632 u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2983,(R (R (R Z4147 u14 14) u78 78) u96 96)⟩,⟨⟨(R u56 (R u24 Z1205 24) 56),Z6024,(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨Z2245,Z6848,Z2245,Z2245⟩,(R (R Z3101 u92 92) u108 108),Z4652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5074 u14 14) u20 20) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1355 u92 92),Z6088,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2318 109),(R Z6916 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3208⟩,⟨⟨(R u1 Z195 1),(R (R Z5158 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1566 29),Z6288,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2532 49),(R Z7560 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3503⟩,⟨⟨(R Z536 u12 12),(R Z5417 u20 20),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1837,Z6540,Z1837,Z1837⟩,⟨(R Z2786 u120 120),(R Z7790 u64 64),(R Z2786 u120 120),(R Z2786 u120 120)⟩,Z3794⟩,⟨⟨Z986,(R Z5718 u96 96),Z986,Z986⟩,⟨(R u109 Z2122 109),Z6676,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3012,(R (R Z4276 u20 20) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5095 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1409 u92 92),Z6146,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2360 109),(R Z7144 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u72 Z289 72),(R (R Z5192 u14 14) u78 78),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6382,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R Z7629 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3591⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5459 u96 96) u112 112),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1943,Z6572,Z1943,Z1943⟩,⟨(R u56 (R u24 Z2847 24) 56),Z7835,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩,Z3857⟩,⟨⟨(R u93 Z1077 93),Z5954,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2184 u108 108),Z6721,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3037,(R Z4381 u100 100)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z5114 u14 14) u78 78),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1483 29),Z6196,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R (R Z7346 u92 92) u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3352⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R Z5320 u20 20),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨(R Z1761 u100 100),Z6426,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u113 Z2617 113),(R (R Z7731 u64 64) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3649⟩,⟨⟨(R Z907 u20 20),(R Z5535 u96 96),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1972,Z6606,Z1972,Z1972⟩,Z2967,(R (R (R Z4126 u14 14) u20 20) u78 78)⟩,⟨⟨(R u24 Z1154 24),Z6000,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z2229,(R Z6811 u108 108),Z2229,Z2229⟩,Z3066,Z4508⟩⟩,⟨⟨⟨Z139,(R (R Z5135 u14 14) u78 78),Z139,Z139⟩,⟨(R u93 Z1499 93),(R Z6252 u92 92),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2512 113),Z7523,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3428⟩,⟨⟨Z459,(R (R (R Z5368 u20 20) u96 96) u112 112),Z459,Z459⟩,⟨Z1821,(R Z6504 u92 92),Z1821,Z1821⟩,⟨Z2734,(R (R Z7753 u64 64) u108 108),Z2734,Z2734⟩,Z3739⟩,⟨⟨(R Z957 u20 20),(R Z5646 u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u103 Z2024 103),(R Z6640 u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2988,(R (R Z4155 u14 14) u78 78)⟩,⟨⟨(R u29 Z1255 29),(R Z6028 u64 64),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2254,Z6853,Z2254,Z2254⟩,(R u45 (R u29 Z3115 29) 45),Z4688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5078 u14 14) u20 20) u78 78) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1359 u92 92),(R Z6098 u64 64),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2322 109),(R Z6970 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z247,(R (R Z5163 u14 14) u78 78),Z247,Z247⟩,⟨(R u93 Z1590 93),(R Z6358 u92 92),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2551 113),Z7588,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3519⟩,⟨⟨(R u76 Z546 76),(R Z5421 u100 100),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u45 Z1880 45),Z6548,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨(R u56 Z2796 56),(R Z7798 u108 108),(R u56 Z2796 56),(R u56 Z2796 56)⟩,Z3823⟩,⟨⟨Z1025,(R Z5736 u96 96),Z1025,Z1025⟩,⟨Z2151,Z6684,Z2151,Z2151⟩,Z3022,(R Z4292 u20 20)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5100 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1417,Z6156,Z1417,Z1417⟩,⟨(R u45 Z2385 45),Z7207,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3320⟩,⟨⟨Z314,(R Z5213 u79 79),Z314,Z314⟩,⟨Z1723,Z6394,Z1723,Z1723⟩,⟨(R u49 Z2589 49),(R (R Z7696 u64 64) u92 92),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3618⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5514,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1951,Z6580,Z1951,Z1951⟩,⟨(R u56 (R u24 Z2856 24) 56),(R Z7847 u64 64),(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩,Z3868⟩,⟨⟨(R u24 Z1107 24),Z5966,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z2188 u108 108),(R Z6757 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3044,Z4396⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5118 u14 14) u78 78),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1487 93),(R Z6208 u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2494 49),(R Z7370 u108 108),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3359⟩,⟨⟨(R u80 (R u72 Z388 72) 80),(R Z5328 u20 20),(R u80 (R u72 Z388 72) 80),(R u80 (R u72 Z388 72) 80)⟩,⟨Z1773,Z6434,Z1773,Z1773⟩,⟨Z2663,Z7736,Z2663,Z2663⟩,Z3672⟩,⟨⟨Z922,(R Z5545 u100 100),Z922,Z922⟩,⟨Z1976,Z6614,Z1976,Z1976⟩,Z2971,(R (R Z4134 u14 14) u78 78)⟩,⟨⟨Z1193,Z6008,Z1193,Z1193⟩,⟨(R Z2236 u108 108),(R (R Z6832 u92 92) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R Z3073 u64 64),(R Z4548 u96 96)⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),(R (R (R Z5139 u14 14) u78 78) u96 96),(R (R Z164 u8 8) u20 20),(R (R Z164 u8 8) u20 20)⟩,⟨(R u29 Z1504 29),Z6260,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2517 113),(R Z7532 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3463⟩,⟨⟨(R u76 Z489 76),(R (R Z5376 u20 20) u100 100),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1825,(R Z6514 u92 92),Z1825,Z1825⟩,⟨(R u56 Z2750 56),(R Z7767 u64 64),(R u56 Z2750 56),(R u56 Z2750 56)⟩,Z3759⟩,⟨⟨Z967,(R Z5662 u96 96),Z967,Z967⟩,⟨(R u103 Z2028 103),(R (R Z6651 u64 64) u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2992,(R (R Z4168 u14 14) u78 78)⟩,⟨⟨(R u93 Z1287 93),Z6050,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2267 u12 12),(R Z6862 u64 64),(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u109 (R u93 Z3150 93) 109),(R (R (R Z5058 u14 14) u78 78) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z5064 u14 14) u78 78) u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1321,Z6068,Z1321,Z1321⟩,⟨(R u45 Z2306 45),(R Z6867 u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u72 Z173 72),(R (R (R Z5146 u14 14) u78 78) u96 96),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u93 Z1533 93),Z6270,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2525 49),Z7542,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3491⟩,⟨⟨Z505,(R Z5388 u20 20),Z505,Z505⟩,⟨Z1830,(R Z6524 u92 92),Z1830,Z1830⟩,⟨Z2778,(R Z7775 u64 64),Z2778,Z2778⟩,Z3764⟩,⟨⟨Z972,Z5697,Z972,Z972⟩,⟨(R u56 Z2047 56),Z6660,(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z2997,(R (R Z4187 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5087 u14 14) u20 20) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1380,(R Z6128 u92 92),Z1380,Z1380⟩,⟨(R u109 Z2328 109),(R Z7030 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3260⟩,⟨⟨(R Z272 u14 14),(R (R Z5177 u14 14) u78 78),(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6368,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2556 113),(R Z7604 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3572⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z5438 u112 112),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6558,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2831,(R Z7814 u64 64),Z2831,Z2831⟩,Z3847⟩,⟨⟨(R Z1039 u92 92),(R Z5752 u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2170,Z6696,Z2170,Z2170⟩,Z3029,(R Z4332 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5105 u14 14) u78 78) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1439 u12 12) u20 20),Z6172,(R (R Z1439 u12 12) u20 20),(R (R Z1439 u12 12) u20 20)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7271 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3328⟩,⟨⟨(R u103 (R u72 Z330 72) 103),(R (R (R Z5258 u79 79) u96 96) u100 100),(R u103 (R u72 Z330 72) 103),(R u103 (R u72 Z330 72) 103)⟩,⟨Z1734,Z6412,Z1734,Z1734⟩,⟨(R u113 Z2604 113),(R (R Z7711 u64 64) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3635⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5525,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1963,Z6590,Z1963,Z1963⟩,(R u113 Z2933 113),Z3879⟩,⟨⟨(R Z1142 u88 88),(R Z5986 u92 92),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2203,(R Z6778 u64 64),Z2203,Z2203⟩,Z3052,Z4458⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5125 u14 14) u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u93 Z1492 93),Z6224,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),(R Z7394 u64 64),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3385⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z5342 u20 20) u100 100),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1789,(R Z6446 u64 64),Z1789,Z1789⟩,⟨(R Z2678 u100 100),Z7742,(R Z2678 u100 100),(R Z2678 u100 100)⟩,Z3724⟩,⟨⟨Z928,(R Z5611 u100 100),Z928,Z928⟩,⟨(R u103 Z2011 103),(R Z6626 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2978,(R (R Z4141 u14 14) u78 78)⟩,⟨⟨(R Z1199 u88 88),Z6018,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2241,Z6842,Z2241,Z2241⟩,Z3083,(R Z4588 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z5071 u14 14) u78 78) u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1329,Z6080,Z1329,Z1329⟩,⟨(R u109 Z2315 109),(R Z6880 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3205⟩,⟨⟨(R u76 Z181 76),(R (R (R Z5154 u14 14) u78 78) u100 100),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u29 Z1556 29),Z6278,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2529 49),(R Z7547 u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3498⟩,⟨⟨Z525,(R (R Z5410 u20 20) u112 112),Z525,Z525⟩,⟨Z1834,Z6534,Z1834,Z1834⟩,⟨(R Z2782 u120 120),(R Z7780 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩,Z3774⟩,⟨⟨Z983,(R (R Z5714 u96 96) u100 100),Z983,Z983⟩,⟨(R u109 Z2115 109),Z6668,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3006,(R Z4258 u20 20)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5091 u14 14) u78 78) u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1406,Z6138,Z1406,Z1406⟩,⟨(R u45 Z2332 45),(R Z7106 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨Z283,(R (R Z5182 u14 14) u78 78),Z283,Z283⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6374 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z7617 u64 64) u108 108),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3582⟩,⟨⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R Z5444 u100 100),(R (R (R u76 Z615 76) u92 92) u108 108),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z1936,(R Z6566 u64 64),Z1936,Z1936⟩,⟨(R u56 Z2843 56),(R (R Z7826 u64 64) u108 108),(R u56 Z2843 56),(R u56 Z2843 56)⟩,Z3854⟩,⟨⟨Z1065,(R Z5844 u112 112),Z1065,Z1065⟩,⟨Z2181,(R Z6708 u64 64),Z2181,Z2181⟩,Z3033,Z4364⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5110 u14 14) u78 78) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u29 Z1472 29),Z6184,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7312,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3339⟩,⟨⟨(R u103 Z342 103),(R (R Z5316 u20 20) u96 96),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1755,Z6420,Z1755,Z1755⟩,⟨(R u113 Z2614 113),(R Z7725 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3644⟩,⟨⟨(R Z904 u20 20),Z5531,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1968,(R Z6600 u64 64),Z1968,Z1968⟩,Z2959,Z3885⟩,⟨⟨Z1146,Z5994,Z1146,Z1146⟩,⟨Z2211,(R Z6799 u108 108),Z2211,Z2211⟩,Z3060,Z4480⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5131 u14 14) u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1496 93),Z6238,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2509 113),(R Z7514 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3422⟩,⟨⟨(R u65 Z441 65),(R (R Z5353 u20 20) u100 100),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1815 u100 100),(R Z6498 u92 92),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2708 113),(R Z7748 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3732⟩,⟨⟨Z933,(R Z5638 u112 112),Z933,Z933⟩,⟨(R u103 Z2020 103),(R Z6634 u108 108),(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2984,(R (R (R Z4148 u14 14) u78 78) u96 96)⟩,⟨⟨(R u56 (R u24 Z1210 24) 56),(R Z6025 u64 64),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2247,(R Z6849 u108 108),Z2247,Z2247⟩,(R (R Z3102 u92 92) u108 108),(R Z4656 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5075 u14 14) u20 20) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1356 u92 92),Z6090,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6931 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3209⟩,⟨⟨(R u1 Z207 1),(R (R Z5159 u14 14) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1567 29),(R Z6290 u64 64),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2548,(R Z7563 u64 64),Z2548,Z2548⟩,Z3505⟩,⟨⟨(R Z537 u12 12),Z5418,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1838,(R Z6542 u108 108),Z1838,Z1838⟩,⟨Z2787,(R Z7793 u64 64),Z2787,Z2787⟩,Z3797⟩,⟨⟨Z988,(R Z5723 u96 96),Z988,Z988⟩,⟨(R u109 Z2128 109),Z6678,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3016,(R Z4277 u20 20)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5096 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1410 u92 92),Z6148,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2361 109),(R Z7151 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3317⟩,⟨⟨Z292,(R (R Z5193 u20 20) u79 79),Z292,Z292⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6386,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2586 49),(R Z7688 u92 92),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3613⟩,⟨⟨(R Z747 u16 16),(R Z5461 u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1945,(R Z6574 u108 108),Z1945,Z1945⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z7841 u64 64),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩,Z3860⟩,⟨⟨(R u93 Z1082 93),Z5956,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z2185 u108 108),(R Z6730 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3038,(R Z4382 u100 100)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5115 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1484 93),Z6198,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2490 49),(R (R Z7352 u64 64) u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3353⟩,⟨⟨(R u72 Z383 72),(R Z5321 u20 20),(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R Z1762 u100 100),Z6428,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2628,Z7733,Z2628,Z2628⟩,Z3651⟩,⟨⟨Z908,(R Z5536 u96 96),Z908,Z908⟩,⟨Z1973,Z6608,Z1973,Z1973⟩,Z2968,(R (R Z4131 u14 14) u78 78)⟩,⟨⟨(R u24 Z1155 24),(R Z6002 u108 108),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2230,(R Z6817 u64 64),Z2230,Z2230⟩,Z3067,(R Z4528 u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z5136 u14 14) u78 78),Z141,Z141⟩,⟨Z1500,Z6254,Z1500,Z1500⟩,⟨(R u113 Z2513 113),(R Z7524 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3430⟩,⟨⟨Z469,(R (R Z5371 u20 20) u96 96),Z469,Z469⟩,⟨Z1822,(R (R Z6506 u92 92) u108 108),Z1822,Z1822⟩,⟨(R u56 Z2736 56),Z7761,(R u56 Z2736 56),(R u56 Z2736 56)⟩,Z3741⟩,⟨⟨(R Z958 u20 20),(R Z5657 u96 96),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u103 Z2025 103),(R Z6644 u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2989,(R (R Z4156 u14 14) u78 78)⟩,⟨⟨(R u29 Z1266 29),Z6030,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2259,Z6854,Z2259,Z2259⟩,(R u45 (R u29 Z3121 29) 45),(R Z4704 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z5079 u14 14) u20 20) u78 78),Z35,Z35⟩,⟨Z1360,(R Z6100 u64 64),Z1360,Z1360⟩,⟨(R u109 Z2323 109),(R (R Z6991 u64 64) u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3237⟩,⟨⟨Z266,(R (R Z5164 u14 14) u78 78),Z266,Z266⟩,⟨(R u93 Z1592 93),(R Z6360 u92 92),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2552 113),Z7589,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3546⟩,⟨⟨(R u76 Z547 76),Z5422,(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R Z1894 u39 39),Z6550,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u103 Z2827 103),(R Z7800 u108 108),(R u103 Z2827 103),(R u103 Z2827 103)⟩,Z3829⟩,⟨⟨Z1031,(R Z5737 u96 96),Z1031,Z1031⟩,⟨Z2152,(R Z6686 u64 64),Z2152,Z2152⟩,Z3023,Z4314⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5101 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1420,Z6158,Z1420,Z1420⟩,⟨(R u45 Z2386 45),(R (R Z7247 u64 64) u92 92),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3321⟩,⟨⟨(R Z321 u8 8),(R (R Z5224 u79 79) u96 96),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1729,(R Z6398 u64 64),Z1729,Z1729⟩,⟨(R u49 Z2590 49),(R Z7697 u92 92),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3619⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5516 u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1956,Z6582,Z1956,Z1956⟩,⟨(R u56 (R u24 Z2859 24) 56),(R Z7848 u64 64),(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩,Z3873⟩,⟨⟨(R u24 Z1108 24),Z5974,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2189,(R Z6763 u64 64),Z2189,Z2189⟩,Z3046,(R Z4404 u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5120 u14 14) u78 78),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u93 Z1488 93),Z6210,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2496 49),(R Z7376 u64 64),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3373⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5330 u20 20) u100 100),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1774,Z6436,Z1774,Z1774⟩,⟨Z2669,Z7738,Z2669,Z2669⟩,Z3708⟩,⟨⟨Z923,(R Z5548 u100 100),Z923,Z923⟩,⟨(R u103 Z2004 103),Z6616,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2972,(R (R Z4135 u14 14) u78 78)⟩,⟨⟨(R Z1195 u88 88),Z6010,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2237 u108 108),(R (R Z6838 u64 64) u92 92),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R Z3075 u64 64),(R Z4564 u100 100)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R (R Z5141 u14 14) u78 78) u96 96),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u29 Z1505 29),Z6262,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2521 113),(R Z7538 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3465⟩,⟨⟨Z495,(R (R Z5379 u20 20) u100 100),Z495,Z495⟩,⟨Z1826,(R Z6516 u92 92),Z1826,Z1826⟩,⟨Z2768,(R Z7769 u108 108),Z2768,Z2768⟩,Z3760⟩,⟨⟨Z968,(R Z5666 u100 100),Z968,Z968⟩,⟨(R u103 Z2029 103),(R (R Z6652 u64 64) u108 108),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2993,(R (R (R Z4171 u14 14) u78 78) u112 112)⟩,⟨⟨(R u93 Z1292 93),(R Z6058 u92 92),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u45 Z2297 45),(R Z6863 u108 108),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u109 (R u93 Z3151 93) 109),(R (R (R Z5059 u14 14) u78 78) u79 79)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25950 ok25950)
