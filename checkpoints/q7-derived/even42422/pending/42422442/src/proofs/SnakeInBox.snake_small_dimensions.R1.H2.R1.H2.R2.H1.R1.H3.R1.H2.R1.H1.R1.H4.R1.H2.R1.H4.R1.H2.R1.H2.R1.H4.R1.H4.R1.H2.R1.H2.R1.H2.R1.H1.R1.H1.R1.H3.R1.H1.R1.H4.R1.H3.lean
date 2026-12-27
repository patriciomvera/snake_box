import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s13435 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 107761535320076) (lf 90119) (lf 90119)) (lf 35737953558581) (lf 62129722466349) (lf 1008885487811166224)) (node (node (lf 42333143932939) (lf 135253084520516) (lf 42333143932939) (lf 42333143932939)) (lf 7047028807) (lf 3293443) (lf 5100797980)) (node (lf 118207768879239) (lf 9003002018649834406084) (lf 3490145) (lf 123151745286188)) (node (lf 7046832165) (lf 8523604055) (lf 10939367488) (lf 123157516910646))) (node (node (node (lf 7158066364012550996100) (lf 108861583835156) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 11585104751532353863706) (lf 1974385) (lf 1080947480969052184)) (node (node (lf 9961448974183116652550) (lf 9445480653445977653284) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 119310502109321) (lf 3326231) (lf 14362001436)) (node (lf 101715094462601) (lf 9076798002144061571222) (lf 3408255) (lf 16107044908)) (node (lf 11068262641749675245580) (lf 843877) (lf 8456339491) (lf 1032256))) (node (node (node (lf 7231862348606289805445) (lf 11006246948) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 614467) (lf 140753663525096) (lf 10201169944)) (node (node (lf 3288473609) (lf 1153022668266995760) (lf 3288473609) (lf 3288473609)) (lf 16040648847) (lf 3277107) (lf 86869874737182)) (node (lf 10671538318) (lf 123709622493385) (lf 13087473688) (lf 117659421818926)) (node (lf 26941189365777) (lf 6778560549) (lf 684626311150501904) (lf 123159530176596))) (node (node (node (lf 79791760533807327459983364) (lf 14496235568) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 8412670170696942895236) (lf 140753864851676) (lf 131948911886364)) (node (node (lf 46732801187861) (lf 8560262135479863541828) (lf 46732801187861) (lf 46732801187861)) (lf 7583899665) (lf 3293509) (lf 1080950780444147742)) (node (lf 15302172834) (lf 1827019) (lf 13087522846) (lf 116553870311476)) (node (lf 92487031301390908245950482) (lf 15638257863) (lf 711647914417700880) (lf 108860778528776)))) (node (node (node (node (lf 77978150488493595035746308) (lf 747674507178983436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 35737953558553) (lf 131957302051044) (lf 109960827043856)) (node (node (lf 24740957888517) (lf 134153707094086) (lf 24740957888517) (lf 24740957888517)) (lf 7047028805) (lf 3178761) (lf 109956263641116)) (node (lf 118209782210711) (lf 9003002018649834291348) (lf 3309933) (lf 1080973869248479276)) (node (lf 7046897713) (lf 15101321375) (lf 131952334995520) (lf 954873077803057216))) (node (node (node (lf 2483134469) (lf 6789140490831622602772) (lf 2483134469) (lf 2483134469)) (lf 8523358271) (lf 7584210993) (lf 86871619387416)) (node (node (lf 10671497359) (lf 9445777891021384646692) (lf 10671497359) (lf 10671497359)) (lf 972888033719779464) (lf 3440925) (lf 1032220)) (node (lf 119309428007049) (lf 48934106603545) (lf 89619861864464) (lf 7379517380278345973806)) (node (lf 61026184060971) (lf 1892581) (lf 14362001475) (lf 123158724870216))) (node (node (node (lf 4764852231) (lf 127554355527716) (lf 4764852231) (lf 4764852231)) (lf 1663171) (lf 2023543) (lf 131951596797976)) (node (node (lf 9731948684) (lf 1153030364848504880) (lf 9731948684) (lf 9731948684)) (lf 130855441318030) (lf 3506491) (lf 109961766567966)) (node (lf 122056462221454) (lf 1008925627905638552) (lf 116553870237724) (lf 1080959576537169966)) (node (lf 35737416622097) (lf 15638241445) (lf 83572547584016) (lf 131955757547606))) (node (node (node (lf 110511187370117) (lf 16509747248) (lf 110511187370117) (lf 110511187370117)) (lf 12027736542807803314182) (lf 2105473) (lf 11677319196)) (node (node (lf 83572884127876) (lf 8707908146763358076998) (lf 83572884127876) (lf 83572884127876)) (lf 12396716473472743178256) (lf 3211601) (lf 954858784151683116)) (node (lf 1035923583015338118) (lf 6510321741) (lf 109955994976291) (lf 622644)) (node (lf 64325255864341) (lf 16577781959) (lf 9664036880) (lf 828737101985349640)))) (node (node (node (node (lf 1335429) (lf 7305793435686459179020) (lf 1335429) (lf 1335429)) (lf 4362543129) (lf 13503521126143666995246) (lf 116557896908816)) (node (node (lf 79174300680324) (lf 140751984918616) (lf 79174300680324) (lf 79174300680324)) (lf 5973286921) (lf 3162383) (lf 116553870311452)) (node (lf 13745439023113) (lf 65426915254295) (lf 3252619) (lf 131948912148524)) (node (lf 3154485291) (lf 1843297) (lf 109964249628744) (lf 963886874261880896))) (node (node (node (lf 9463472261) (lf 10066722838) (lf 9463472261) (lf 9463472261)) (lf 8523341871) (lf 8657969201) (lf 95667712540696)) (node (node (lf 11745353871) (lf 9445561719338782097446) (lf 11745353871) (lf 11745353871)) (lf 1663115) (lf 3359007) (lf 1080950779504066590)) (node (lf 253979) (lf 53332287332377) (lf 1080971122617221136) (lf 11677466670)) (node (lf 61026049810447) (lf 1925351) (lf 15033172035) (lf 14227767372))) (node (node (node (lf 9597689991) (lf 11140464678) (lf 9597689991) (lf 9597689991)) (lf 97926681079912863791333380) (lf 135805928259766) (lf 86866519113756)) (node (node (lf 3422740499) (lf 1153049056546455600) (lf 3422740499) (lf 3422740499)) (lf 6510190665) (lf 3473729) (lf 86869874933790)) (node (lf 417827) (lf 1007711) (lf 1597468) (lf 1008906378532012084)) (node (lf 62126769446957) (lf 16443547813) (lf 900799095143366672) (lf 16107159664))) (node (node (node (lf 900803497552822404) (lf 127555697705016) (lf 900803497552822404) (lf 900803497552822404)) (lf 15503909063) (lf 70926084087873) (lf 116553870114844)) (node (lf 47830836387863) (lf 14430134419) (lf 3539287) (lf 116553870114860)) (node (lf 3825524773) (lf 6241755165) (lf 1335340) (lf 16107044916)) (node (lf 65424633258007) (lf 1080992019110461640) (lf 95667175669776) (lf 7969885227341442498568)))) (node (node (node (node (lf 1335435) (lf 8707691943194918322190) (lf 1335435) (lf 1335435)) (lf 1515672) (lf 16175194287) (lf 131951059927056)) (node (node (lf 9664831620) (lf 135255768875116) (lf 9664831620) (lf 9664831620)) (lf 128107668906183) (lf 3195157) (lf 622620)) (node (lf 31337759285257) (lf 122610110881991) (lf 3219847) (lf 14227767340)) (node (lf 26941055082509) (lf 123709958095064) (lf 131954482479180) (lf 117656200593472))) (node (node (node (lf 13221601413) (lf 882787994900496406) (lf 13221601413) (lf 13221601413)) (lf 1441222253865320496) (lf 1153054011731837160) (lf 83567984508952)) (node (node (lf 1140973577) (lf 882806686598234160) (lf 1140973577) (lf 1140973577)) (lf 7315496973) (lf 3522847) (lf 95668115193886)) (node (lf 10478164980977407000588) (lf 119311441764505) (lf 107212048416784) (lf 11677564974)) (node (lf 15973343374) (lf 1925315) (lf 16107724912) (lf 16107044940))) (node (node (node (lf 11208351879) (lf 140748629475366) (lf 11208351879) (lf 11208351879)) (lf 125907571875973) (lf 1040507) (lf 3490021404)) (node (node (lf 29139004497941) (lf 8707755016679445807160) (lf 29139004497941) (lf 29139004497941)) (lf 6510190609) (lf 3178821) (lf 963857190132301854)) (node (lf 6778429477) (lf 1827037) (lf 86865915412510) (lf 123151745286196)) (node (lf 62126769446929) (lf 7986798663) (lf 711647908914774032) (lf 81372987424776))) (node (node (node (lf 9597722763) (lf 108864805060676) (lf 9597722763) (lf 9597722763)) (lf 4899528773) (lf 3195139) (lf 8456142876)) (node (lf 100615582834835) (lf 64327135043605) (lf 3539291) (lf 954863182198259756)) (node (lf 7046832167) (lf 1826911) (lf 5100699683) (lf 12214435894)) (node (lf 135252279746710) (lf 131957033566408) (lf 79173293342736) (lf 9445777875628221857800))))) (node (node (node (node (node (lf 548871) (lf 129751768203276) (lf 548871) (lf 548871)) (lf 3825655861) (lf 110016382146554406048989228) (lf 9664200720)) (node (node (lf 24740957921293) (lf 118760544075846) (lf 24740957921293) (lf 24740957921293)) (lf 4899528713) (lf 3449251) (lf 116553870213148)) (node (lf 118209782161559) (lf 8117540287063797563540) (lf 3514795) (lf 524332)) (node (lf 7046897701) (lf 6376054815) (lf 5100822592) (lf 131953610063926))) (node (node (node (lf 1409359877) (lf 118757188632596) (lf 1409359877) (lf 1409359877)) (lf 4362592311) (lf 7584211053) (lf 10200776728)) (node (node (lf 9731956875) (lf 1153011673150652452) (lf 9731956875) (lf 9731956875)) (lf 128106595131529) (lf 3424537) (lf 117656200593436)) (node (lf 119307280507017) (lf 9076798001593970114710) (lf 3506559) (lf 1032236)) (node (lf 11068532859376786292772) (lf 843843) (lf 13087260748) (lf 954873077803089992))) (node (node (node (lf 1543577607) (lf 101166076067876) (lf 1543577607) (lf 1543577607)) (lf 680003) (lf 7986896947) (lf 83571340050456)) (node (node (lf 79724190736521) (lf 891820483057057840) (lf 79724190736521) (lf 79724190736521)) (lf 16040845455) (lf 3359035) (lf 86866519392286)) (node (lf 122056462221454) (lf 123709622493337) (lf 107212585287704) (lf 123156980039726)) (node (lf 62125695688749) (lf 15906709733) (lf 684626312492679184) (lf 131955623329876))) (node (node (node (lf 84122371432583) (lf 15570108464) (lf 84122371432583) (lf 84122371432583)) (lf 1026937276495052932) (lf 115457138711704186634616894) (lf 360476)) (node (node (lf 83418980840614172431630340) (lf 8707908145663846449220) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 7584096273) (lf 3162439) (lf 10604232734)) (node (lf 125355399856260) (lf 1728715) (lf 107212987940894) (lf 117653516156980)) (node (lf 31339638579237) (lf 15638257831) (lf 783705503087034384) (lf 127552476479496)))) (node (node (node (node (lf 1106053) (lf 1044912086343614476) (lf 1106053) (lf 1106053)) (lf 4362543157) (lf 1957999) (lf 1008885487811264528)) (node (node (lf 42333143932933) (lf 135253218738246) (lf 42333143932933) (lf 42333143932933)) (lf 4899512329) (lf 3211529) (lf 963880277192015900)) (node (lf 7895918115861830975622) (lf 1761367) (lf 3285391) (lf 13422362668)) (node (lf 7046832137) (lf 1827031) (lf 1335360) (lf 13422362688))) (node (node (node (lf 4630618117) (lf 882786895388868628) (lf 4630618117) (lf 4630618117)) (lf 4228309023) (lf 7584194665) (lf 711652312464211992)) (node (node (lf 11745239183) (lf 1153012772662280230) (lf 11745239183) (lf 11745239183)) (lf 1044945627757707400) (lf 3473693) (lf 86864908615710)) (node (lf 972878684850667668) (lf 53332287348809) (lf 79169334018064) (lf 819750798149206062)) (node (lf 26941189316623) (lf 1990885) (lf 14362894422) (lf 131954818023496))) (node (node (node (lf 2617434119) (lf 129753378816036) (lf 2617434119) (lf 2617434119)) (lf 1728707) (lf 69826975031351) (lf 1080947481909264408)) (node (node (lf 9731948680) (lf 1153040260453302320) (lf 9731948680) (lf 9731948680)) (lf 130856783528078) (lf 3350935) (lf 954849988058906654)) (node (lf 303139) (lf 977398781112287384) (lf 123156241842204) (lf 11677974574)) (node (lf 4362477613) (lf 15906676933) (lf 684626316653428752) (lf 14362329174))) (node (node (node (lf 110511187435657) (lf 17180917808) (lf 110511187435657) (lf 110511187435657)) (lf 98531217821732469624815622) (lf 70927023743073) (lf 95665967710236)) (node (node (lf 116558434312338) (lf 8781713156148537688168) (lf 116558434312338) (lf 116558434312338)) (lf 5839167571) (lf 3244369) (lf 11677319212)) (node (lf 1035927981061849222) (lf 6510321693) (lf 10939367468) (lf 116556688949300)) (node (lf 1499191) (lf 15503777959) (lf 79173293277200) (lf 1044909887320358920)))) (node (node (node (node (lf 1597573) (lf 8560172032700990390284) (lf 1597573) (lf 1597573)) (lf 1515702) (lf 16175194347) (lf 954842294296150032)) (node (node (lf 79174300680324) (lf 129757942218856) (lf 79174300680324) (lf 79174300680324)) (lf 7047028745) (lf 3244303) (lf 117653516156956)) (node (lf 31337759301653) (lf 65426780905495) (lf 3342711) (lf 622636)) (node (lf 3020251147) (lf 8657838169) (lf 13422362691) (lf 14227767360))) (node (node (node (lf 11074084997) (lf 108861718052886) (lf 11074084997) (lf 11074084997)) (lf 8523341855) (lf 132507192107241) (lf 783709906502271000)) (node (node (lf 1187857) (lf 9076689888258703278118) (lf 1187857) (lf 1187857)) (lf 5167996997) (lf 3408159) (lf 10603560990)) (node (lf 1279038238836817932) (lf 53332287234073) (lf 10939924496) (lf 95665967857710)) (node (lf 61026049777679) (lf 1990887) (lf 15033983072) (lf 116556688949324))) (node (node (node (lf 10134560903) (lf 101166210285606) (lf 10134560903) (lf 10134560903)) (lf 97926681115941660810297348) (lf 135805928128694) (lf 954849988058529820)) (node (node (lf 1220629) (lf 1153056753127964720) (lf 1220629) (lf 1220629)) (lf 7583932489) (lf 3506497) (lf 116558836432926)) (node (lf 1351843) (lf 778267) (lf 13087260700) (lf 12214255668)) (node (lf 62125695672337) (lf 15369543845) (lf 1008885487810871312) (lf 972867687720615972))) (node (node (node (lf 900803498022609030) (lf 129754720993336) (lf 900803498022609030) (lf 900803498022609030)) (lf 14430036103) (lf 17248952545) (lf 117653515960348)) (node (lf 30238650327059) (lf 8929188018558074372242) (lf 3359067) (lf 131948911951916)) (node (lf 2617548809) (lf 15101305045) (lf 548908) (lf 1032244)) (node (lf 65424633159703) (lf 131957033582820) (lf 783705508455759888) (lf 8560181037701221892104)))) (node (node (node (node (lf 1597579) (lf 9445561706144642564110) (lf 1597579) (lf 1597579)) (lf 516139) (lf 16040943791) (lf 9664708624)) (node (node (lf 1171471) (lf 135255903092846) (lf 1171471) (lf 1171471)) (lf 119310502125705) (lf 3277077) (lf 8456339484)) (node (lf 48929945329673) (lf 135804250415303) (lf 3416479) (lf 116556688949292)) (node (lf 59926672416805) (lf 140752589668572) (lf 1335372) (lf 15033172032))) (node (node (node (lf 11074183301) (lf 1153003976569258006) (lf 11074183301) (lf 11074183301)) (lf 1441222253865271344) (lf 132507124990184) (lf 10201071640)) (node (node (lf 3288473615) (lf 891813885987192880) (lf 3288473615) (lf 3288473615)) (lf 59928551661581) (lf 3309863) (lf 783713205037154334)) (node (lf 10551960965571011592206) (lf 123709622509769) (lf 10200834072) (lf 8855392014166615818286)) (node (lf 130853629116558) (lf 8929278100447367282850) (lf 1335422) (lf 131949851967564))) (node (node (node (lf 13355835527) (lf 12348489776) (lf 13355835527) (lf 13355835527)) (lf 1026937276696404162) (lf 17248985325) (lf 4295327772)) (node (node (lf 46731190542357) (lf 9076689898154307928120) (lf 46731190542357) (lf 46731190542357)) (lf 7583932433) (lf 3195205) (lf 123155906297886)) (node (lf 29140078338053) (lf 1810643) (lf 107212987432990) (lf 524340)) (node (lf 3691421747) (lf 6912794663) (lf 711647909451644944) (lf 9127198728))) (node (node (node (lf 13624254603) (lf 118760409858116) (lf 13624254603) (lf 13624254603)) (lf 57729259987013) (lf 3219847) (lf 100060658843676)) (node (lf 118207768879251) (lf 102762089264516544363790356) (lf 3318163) (lf 1008906378532012076)) (node (lf 7046750217) (lf 6510338135) (lf 116553870114851) (lf 116560447045686)) (node (lf 1107986675685179542) (lf 7449976939) (lf 7822239221555506102288) (lf 78074720927756))))) (node (node (node (node (node (lf 155659) (lf 135249326424076) (lf 155659) (lf 155659)) (lf 31339772813337) (lf 16175177963) (lf 79173293441040)) (node (node (lf 42333143965709) (lf 127556637229126) (lf 42333143965709) (lf 42333143965709)) (lf 57729259986953) (lf 3514795) (lf 524316)) (node (lf 118208171532435) (lf 9003002018649834406036) (lf 3539297) (lf 8456241196)) (node (lf 7046733833) (lf 8523603999) (lf 117653516083264) (lf 12214845494))) (node (node (node (lf 4630585349) (lf 129752305074196) (lf 4630585349) (lf 4630585349)) (lf 4362592303) (lf 62129856946225) (lf 83571339657240)) (node (node (lf 9731956871) (lf 7305739405685070168100) (lf 9731956871) (lf 9731956871)) (lf 128107668906121) (lf 3375389) (lf 15033171996)) (node (lf 101715094446217) (lf 1777753) (lf 3539327) (lf 11677368366)) (node (lf 11068532859376786292748) (lf 942147) (lf 14227767363) (lf 13422395464))) (node (node (node (lf 4764803079) (lf 107763145932836) (lf 4764803079) (lf 4764803079)) (lf 1614019) (lf 16443662549) (lf 8855401009271242670104)) (node (node (lf 79724123619464) (lf 1044942872669356080) (lf 79724123619464) (lf 79724123619464)) (lf 130856783528134) (lf 3391803) (lf 10603724830)) (node (lf 14899470486) (lf 119311307448473) (lf 107212987154460) (lf 1008901982499110958)) (node (lf 4362477615) (lf 16443580645) (lf 7379382255796850196496) (lf 14228111444))) (node (node (node (lf 84122371432581) (lf 15838576688) (lf 84122371432581) (lf 84122371432581)) (lf 1630279) (lf 115457138711704186097745982) (lf 8456077340)) (node (node (lf 117108257235091) (lf 9076843027138708570180) (lf 117108257235091) (lf 117108257235091)) (lf 1513271052548505616) (lf 3293511) (lf 819750793317302316)) (node (lf 1368103) (lf 122060556353738) (lf 3490021411) (lf 123151745384500)) (node (lf 31339638579221) (lf 16040911047) (lf 79169132527632) (lf 129751499767816)))) (node (node (node (node (lf 1138821) (lf 7231952416195958210572) (lf 1138821) (lf 1138821)) (lf 35737953542169) (lf 69826438324271) (lf 9664299024)) (node (node (lf 42334217805837) (lf 127557845188696) (lf 42334217805837) (lf 42334217805837)) (lf 57729259970569) (lf 3195149) (lf 13422362652)) (node (lf 7896026202252887867526) (lf 65426915254343) (lf 3342703) (lf 116553870311468)) (node (lf 10920724719606016802824) (lf 14967038111) (lf 548928) (lf 116553870311488))) (node (node (node (lf 4630683653) (lf 1044916484390125588) (lf 4630683653) (lf 4630683653)) (lf 8523341879) (lf 7584194609) (lf 10200907800)) (node (node (lf 10671480971) (lf 7231952430489609371686) (lf 10671480971) (lf 10671480971)) (lf 1044953874296258696) (lf 3490077) (lf 86866519228446)) (node (lf 7969822186296669536392) (lf 53332287348761) (lf 107212048007184) (lf 954858784151830574)) (node (lf 61026184060967) (lf 1876163) (lf 117660831432790) (lf 13422805064))) (node (node (node (lf 4764917767) (lf 135250937036836) (lf 4764917767) (lf 4764917767)) (lf 1613893) (lf 13798700558169410289718) (lf 10201579544)) (node (node (lf 9731932296) (lf 1062977062656868400) (lf 9731932296) (lf 9731932296)) (lf 130856783495310) (lf 3375425) (lf 1080950779504328734)) (node (lf 319523) (lf 1008925627905540248) (lf 1335324) (lf 954863182198259764)) (node (lf 3288702993) (lf 15906676901) (lf 711647907975233552) (lf 131956428636256))) (node (node (node (lf 684626317392527492) (lf 107764488110136) (lf 684626317392527492) (lf 684626317392527492)) (lf 12027736550504384708614) (lf 70927023743041) (lf 100059182432284)) (node (lf 116558434312324) (lf 14430150867) (lf 3424597) (lf 4295393324)) (node (lf 8486322024707295297670) (lf 6241820749) (lf 123156241842220) (lf 14362001460)) (node (lf 31339772698647) (lf 7047258185) (lf 783705504295010320) (lf 1152996279987863560)))) (node (node (node (node (lf 1138823) (lf 8560181039900245147660) (lf 1138823) (lf 1138823)) (lf 12416630936) (lf 16175194343) (lf 117657408552976)) (node (node (lf 9664831626) (lf 135255500439656) (lf 9664831626) (lf 9664831626)) (lf 119310502125765) (lf 3326223) (lf 123151745384476)) (node (lf 48929945346069) (lf 103366625961301253300994070) (lf 3449251) (lf 8456339500)) (node (lf 7181017131) (lf 12987084341976450695256) (lf 13423370312) (lf 116556688949312))) (node (node (node (lf 13221568645) (lf 129752439291926) (lf 13221568645) (lf 13221568645)) (lf 1441187619047669808) (lf 141303419363561) (lf 10200973336)) (node (node (lf 26939175854093) (lf 8707908129171172032550) (lf 26939175854093) (lf 26939175854093)) (lf 7315497029) (lf 3440927) (lf 7379481342685233922078)) (node (lf 1279072873654468628) (lf 123709622509781) (lf 9664225296) (lf 109962840309806)) (node (lf 131403384938639) (lf 1892547) (lf 16107462768) (lf 14362001484))) (node (node (node (lf 11208302727) (lf 127554489745446) (lf 11208302727) (lf 11208302727)) (lf 97926681115943859833552900) (lf 1112522164304265398) (lf 10603446300)) (node (node (lf 29139004465171) (lf 7305793459875714990136) (lf 29139004465171) (lf 29139004465171)) (lf 5167980561) (lf 3522881) (lf 954849990877544478)) (node (lf 1368227) (lf 680011) (lf 107212987269150) (lf 5100798004)) (node (lf 4362477585) (lf 7047274567) (lf 9663905808) (lf 76974940848136))) (node (node (node (lf 900803498022609028) (lf 135252279214136) (lf 900803498022609028) (lf 900803498022609028)) (lf 8486466154191170060422) (lf 17248944352) (lf 131948911951900)) (node (lf 47832447049751) (lf 1744981) (lf 3391835) (lf 426028)) (node (lf 7046750245) (lf 1843421) (lf 1597484) (lf 1008906378532094006)) (node (lf 101717107859607) (lf 128108541542600) (lf 79169937899536) (lf 8560262102494514708488)))) (node (node (node (node (lf 1335443) (lf 9932505108) (lf 1335443) (lf 1335443)) (lf 1007679) (lf 16040911023) (lf 711652306021744664)) (node (node (lf 25840603750411) (lf 140753461313646) (lf 25840603750411) (lf 25840603750411)) (lf 128106595147913) (lf 3162391) (lf 1080980466318344220)) (node (lf 48932092846101) (lf 9076798002144061571270) (lf 3359103) (lf 1080981565829988396)) (node (lf 59926672416781) (lf 140752589668568) (lf 622659) (lf 123153758814272))) (node (node (node (lf 13221666949) (lf 7231952421693516349462) (lf 13221666949) (lf 13221666949)) (lf 565315) (lf 140753663541484) (lf 8855337958876459368472)) (node (node (lf 1140957193) (lf 1044936275599491120) (lf 1140957193) (lf 1140957193)) (lf 13624729743) (lf 3457321) (lf 86866519293982)) (node (lf 10551960982613777399830) (lf 123709622509721) (lf 10939990040) (lf 954858786970566702)) (node (lf 3288719405) (lf 7315693637) (lf 1032259) (lf 1032268))) (node (node (node (lf 11208417415) (lf 13153894448) (lf 11208417415) (lf 11208417415)) (lf 954873085387358340) (lf 17248919773) (lf 109955994976284)) (node (node (lf 46732801155093) (lf 8707908139066776682552) (lf 46732801155093) (lf 46732801155093)) (lf 7584096329) (lf 3227973) (lf 1008893186406088734)) (node (lf 55528894341157) (lf 1810635) (lf 107212987531294) (lf 109956263641140)) (node (lf 3557187603) (lf 16040927463) (lf 711647911062257680) (lf 101164197019656))) (node (node (node (lf 1155085) (lf 127556503011396) (lf 1155085) (lf 1155085)) (lf 40136939708425) (lf 3227907) (lf 12214255644)) (node (lf 100615985504407) (lf 119311307530437) (lf 3375457) (lf 5100797996)) (node (lf 3825606693) (lf 8523620447) (lf 1335348) (lf 8855401025763917086774)) (node (lf 135252212498582) (lf 130857723322570) (lf 100065222246416) (lf 90169349013516))))) (node (node (node (node (node (lf 548883) (lf 738667307924226060) (lf 548883) (lf 548883)) (lf 4362543159) (lf 16175177957) (lf 7822320286348798918672)) (node (node (lf 42334217707533) (lf 129755660517446) (lf 42334217707533) (lf 42334217707533)) (lf 5973286981) (lf 3547567) (lf 8456241180)) (node (lf 118208171532423) (lf 9002984002601856041108) (lf 3309923) (lf 954873077803057196)) (node (lf 3825606665) (lf 1843423) (lf 123156241842240) (lf 109956263641152))) (node (node (node (lf 1409392645) (lf 135249863294996) (lf 1409392645) (lf 1409392645)) (lf 4362592287) (lf 7584211049) (lf 711652306961285144)) (node (node (lf 96217938927759) (lf 8707691955289546227748) (lf 96217938927759) (lf 96217938927759)) (lf 1044953874296258756) (lf 3391773) (lf 16107044892)) (node (lf 119307280490633) (lf 53332287348821) (lf 89619861700624) (lf 819750793988456494)) (node (lf 1433647) (lf 106994141370981130044981282) (lf 14228676692) (lf 116561655005256))) (node (node (node (lf 1543626759) (lf 118758262374436) (lf 1543626759) (lf 1543626759)) (lf 1630403) (lf 16443547861) (lf 123155503644696)) (node (node (lf 79724123619464) (lf 1153029265336860720) (lf 79724123619464) (lf 79724123619464)) (lf 122059348295822) (lf 3473723) (lf 86869874835486)) (node (lf 14899470478) (lf 123709622395033) (lf 13086851100) (lf 131953073193006)) (node (lf 3288719377) (lf 15638241477) (lf 8855121781696298680336) (lf 123159664394326))) (node (node (node (lf 110510650499205) (lf 15972810800) (lf 110510650499205) (lf 110510650499205)) (lf 12027664485213765386246) (lf 115457101795695841518534718) (lf 95661806960668)) (node (node (lf 117108257235077) (lf 8560262136579375169606) (lf 117108257235077) (lf 117108257235077)) (lf 1513271053890682896) (lf 3178833) (lf 95661806960684)) (node (lf 88859811120685952352403462) (lf 6510321749) (lf 10939269164) (lf 131948912148532)) (node (lf 31339638464533) (lf 16040911015) (lf 954842291477250064) (lf 135249057988616)))) (node (node (node (node (lf 1204357) (lf 8707691942095406694412) (lf 1204357) (lf 1204357)) (lf 3825639449) (lf 69826438291503) (lf 79173293539344)) (node (node (lf 81000834017446539126980612) (lf 135254426697816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 7047159881) (lf 3244301) (lf 109959619084316)) (node (lf 1253401) (lf 48934106488855) (lf 3482023) (lf 123151745384492)) (node (lf 10920940896786848202788) (lf 1826975) (lf 1597504) (lf 622656))) (node (node (node (lf 4630814725) (lf 1153002877057630228) (lf 4630814725) (lf 4630814725)) (lf 4228243487) (lf 7584161841) (lf 83571339788312)) (node (node (lf 10671480967) (lf 7305739406784581795878) (lf 10671480967) (lf 10671480967)) (lf 1925323) (lf 3522845) (lf 954849988058644510)) (node (lf 237595) (lf 53332287332425) (lf 1080953530431176720) (lf 1008901980485582894)) (node (lf 61026184060943) (lf 1876131) (lf 15033720928) (lf 1008922871206674508))) (node (node (node (lf 4765048839) (lf 140748495257636) (lf 4765048839) (lf 4765048839)) (lf 46734412161093) (lf 135805189939383) (lf 900806791724777500)) (node (node (lf 1543675923) (lf 1071984262045827120) (lf 1543675923) (lf 1543675923)) (lf 1071978770662473870) (lf 3408193) (lf 10603823134)) (node (lf 352291) (lf 761931) (lf 548892) (lf 963870381587218484)) (node (lf 35737416605713) (lf 16443547845) (lf 819734300642738192) (lf 15033417824))) (node (node (node (lf 900799099506311300) (lf 108863999754296) (lf 900799099506311300) (lf 900799099506311300)) (lf 14430052551) (lf 70927023611969) (lf 5100699676)) (node (lf 1237015) (lf 16309215443) (lf 3424599) (lf 5100699692)) (node (lf 3288653861) (lf 6241820701) (lf 131952334995500) (lf 15033172020)) (node (lf 65424767508503) (lf 132506789404873) (lf 7822203192758487072784) (lf 9076680864566774104072)))) (node (node (node (node (lf 1335431) (lf 135249460641806) (lf 1335431) (lf 1335431)) (lf 12416630936) (lf 132507192058031) (lf 123154966773776)) (node (node (lf 9463480452) (lf 140753058660456) (lf 9463480452) (lf 9463480452)) (lf 128106595147973) (lf 3178773) (lf 131948912148508)) (node (lf 48932092846103) (lf 119311441748167) (lf 3187075) (lf 1080980466318344236)) (node (lf 26941055131661) (lf 141302345474265) (lf 116561319460940) (lf 14362001472))) (node (node (node (lf 11074117765) (lf 135249997512726) (lf 11074117765) (lf 11074117765)) (lf 1441222253865320504) (lf 141303419347177) (lf 100065759117336)) (node (node (lf 1140973581) (lf 9445777892120896274470) (lf 1140973581) (lf 1140973581)) (lf 5167947789) (lf 3490079) (lf 783713201681711134)) (node (lf 1279072873654468620) (lf 119311441764553) (lf 13087408144) (lf 1080959575597350958)) (node (lf 15973343398) (lf 1892515) (lf 16107044931) (lf 15033172044))) (node (node (node (lf 13355786375) (lf 135251071254566) (lf 13355786375) (lf 13355786375)) (lf 117111478853765) (lf 135805122822326) (lf 95660598984732)) (node (node (lf 46731190509587) (lf 8707746009480191049784) (lf 46731190509587) (lf 46731190509587)) (lf 7584096333) (lf 3547567) (lf 117658348077086)) (node (lf 3557138469) (lf 104576584825608356753915930) (lf 878297595452440606) (lf 117653516058676)) (node (lf 7583834161) (lf 7986864231) (lf 79173293146128) (lf 630578717843881992))) (node (node (node (lf 1006739467) (lf 140749837434936) (lf 1006739467) (lf 1006739467)) (lf 1646665) (lf 3162371) (lf 426012)) (node (lf 84023517546404981246148614) (lf 48933972254741) (lf 3490139) (lf 100060658843692)) (node (lf 3288653833) (lf 1810645) (lf 13087260716) (lf 12214337590)) (node (lf 135802102669463) (lf 131957033582792) (lf 9664102416) (lf 9076842994153359736840)))) (node (node (node (node (lf 1597587) (lf 101165002326036) (lf 1597587) (lf 1597587)) (lf 417835) (lf 1080995317913796782) (lf 83567984214040)) (node (node (lf 25840603750407) (lf 135256305746036) (lf 25840603750407) (lf 25840603750407)) (lf 128107668906181) (lf 3277079) (lf 14227767324)) (node (lf 10330573028832560988180) (lf 8191327264458147414166) (lf 3383707) (lf 15033172012)) (node (lf 59926403915789) (lf 140752589652184) (lf 1597516) (lf 16107044928))) (node (node (node (lf 13221798021) (lf 91270471270436) (lf 13221798021) (lf 13221798021)) (lf 581699) (lf 140753663541480) (lf 109961363914776)) (node (node (lf 3288473613) (lf 1062950674377408560) (lf 3288473613) (lf 3288473613)) (lf 14966907023) (lf 3457325) (lf 10603626526)) (node (lf 10551960982613777399822) (lf 119311441666201) (lf 10201096216) (lf 8855401021365870575662)) (node (lf 35737416622125) (lf 7852564549) (lf 1597566) (lf 963886876946251860))) (node (node (node (lf 13356032135) (lf 13288128560) (lf 13356032135) (lf 13356032135)) (lf 1026930679425286276) (lf 2105581) (lf 5100634140)) (node (node (lf 29139004465157) (lf 8707755023276515573828) (lf 29139004465157) (lf 29139004465157)) (lf 6510157841) (lf 3260741) (lf 131951999451166)) (node (lf 11074289796) (lf 1827027) (lf 10603749406) (lf 13422362676)) (node (lf 7717953587) (lf 16577798375) (lf 86871082516496) (lf 107761266884616))) (node (node (node (lf 24740957888523) (lf 129755526299716) (lf 24740957888523) (lf 24740957888523)) (lf 5973286983) (lf 3260675) (lf 100064014286876)) (node (lf 118208171548823) (lf 119311307415701) (lf 3408225) (lf 116553870213164)) (node (lf 3288637449) (lf 6510338079) (lf 1597492) (lf 117659958689846)) (node (lf 1515577) (lf 1941613) (lf 79169937997840) (lf 9395634188))))))
set_option maxRecDepth 524288 in
private def p13435 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12340474099878610cc04c426d89761394136450980ee02d404742518a320942277c2bb09dd12c628484b104a1259e1bf891682d30f8c0b44965844e08da09dc0f10275101e0468136820b04140838020880b0df422c812f06d613121c6c407080a0eea0a2c38d021205124b1c37b06fa1e624b0c36b12b9257e07e814082870e3407f814292530e3407f814489070dac4ae848307290d861b183610641245e09f80e781ce0e52167c38b12520b3a48ac2ed071609bc19b8915063e1124077891692bb020c09b46c786fa0dfc363495b814a09cc1644955837e25521aac35505660bea4acc0ab12af10640dc4955832206924a9c07d018925361ba894c92a30dd4489494f84660e1423249038136240a0e1c191038606924a6c4731225252e114846292931474232494788e60e72138c2710775251619e80949287016401049418466118c478813e927f112c3e4493d81b204d2263c4c70a4524ee225846289ef0db404680e102710f4605384f686030f440b0403d860a0c0401e84fa927300ec0af493781de11240fc43c987920582496c03302c5140e14e85028a270be428941b580b206d223dc03b12590d961e9803f02c50c6601c825c862f0c6418b836485ff0bfc23d4935807e24b214bc3c7052d0afe15e82be92670f0412843e587820f9214cc29907e90a5e14b825a92630f440b1492f806624b2229c2ed08a50d7e1af8398925b0f240b1405380a60484036492b8066057a48dc057053a01ba1f3c035054601ba0dac1b507cd130e02684c2923300ac15b8308898312fc2604607872a131427f430985ca13a427384db09a60c2228fc265059113be1de80770056067404784ef04a1146e324832d0f91146627582e48a2f129c4774513877e094a23ec47d014114461b0839a8a1f0f7c1fa450b88320fda249c05500dd11f6249847c8a0f0bdc30344eb89d61372281c0570849140601a83d489db0ea412d43e5856e0942184c30904a10f561e3825a85cf0f9413a426987aa10bc13484ed05cd13ee1e5825a89f30d7c1b182c689ef0e240a344f5812a0e1c28943e787ce05a2279c3731225135e085838f028d12761f58274884b0f8413a43fb822a127212ac42507f504d60978134827f04c409f4137825e04da09cc12f027104ce097813282cf08f412a413d826204f209dc131027505360a6816684d708fc135446788b2119a231c45908c509b611f826c88cb116423244b989ae12e2257c4d7095d131e28184c68997140c280449589961252240c4fb0901139627d84e4897b143c25e44c58a36131223fc51b08fd132628f84c883c3142c0f044eb8a2213aa246c519091911de28b8476874f141c1d3435789f20d5a264c4f306ad131e27b8356898b13d41ab422189920882260c4c7044111fe262822083c313040f0400988fe002223ec47d001111de23b80088903120400449078252246223dc24508f52416122890485e70914483416982aa05a20b0c15302c1058e0a9816284bb091412e4263848a098a13ac24704e9097e12582f282bf054c0af425b848a097a0fac24504b5017602e81f491ff017c47f44e1848a1382289c35d05950c6e14d82470636246a201c3cb080512b625682210a061322226c44d0943144c250492986c60c8a493c8fd0469130e11f84c284a708f412944c3861e09aa166c0cf022a03da15fc2bf06c9001600280a085930b241b082cc8923145c24843fb833a0ef415d83fa80e702ac03943a18a3e130c11041e983d20be40714309874209a2133c23f04cd0c1e183835b061109861228260863b0d8c1b0831c924b0f8c490c2a31241127601682f7019e094c07b84d903ef145c24e410d83ee0432491c1ef0899100e122803904bd0fee1fd84028a27132c289416b82aa05aa490c3c707e9247e25384b283eb0f8c0fa43d9847e0f64186826a923b0ce4176832092370fa402b827489271444249449f8a16127a48cc2a500e5245e098845906fa08cc23188f1027924561c5826f0639244e1c3839a9223082c485490f82a600dc0af490d844e0dfc228490b8c6a08443ad485586ea11cc1cd44bf8a1e12fa22bc0ad0041114e1c58364873f114c1d9845686b30d641ae82c4873b0e7c1ac839c90930e241cc483f814a032a134c23f04d114561c382c689db134c27344e38a2a13b2128c23d04a1134e28b84e287e30fc4269885502de2122269c18102f220fa1f8c84110c605d4428409987ba0fc204ac3870731003604a800d013111462288394896b111c22283ba88a308e4076c5010a06134a075c451096901d6075800f01d901ce03a800b00e511ee01e825c88f3002423d84789213147427e44a38a2a128a483c3c704b507d60aa81f502d524161e5825a8933146424c44e187a600fc12f44b189f61382073c0e70961240e20581b882db05540b640e78a3e13f2072c0e501ce0082480c38f0162051a47fc15507d605b2277c4dd091f144424744df89be126e285849a89b7146426d4483894e13fa228c48309dd0fe61d4845087ef0fdc1d483f891fb133c253c51b094d23ee124824b06c923e60ec82388e530894111872889ab03f40a24487890e135247bc2ed060923d626688f38a3e12c2478c523096f140c25b451d8a3e1472242c225025e06fc11c808309a604dc24284ac91df04bc1b5813491db04c41bf82270279) (ReplayFast.packedGroup 6 0x150a2a2c55d0a8a101c2aa45438ac6150a25dc2c30975158e2b1813b0b590e6e234839a8b2311a44a842c38b2216cc16184730b2225442d945398b46154c04285388b23167c43f89170b7e102c4dd89bd0b2215744708233064a236a4dec9bb05a216524ddc5610b3e245c2df837d0816091c124894f0466148c25b813f01360b1c1c588a911b7151c33348a9864a23dc46d459f8b3e0b6429b48a1914622a40bc88a0922f163c23785be900f07340ab88068b330adc15a8802883f089c3e643b9844a08e2171c06b01950b0e1dc82e30586004c00d891685c70ee41c382e287730ed41dc841f048e092416380ab11f60dd4171c2e30b6514c61be837f0ac50b8e171853105b2166247cc22711f10b8e16b82e2937303b411b48fd81b2047a2a3c36b06d2151a46dc541065a16aa181c1f311b509f613e87e2849709141258377060514b647e813485c70b8c29649b781de23b215dc37d057523de123824511ed14364708594892b143424a80a091c323841438247048a238413f887891c3091c4418277076a0eb41fa8245050209e447044bb870e12ea4a5c14f02a211fa47bc06b055121fe1238249071e21fa45dc4a909c60bea43fc0a9058d1cee114823685f30ae443f416785f2059a258c3a907621022186c30d10660c44445430d861e0c3441b41838302060c45d425386e60e62017c02f04a506b60d6873a82c704a4038403b8076058a1e7c3cf11ed0aee237894a84ab08640fc417182e222aa015c2bb005612c412a493b927623ba47bc373066a23da4dac91f0279250e49e891f12e11f360e8823886ab01640b4416b86aa0b220b0c15f02c2002c1d4816a8e4f11bc3e64269809209a20dbc1b712850c2613c830887f708f41fd46918d260c9c348422d845a1c9a333c37d0cce0e52395c229044a088c39549b3802a002c04b4993932604da36cc37d06fe0dec36c45e186fa0dfc2f049b1844e25c24d7c4070c1926b621a82c8863f0e2c18f494986fe129447980bb027d0d561aa8274925b0ea413a4667929213f232dc2b1058d195e1c584ba8c1324b430441c18382196c0e486568383073c0e0866684c30f1c13049ab88961e5a302c5eb0be606fc30249a986d60da41b386908b2f0da41b38596934f072c4bd49098f960c9c3e247a786fa242205ec7a70179094615a83bd04a117362f485cd080e17724d2c60905a21832496c3330b910f361e6892c9347089c11c478785b21e1a4bec78f0e06101c3424917812e03221e5c0970199098e1e582628fab214442081730fb502e605b80b90fa9039e1bf80e702791e9e05f80c10fa902f605e87da8dcf245c3cb425f84ea0ecc12f45ed86620ccc3d345e382e221020dec5e3037a1b9c0e685ec8bc707542f146d38c520cc436946d78dae0c9c36949418f260cbc3c54917864e1e4a405c37f044e245a2f1c1c50396178a0e3c32d0f2d06f60e381bd0bc9202605481428faf24ec20346dd8452089c36e41c3811a10040e141e383b613020d0c2c1054d05ee40487d702f6202a09cc12f03c6068409c436186c20d52498c20b0f351b6e48086da923b0e2c4be44c1832211fa22bc8f30a3a115a25fc20d132624f2255c07501b6207a10fc4590f9d06860f381e5098206820e1c1c31282101a0f1c4a509560e8425f821f03c606823bac103071624723acc36f01c204d23a8c223046d115e11984568407080c3a8820b0ee9080e10182070eb100de01b893081270064008809292eb08b44ba84a493430e14119813c931708cc4ba496d846625b2289c2770a251076137841b8716262a0dbc155036d0eee20d841d0775267e205894e83e308b41c2893303e204f2138c2cb05920abc1384937870a08cc479851d126d06964a081a4933b06440d04995932a1e6a4cdc2b50a2526661c784d4932f25040d044ad832212b24cac7cd0f9d264e47e823693230dbc06d8134931326243cd47ed8fda22ac0b988a291e308cc1c288f1129d263e137838b05890d8e1c5836288cf1124233498d80aa05aa4c5c4f9063d262610886468f9b11b43e6436386c60c7a4c3c93b12dd261604187fe9307249c4b7498184de0b22478c8f1027924de4998937027925fe25381cf1207133c11c4457929e240c4b640af815e115a4aac955128312fc2554781840e1e0249dc8fd047103f607e80b091eb23d409f43fd855e0ff21b1c363058913be47e823a817b02f43ff445587560ea422a44bb849212ea131c03904c5104e209841507750d561c582ca84d302ec134434f869e0d5209dc383027502d605a84ee87cb0e144a0402980520f920f0c15103c124ce1c2893a870308b41c04513805e24ca24ec02d0a2502c61c780b080bf017c24e497d846623cc28e8385127604f422480ef0641101e1b8840692f70dc4493840692f30dc411b88fd080d24ee119846287030e0449d497786de25724bac38511e6147409e81ef08c525be1b8896e816302c40a4497388de0df41ca414186f60dac1ca4109821205024b8c38301e204f20a3c38f0152051a484c3951212118a4a1c1b7037201e44a1496f810a04da280c29d0a0112361e1848c800b001407b496d870a04fa4b5c61b08de180a4b4c8f5046d2466267823489cb12fc2684269850209a225dc2470589000615b8000891b10dc1f9408f854a0fd2000c27900560b9448c84e90002)) (q (ReplayFast.packedGroup 6 0xa2c01d811b104e00b4030848b09b6127444f8029100a00dc02c4029804622040148301109900ee00087e70236209c08c811110ea017441b40018046220408d8827005a24bc426803b000221a440b88050046220415b81990a120324247817d09ba21d40148907050e223a000c03b100a24bc426805502d20f8c4c6811b104e06d4434889b0332008c44080bf085200044458503053a01cc3ba80ab009a223c094817d10e9013614385068077008c440892f109a0f0402a816907c626340f5811b104e00c401d81b5018606dc48d849300da222c13b82a501f2223c41b804d02dd00ee40b803100aa05a401d80bb11160a7428581b8817720dc0238023110224bc42683c107c626340f580550236209c132827902de223c1528163017505be18683fa807724bc426805d0075046e0b7811b0fce049410c405980b221320bbc2b51336108c28c416f817601bc3f340bb925e213401dc87502fa21a2011c1770fce00ec44a8023124a215a011c869004600ec44a816f017500ee01d818b909a0604434403b8076008a0bbc0230092225408dc059017711ec426406f90ea061c434405982fe21a2028c531109901260c5886880770f4c01d4023804621a201fc1b51135008e011889506ca0604426402390d2008c44585010fce00fc0bf884c8047014440b804910d20f1c41380bb00b20f741fa826504ee0a8c14f87e7111e008c0bb811b10ae018424484d304ce0c3402e893510ea05f442640598a3e0146037805100b21f9c14bc85702ee21a201fc03f052d01be0378935109901be298885706aa21a429c817f0fce00d4037453990d20a8c29c435581560d5229cc17f0fcd14c60b7886887cf0f141e18460822b133426788f3094e23b408a813482cf00b40b34271871609c219bc2ed066e104a053c227014d074e4dc8394839f25b40d7894e82eb0dc44c9413382aa0f9c09988ab02ea2342099c16f030222da05ec859109e05bc43540b78b6a02dc23585ba816f16442d74093844e0dfc11c80b711e9024604980b30022006404881330a621ffc05e81cf05b21602099c0b30022006404885870a9615b40e78984817b0b642b540938b36024c4a8894d08d202cc0e9854d0a7a162c2be80850265024e0498375012a02cc0088017068e01bc05e40938166024a26bc3710269066e1ba884882830cac0a041738152135a029c1731006014c3fe819b0ffd14de23785ba8a5f06fc11a430f837e25ea0e9c1d3061e149c0e8852e83a714a42c481d30acd05c60aa8153114605c446043f3876e0ebc1f943e782aa054c450430f839e07642b7419f88fe24620cec5370a7105ce029884b03322192029c19f033a2102025c15510a2054c420815507e2004400b81730fb6014c483806f00da246c1f3883110c209dc092885f10ba012c187881d07820fea29cc15502a6210c429816f10b514de0aa81530bc62142298c54d010615c2115c22b0f09145e4b4813c8a1b08940df87d689df106c16480ef081623c2260c32d072912ee1bd83ac896b055c423449586d625ca22ec08312fe04da1dac46f0769104e137831e8823125420843bd8a5a1cea1ddc8f311d90ed611487a685ef073c277895c8267036410684ef026500be1e082f7005d0eb61b383948027004c1dd4271802609c21cdc013082502be00980ae836f004c0db410580260412072c01301c90e36009838c86f3004c25a4021802600821a6c03504b90b3e1008750858b1bc4338808d0ec10b0e1f1898c849713042674247844e0dac09b84a71292240a074c7bd08de1e3a00dc20b039608ea009c0e900260c942864013869a004c224801b0496163c2df8229097616cc23782c3048e165c40580e7013603bc1674013849603a41628012869b006c2c785bf097616cc237834c858b0ce4286424b858a092c2b0434d8b3e0f92125c5ab01d212ec2d9858f0b7e11bc2ca832b0b3e151c405424983fe24da074c5bf0586091c164809b0492006c4b688f3099a14dc07485748493091c16182c9013609244c7858f0b7e12ec2d9846f002623dc45483450b2e202c00d40e98b1e08a425d85b308de029e0e78238803f029c4af40138026007c48b85b2803f0e1c1ba839b0027004c25d85b28027004c2a8401b858a1582009c37900260d3400d858f0afe03b2009c325003e004c074824a80370dac00d84ff094e14e409b434d86d60b0c1238249069903b61b5897301da1cea1bcc54106f2036c2d343798aaa0dac1618247049223bc25384ff069b154c1ca43098a2e13fa122c80b121a06bc3334045851609e43f0401b8036165400d84bb11c20d341618656803712ec1228475008a16cc48b824506120a941928547122e0b0c009801b0876117447d809706f203241ca809b09fa13fc47984a7077a25b443f85448613151c16182490aee026c43f898f015614c445485430aae21840e2855a848b16cc1228917008a0b0c124898f115210fc1528890848b16cc48b82c3076a0eb41f9889d112e109c2dc4045843212ec2bf85b3122e02cc123824510da21bc3ee8877004a011423a8421055610dc43982b5061115fe2a0858f041a15fa2cfc09b0aef0b0c12382c8858b0b0c1238249071e0b122b1c23312e1157605581ba8aa70de416243bd8aa6168c203857680570ef401545558a820cc42d34543872a259c27e823311e6) (q (ReplayFast.packedGroup 6 0x2604163810108160ac4017866700ce0c941548039018d010e168863f034a0da416c813d037218c42e4837d045209bc1c580a902122604080840b020e010c232816d0a4a085402c84870356206a0dcc1b90c65069616b864883430dac0e9404d86fe148425984ff1266253c4d0896d072a112420580ef013601320adc63905b2170a09ec78f05a21e2c0ad83690d8e18ec3d086c5046604f42528685127a1d6a09ec26f071623cc28e813f027a026c077898109f2102c23383228303259c333809b0349056e3c782d90c0602a408487a108b2056c39887770d0a1d6c381897d025e0602021c23108d20684021421785ae1e3a102c3ef087d07d6203870483e323bc089896480ab012c02a41eb893600220e7c30f0e4506e60dc8642837b08940df8238837318bc2868624835708ec0d588b08303076c25640a5819203340528070808709bc0548043135a06020dbc21500b206f442d416d91fe05b420a82c8836b186c48a85de834b102c4c041a1864a199a0cdc0170335067e1bb8452833b0eac1fc419b867e104a0ccc7a108d61e7a0c5c4710fa106061538035055905de05a817682f30b6434c41778d1a0cbc34f417583920ee20b8c36b06ce1a0a0b7c77302de1f1205bc32504de1b4c0a9837f044e02dc277416f8eb21aa2021c26f0716010c01780ad0cb505a61bb82af05620064010830482c7058c0b4827b04f905a6442828d0fc1058e43c887d050a1f7a02cc16300b21dda0b1c0590c6e08343a940e5845213f4282898b090e03920aec611066217220adc2310459055616f8786820313e418f8323064a11241da40178202005a0a9c64d06621f1207dc2d90f79005e07d8016826704cc4a687c90f6a0b6c30a41338f8e02fe05f86148053056c0ae8028824b03dc090c49f0011046e1a182528053043408c4003800600a2011c0030045002600180088233000c1d3410d80061202082c00308f102fe16c87b48127091c05f809281f31f5c20080eb811a101c10d81a4815f08cc22c813111e614740f883a080e70dc4119817512ea04da001c0030b79013619283608007000c2c6804d06fa04142a7836b048609042028459025e181c07c84af099e08a411b88ef023a14fa001c10f01d604342af804d048609042a784050a420aec1b5810508b204bc1be860700e6000c25080ae821b01341be81050a9e0dac1218241080a11640978607064a12cc2908559129e01cc4b689a11266102c2c2809b01de11241b040eb828e0134075804d020a153c1b582430482101407c84af099e08a409b8239017e14d2082c04d0b1a11bc2de40f98a9e01341b5812f0486090422c837d06ad03c6176891c8177089c4c9400784e60c7a001c0070006090c1208131044e132405d84cd01ee07bc11b40738486090409884c7046601ca057c243048204c426280ae816b118c2328449081602d2075c52b05b2160a072c46f046d01362d8858d009a1672039c0bb062224ca026c073128e01342de407380e616da05ec1eb017901be12e81f5001624b2026c06f00e60132037c06f01ca0dc41b6854881cb0e1409884590486090426484a50a9e101c2b9406f864a0d0c19a853f0b520e0c03780eb136101ce03982d30b2503161068927127903060ec8986809b157c02685b680e701cc0cd832506820d1c2a785a50a7e08f4121836f01b622ec4c840bd873e112c000404384de0c7c1b1841b05de0bc421a81a10096096402140738abe0dd403940bb8262090c1208357097204f205bc09b027e0f9425b84490a46267c05ac26f063a263a057c227074a0e8c29084b3099e24cc09e892312c9024603580c4811f09bc2774073812a0d1c29f833b064a16a42de838300de13c425c856280df090c11f80f1062901b611484590322067a02ec8f30a3a073a02cc059040a08243ad40598c6a080431d404980b6109201bc0370091004e1be837f0da90046008801280ab0044138404b80220e6a021c011015d00be008810480430044072401d80220e3200cc01106f1005e01080118086005c0f5801d009600bc008801d076e12340a983af07ea09dc1f984350166210400c886510ce0a8c0bb885c80a3108c21588ce802f010c10b80170087162c02a819c802f005c00ec0550b15005e00b801982aa054c3ea4017842607ac02e804a802300440aa8153016e02f2008c58b00320244008801700860164036805102e2049400e4059876e0ebc021813307ea00640358055043205c2021c059128e010a02ec3b7075e05540a9806b07ea0fc202cc01900b204cc4a6804280b30edc1d7808e80ab072c2b84019812214cc00880190795014629481cb0a4d00be0a9815507e10076417815502a61fb40b881331156228c1db83af002e00741fa892104ee0a9414e88c711962324017804f07b6136426984c304d60f6441d830b11a60484086404d87122152021c0430b1501262cc8800808714dc2d7403f8416269a01dc08d12aa101a01bc59905f100ae1a380948053033c02384768047011c03b847c8003000444a802311020a2401487e7000222540c5802b079a2262015c001112a008c440886902f2060442b884d121e201405a802b007e205a014c00100922252000c00110ae0144014892f0fcd00a614b800180021f9c01b802900dd00de3f380c110d100a600087e700ba20dc02180231102) (ReplayFast.packedGroup 6 0xd9c329410d89fe129c086813683370bb41c5826f00d60aa412b819b0562028c16341c38d66195428686ce83770b5c32241b981360522079c37f11e6262c476813f13260ef40798027004506de02c863a831f051c0c741b385ae1a620d1c1bf1339063e2fb82d90ed1063602c85c882cb0b64320415b8f8a1aa44bb872282b30dac237822908b9054630983810bf504961b58450802302ac00881ba81af06440de84cd015e0dbc26684cf11e6129c4b689a1026e04d4023808900fe035a040c4190ab900263cd8081021e00243db408184322624323871f0ede0204352411982a61482086c07d0191020606c81570102207a045c08b03f9035e06b81248163254c09b408b82ca063a040c93910850186498876e803f06440de84e50345002638f8009003e1b6c35282270f02269a00fc0a900121dbc38f86a5003e1b7401f40098e861a943b7871f044a06fc0c8821f0161000e0e283850452116411c805d099a133c268811309ae23cc28e84bd0102022c4d0813f129e24cc06780470006103c20681b103660434004848908fe02bc221811903c20564105818f031a0fb40304149867e107209dc14f02a20e8209cc3df08aa0fd202ec229094a129c02e8902823f101c2528229049225e2054c647129a02a2083c08d132e101a07cc2250402076c125813a81630dc4046813912f501b60df820103b601b2054c6470c92190431680b1015218c2058c63b0c82041c0a48107016203e4114811e82270dc409b4107820e0744316410781620f4408989a3020e133a0a4c1d103b2170207cc62f01f21892089c62b0c3a189c1148112823f18ec31189870b910456488863a816318ec236864c8153070c311405980b20454054805901d102a602c80a9036e13fc253815a815300bc3da805982920164054846f005e1aa43e5832d0356101c25484a70946133c3b9820d023e04ec07780b10e9505260178059015211bc1b486a90f961b8c11389430ee504ee112852e823f083447e40a98152062c02c40a9827600bc3cb832d12fa1a141c784a909460b6430180a90eb603640a480ef034a047a09dc02f00b21e5c0e781e903721294479813b12e2026c11789570e6507a62b1891f12f9071e0ab87fc836f0dec2604199837a198a0c0c50d0d6505b6017879680b301643548059005e1f2c1b4837b065a0e5427f84a700b2101c391405980b200bc0c08199065a0da44b984ff094e05b433b41998eda06061b4837d041a08a40e9832d097e1a82076c9ab0eed02f620a843e80b30da40178963038e07a41ca402f80b2190402c869900b203a402c819901da00bc05e890106d61774356845d04521b42076c19900b200bc2ff86fd01da016407440ed8d020dac4ae84a709fe24040c086c2817b0dac1bf8227017a0e540e980ed01cd06061bf83950d3202f43c7415b8d3224f43b440eb88020744075411383a21f5a02cc02f12020162075c0eb0fad016608980590c51041e25381b680b3044c326805908de044c31d40598226016408380590226056c16b864a82b70164089802f02b613f428e894f08160b4416b81810c7906de31684070c45056e1bf8369005e0b5c1ca82d1064a18f4055808e80b3044c0db805905b2172a02cc113036e0da4168815b05b201642e2411385b2044a0d5c72308de1c0a089c113033225aa089c1990356044c16c85e082270da41ca82d9022506ae0cc84ff094e06ac2e6896f0ca906ae282848709fe129c27e88f3005e07a447681f103561aa20f4c4ff094e25f20d5c45709f9047620b8204822f08a437140bd823a02f44b284a5022e0eea08ec8ef017a04744b24199836e06ac0c5c39103321c9c0c541e38cb2107c33a41ab872206dc23a81aa836f06dc01741cf8dc611bc36241b983ea1a1a0dbc0ab0832032c064818112b606d601880708357086443b81a5841e242a0c0c0ab130105b649e84070de9059e06480cb0062025a0aec4ff094e101c3164153846211640f1413d810e0214331411586d61a62089c609036a0572084c0ef0839041e16b82d90b8d03b60898308818b1a5c16e8688817b0dac08a402d805a07a205bc3270975019e18580bc80870efc0b3402f808603a409e804300ce02dc01786410d9e1e9439c87bd0666031434c4055888a111c02a40c586d60912033c02f008604f407486410f4a1ef416f83330c1a02a4084869900ce03b2017c04301d204f4021802f0d9e03141b589a9122a1a6a062c0590f7902de11282270d6d00be09e804301d200bc0a281b6805f1ef434c836b005d019e1048778808704f40218067018e11bc1b4864d0e961aa43918773037e0312033c13d00860b64237864d12d61d2c054822502121aa43c28209039d010e1b482d1027a010c05b80670e6a031c36487ad009a129c12283250bda03c434684cd11de047439d4067827a02dc0218369020e01641b4821100cd041e063865506d212fc35f40c7844a08a411386ba816f010c16c82d1027a02dc4d2836901520424394868d097e1d7a05bc04306d20b6409e80c7020217c430d85e906fa06fc0de8451016e1332080c225045217ca063c369015200bc084872b0d5212fc3b9404385a2010c31f40b7864a147405a404386d2010c09e864d0c520166114805880cf089c1bf851703a603bc19b815280b3060448a80b6805f09bc114838b0152)))) (q (q (ReplayFast.packedGroup 6 0x147416887890f2a023c4d0893306221e42039c013000a01b419380a70f2d004e002806d06fe05c41ca84ff094e004c34181190dfd004e002806d06fe05c41ca84ff094e004a036c0210d89004e34281190255001600980e5016e001437a87230e320dac070820b0779001605b800500e61f1403687b1023e1dea057c8ed027e02bc231407f80da11641b5822706fe04c40de81bf00ba133449d813711e6147409d80df01aa01fc476813f08c60c4404f8121059901b6098806d01ad02be18880ae81af0b3c0a784cc81a70dac113837f026204940d080e7072a07fc07784fd09fe129c09a813701a607940f38197025a0e8449587d280e7089c07081cb1275001605b836b044e02cc002857b058a1d84089850d094a1dac079811f0e99001608780f7065e0c9c3b980050a1a15e406b400586d610840028407011a047c2538073009a1d3a002c36b0166043c3ae800500d61294058400591e6053c00240f7844e0dfc0e58124816f198c34f86771352089c1bf8131021e02dc0de81bf0322133448688f30a3a0cbc19388ed027e03bc02381fd08b201b4232846301ee0e842078142803f06fc0d182b9003d02de33b80b711e6040205bc677016e0406266801a816f23b4077837f044e04fc33b89a9084202cc0878101072a02dc19781fd015f1474023813108b2119423183d702120e8407b80af0287077c22641098326065420841018a0a121c00d4005844e0dfc4768005027d03de0988459015e0e840ee80f681cb004c03389a90202039408481430e221c5c3ac84a5094e23cc27f88ed016e0b44077871d083a1c220a1c14305ae1c320a1c22701c2075c49d410980ce004c4d4810102121f0c113810113520394070893b037e1d6425384cf059e0dfc27f84a511e623b408780b3072a0cbc05b813f000a1f44026811f0ef904260728227083e03ac0e884cf1276129c16e80e1026e1e8c03e809081cb039437782d70de503961bf80e5072a1dc420f80eb05ba13343b0875d11e60c9c47681090ec50406080865f05ae1982080c9a901fe03ec353841f05ae133434880c511e626dc20e40ff8cea0b5c3374005808e0b94273849103ee0012072c2270a0a121c11c81cb03ae1bca009c021021a02d400980e5004203fc35786cb0daa08a401f40ff81ca00843598759094e133c19781bd0d72106436b89810d91004e0e780ff0202004a086c0b500420814359406780420c944d48067021a1b141bf839509fe129c08c86ff02571d643764119880e23bc3c680e10ea90436342806780ce0432056c1990cd1019e056822713520dfc19281d3121a0e5427f84a7099604c40338759026a04dc0f28719080e065c3d984590441019e05689a9064a019a086c325004203fc4d48325004202d4086801380261b2c1ca8505095e101c357410d864a04063ac84a709fe125437140e580421afa033c22706fe0e540e984fd09fe141410084a7090e019c33e40b580421952056c325004203fc1bf80ad06d602d2056c22706fe19c433c8367075a03940e980ad09f903fe0e786ab0d82072c0fa40fb844e0dfc10581d2816b04341ca40ad83fe24dc336406792ca07fc49b816e8083095c18383010081008605a8067028e04cc19c82ed01fe001c0a180ad00420514109812a81f30bb419c8169033d019e0a380f901f6040416c899900ce1bda07dc5eb05b21c5207cc11901f603e44b082d9094a14741c089990ef103ee07d81470c3504660bc81470ba904060a385e881f3051c30d818f028e175407c812f028e0e042908153120217c207cc9990bf902fe3e684070ecd02d607c810106d602fc480815b02320df40bb86ff0e5a25842418231094a0b7c192851d016a1e220bbc37d06d608a40ac86e902ea072426684510a3a0b7c19280b50e0d04660bb8794817f040407c81470232070405f899903f2019c37c41f992c2129428e83810ef507063df871b06f6242424141199202063c080812f01f2051c2f786150232179a0bbc71b090a1cf20adc0f9028e1842080c69f01f3051c07c81010f420df40c78759094a129c28e84ff016e0eb41928901017e250405a82310e61040607c8367028e24040c7875901c21294253851d099e13fc16780b7026603fc08083bd057607fc22481f90bfa05640ba86e48203063c3ac84a7099e038408081750e9504060808605127503e6342838f09aa24040c7815b06a20d4c1be86650cfe03e4335415b9202063c1168147046e070411c84cf094e133428e822f02660d9c10f832502ee056a11bc22d045e04cc1b385d70b9e0df4167821f099a0c94197851d016a1742117c36706f60c9c10f422d844a08a4335421f88a2074c0e082010b9d054627b84a509521324271834e8233266430985fb023205420d1c1bd09ca068a10dc32b0d19085616b87128423129c20386ce841f101c07584a70dc213fc24a42098da21b340e881f4840b1b7c07586ce83fb1a8c0a4868e829f0dac049822701e6053c05740a181260dac113837f03a21f3449d84cd099e23cc25388ed027e04dc02380cf011201fc07180a10922125a0fac37d04521142053c3251282023c3d04043814e1752016c0cf0086137c01641e186f600bc0f041f186d60da430f41e98506239a0adc15b0c3507861ca851b05ae19020edc2d10cb907661178245121a06fc38a41cf86d6) (q (ReplayFast.packedGroup 6 0x1cba023c0030f39010e00187448083015c13a403f80061a9201dc2bd062d00be03583f68053000c38081cd0c01009e00187a88043000c3b7401f80061f0200ec0030c2d006e00187ce8027000c3cd40058692208a001c01b000600140b24003800a004c001818c800b0014009c01305b203a2009c01312d500661f181fa802b082c0ea82348027006423780150f960e44010846901d200bc354801d0026202437182270356101c25288f311da007c09f4013803211bc00a87cb005e00740098772803b0dfc40486e28027006423780150f9603a401786a90f8a1d6425288f305a21eb400e86e3044e004c0dc813e803b006423780150f96202401740198eb600540b687970722008423487a100321b1400e897d094a23cc4b689a1003f026c077833905da0ddc0a48055007a118200ec0190d8a1e8434280e9002a05b43cb879300261d6425288f312da026c16881490f15006600a816d10121e5a00ac18b003e005423786a901d211a41bb81ab08de0b443d68027088a00641ff801d007604743a54019888e1114025843907de0ff400c402788c20ffc4ac803b0e95007e00a846f0d520dac3b9837b06161f14484816f05d6038425284a909c60bec0d5836b025e03a415984c9043a00fa00ac1b70726007c013834500d606ac3ad80150969009e3c582d101d1008e01187a0803f06ac342812f0f260bac18586e701d205c41bd87a108b21d6c07081508007001400d864100060014017801b0376001400d801f0051000e4ac80050036193401380050262006c059863b0c62188c320853b0005009e0028147004d007e002801f003605740f0402985ae1882013c01b0c51005e00b832080470c2c07640218316265200fc1f10037043c02c401582be243c49c804080271d6425288f301de040c00989a10455004e1bf89b50eb1001600d80050136005400987a112da12cc253878f080e1c0a00dc01300d900563428013800a026c009801500360dfc1138093027e12cc25389af0026006c04980150bd1006e010801500361ab416c85d880370084009801506d6007c25384cf0035007e4ae85cc8037006c2ed82d90d790056009812f000a026c00a837f044e04fc25988f3096e129c266852311de259411c80ab003e008c0f286eb0e4611644a781a908fd008e0e28724803f129c20381bd0e71005603380210026001405580270422133a009c0050136004c05a837f044e04fc47984cd0086198a009c005016a0dfc04d8227027e23cc26680ab0159001600280150026179416c86fc8027001400a8013001a180c04187fb02aa0b6405c875500d2057c0e340158042004c00a8093003e0b64356401f8042024c1b582f702b2082c3604015800a17a400280150026008c0e582270fae007c307402386d617d420385f906fe129425388f30a3a13fc02688ed05760e541888614803f1164113837f06d604bc486893b047201fc06f80d5099a133c479813b094e23b409f8023026d005601080050bbd004e0bc85d5000b001401086c7002a01b434287a10f1e1c0c119845906d604c420384a5094e23cc28e813b09fe01344b689a11266253c1ca8731013e02741eb81b1081a06bc18883a1020e1d5c0ee807c800b0054009800500e601ac1a2807701020da400f80290a1a1c8c02e80b08053023c375401f80420d140cd86d9018e19a43318369026206fc0c881bd121a133400f88f30a3a052c476813f008e027435484590576253c1d083d7062210340688443005219ca040c07700420d140cd86d904ee031c21082f50166043c34c836b0e720764389836b037e06f449d84cd099e0b9447984a709d223b409f81370932011c067809d0112038c082807f0b4101de01081c30d7101ce00a800500e6020404580770a1a1c8c28681310166043c1688569000501de375874b06d2101c25284a711e6147427f804d11da125403b8740811f1c941bf8021018e1084059810f080e034c25288f30a3a02bc3a5408b86d219a40ed81bf037a2434266821b05a20c9435480f10d15020634c836b0e7207643b487bd00fe1c4a039c015004201cc040818105a21ad2040c2d10c9d01ce010807280fb077c014401580260b8c040841902ce0b2400a82b107d605aa03bc14106220aec3d6401380261e7c10b801380fa1c840028013021a01dc03e86a7064a022c3a48737080e1294479851d01e223b415d83110e7d022e28687bb00fe1d9a03ec215021a06cc1b580eb083e133c16e84a7026e01f404887a480ef043403b808b0e421dc4113803f0f71022e3538077821a00140d982f5042a0dac0d3822706fe04c4059810f01420744075841f1276133426780df01aa23cc25388ed027e04dc011894b08b21682039c1c30d6d019e01086b280270014033801306d60da434b866f0cbe074420f84cd09a20314479851d097a0d14476819b01de1a4c07a867b0416055c34d894f0576109c224808a8027019c113837f072a13fc28284a7090e004c0398965041602fc379407381f603fa009c06706fe0e54282848709fe129c11380e710160bd408787cd0025019e0108073016a019c358820f0d9901ce1b583690ca1019e01086b3016a00840758208802703ec0094027837a1ae2009c04703c615944778137004e033c071807703d50016033800500da004c03986830dfe1e3408c84a511e6) (ReplayFast.packedGroup 6 0x1c02c8433008d0096032800701b6037c069824d00da00e4065802500921f8201cc065000e01b401c8055008202f4258405581b603a201cc065000e01b402480298132011a012c7eb013e1fe421887b88043037c3f0400b80ca002c01282a500520864010842d017100a601282a500d601cc0328039043200843e180610d4d0096032807300ea01740328029011e002c03980b300de029c02a802500ed015604780a7030e05fc10c8055105101de415829f06ca20b40c2884080df01940058219004210b442d405d80ca00a4047800b00e601740378219004210b43f4406f814e1f62014c029053e01ae0218440805300a4210800b00ca02cc0128219004221b2014c02900ca00843ee402980ca0862005c02900d6019401c805d0162002c01480cb019a01e404b405d80ca01cc03a403980ca023a014c06501660a6c15282a10432008449588d911ae22fc46e88a7085e020401488190186017201ac08f011601b4037402785420d3200ac057006a005200dc0690036028c03f401b803603141fb400f801e025404580cd019601e404b89b3000a009c13a82c107520ec41f480ab0016102401c805104aa01f2007c0cd019601e400b807f00b2016c04b800f00ee01b412f82be80ef01dc1a540e3856a036c466409b80ae039a03bc017007500562768014807b231406b88c2800f010c00380e30011001e003807701cd001e2588007005e002401e80cb00820c5c1588166807b016c04d4007800e0fdc01e801a816b005c00f4007800e00f64828067016a00f2071c00509f501de21b83f68093140c02480ca805301dc2758512800701a4001401580520052049c0930029037628a8014808f011c00a40a98152005205ac0b500290286050801481ab164400a402b8056005205fc4f3002902ae4a680148147094c00a4095866a0052045c343002901ce1a0801480db0cf400a406b86760052034c3870029019e1b9801480cb0d1c00a404388e6005201fc399002900be1cb8014802f0dd400a4003802a000c03580171106046c03f80d310f5005e001806b002a046c03f80d5017e21e2001c01500d6019401f850307c20e7400180b5005e10d41fa84f5033a028c00b402f805e00fe00a806b023601fc00d40398072037c06d87f68073239406887ee804f001402c4021819e045200fc0950029007648980148013009c004860c8033110421f80cb019a0b0404f806704c60d14201401384c2001601a8004801302340138618800702ac0014007886e006a001c0070672000a003c10300060bb43ba8007089e03e2001c009000500361fa850f0031001601c80cc800700840018069003e0034001807301ba01d40a2813306520012001c00d00260074071808b0006010c01f8235099e129c4b7806c811703f4039c03f003a000c0718013011601ca01bc0c3058210ec01b40e181c2036c06988e881c3238c06b88de804f038401387b881db1f7c06c8878815b02b43ef80db0fc502b606880df10f900f622d803c80bb02b415c805c80530a5417f802904e901fe18c834d0199006e03f801a81cf039c43e80e981a62212073c0db01ae21e204ec05b013903963f180d70fc102de18d80b681c7075400940b780be07ea03fc0db016e21ea00dc88d017e21f200ac009003a004c01f8021003608a400a84cf094e01fa03bc27700ed009e16a802681c30b8401340df8516009a06dc289004d0366141802681af0a0401340d584fe009a069c279004d03461498026816f0a3c013404f87b6013a049c29f016d00960128092819f043c0d240c5928e0022027c04f04da053205fc287004d02e645f842b117902de047834305e5027e02c82c1087d02761f0809b807609d2046c2d3004d02263b8820d0f3d00de01b87b9011221942178892811310ac0444051813601444324045808a009a044c87d10c610b415a87b881070afc0654045808a020a043c063107d002e005800f02e6042a041c7df050621e2033c2ad0106009a02ec0ad056a203202cc2ab02c6009a026c24f004f1e2c013870b0f4a01343d580eb0d19009e013894d013d01364a680268053096c1e7825c801b0274059808900520084006804d00b2201c49583c902c205ea02cc05900ce0174331822313050136059804c80530754014404d827a013402e4083817202dc05f87f080fb1f4449f878280a700dc029871280ab057c48780330199013602a807d011a013202ac08701060152053c77101b2029a025c0db0189011e1ac89128087010c0258231008d010e1148225008501ce11a84cf094e00843ac801e80db01b41b78072818f0dbc062407f92de01fa036c96f026a01b40708072818b14b40ba40bf81720a043fa40b9816e0a3c13f87f2816f0a4c14881e8813f027c3d540b586b60d7a058c8350fca044441240af92a20022056c8d7056e203a055c375128902a61ae8510814f1dc406e869c804703b4011879881430dd41cc409f88da1eb204ec0090039026e2168429085e23aa049c28b04a102460c4817d030e21f4422892f0fbd018608784aa8007000c030400980060022047c0030151022e00186dc8113000c1014081800609a203fc0030f6d01f6001860a80ef000c174407380061eba036c0030ec901a6001864680cf000c37d405d80061c3a02cc0030e0101560018694809b000c2e9404b8006))) (q (ReplayFast.packedGroup 5 0xb6c005401980161ec43c7873906de012a002c0690009004600580ab0d32003e16d86a6801b02ac00587c300221a9c3cf80c70e8d0016002803e8017000c30180030c3602ac00186190bd211b430680eb0ba900060348001007d001e04a80f0800b00041a54003815e01a4050800308be002a001c00f07ee003400c801d0006030c4d64003801e0fdc00c801d086e000c0028006803300340028044801b006c00783f700060f84006829905820f0c21e802f0139003e00d801d005e003c002800301ce00ec00640058036001403f4011814e1922007c001001d000e000802100350006087808b00ca0044032800101560062000c0b500ca007c00080028043005c015401d802e007200fc0ab001100661fb80ac8023024c013803500210056039801e8027089c08b401181ca03640688884801f0d2c002c0bf008601cc0028008801b032c06480570369001e052803300a50016039808b000a001c0478219019e0032003c2fd00e6019c00a8082800b001403980bf0116003c00380c300e2015c00889ad07ed004604d8070800f01cc04a8006801f001403980950062001e00380490089001e039800e800b01cc04580a5000a033401980bf000e014a006c4e1000a0f5443880d703062292000c06500da022c0088019001a00840098049004a048c16181390002008c01488b9107a235445681c503e60c4c0274029840e1dfc04888c3062620e2012c06500da00e4010c08b00ca01fc012806300da0194014802d05ce0084023402d80ca039a014c025002201b40328029005a030c01b803d01c210b43dc82b91026035c408403780ca01b40128029006e00b6032806d004a018c06480e705ce01a4165807b02cd00a6258804101cd00360148019005a01940268123001a005c02183e6809b019403680398092022c009801101d900b603283f70053022c032807f003201b40328025024602dc073402580ca003a00cc01900ca04a41fb800e8033022c032807f025200440368019009203b200cc0cb00b200641608021800e10ea008c06500da022c012801101b6034c442802900ca034c012806d011600440108123106604a4093810f00720f144108889005a21ba01cc0650252048c1fa850f001a0f8c3bc803903de07b44594039860622ba014c06500da022c012801101a60ad4443401181b6012402f808705ce09d421d805107660ea43dc801101c60ad402688b5035a23aa012c06501b6034c045806d000e009404682b7009a00e403187c3008e00a4054881501860372023c50305ce10fa01cc065000e093403680cb0072012402d8275013e12c201cc24d00ca01641fb8065049a) (q (ReplayFast.packedGroup 2 0x2c042837112de129c26780070dbe004c06040078156002c05d88f90111000e055800b0006000404780050f721a64367878f11f2133426788f3094e26c44c881330f62001c3de40058156000c0028015001100164808011003a0014494808f001a006c00c401d80160044480802b011e003416d80188037) (ReplayFast.packedGroup 1 0x1aa005c055800b0006003c055800b000a00040478003000e0b6c3cf40078156)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13435 : (runProg 6 (evenMask 217) (s13435,get4 s13435 0) p13435).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1487 := (m.upC 28 1 [29, 12] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 37] [16] 0 0 (by decide))
  have Z4441 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h20 h40 h60 h80 h88 h94 h102 h103 h104 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u95 := (R u94 (R u93 Z1484 93) 94)
  have u89 := (R u94 (R u93 Z1485 93) 94)
  have u85 := (R u94 (R u93 Z1486 93) 94)
  have u77 := (R u94 (R u93 Z1487 93) 94)
  have u125 := (R u94 (R u93 Z1488 93) 94)
  have u30 := (R u94 Z1500 94)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s13435 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6936 u16 16) u80 80),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1414,Z2750,(R Z4854 u96 96)⟩,⟨⟨Z256,(R (R Z7451 u16 16) u80 80),Z256,Z256⟩,(R u40 Z1824 40),Z3325,(R (R (R Z5139 u78 78) u96 96) u102 102)⟩,⟨Z547,Z2183,Z3762,(R (R Z5459 u86 86) u96 96)⟩,⟨(R u20 Z1002 20),(R u45 Z2394 45),(R (R Z4518 u96 96) u102 102),(R (R Z5699 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z7193 u16 16) u80 80),(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R u29 Z1483 29) u30 30),Z2840,(R Z4917 u78 78)⟩,⟨⟨(R Z323 u39 39),Z7500,(R Z323 u39 39),(R Z323 u39 39)⟩,Z1859,Z3430,(R (R (R Z5180 u60 60) u78 78) u124 124)⟩,⟨Z599,Z2238,Z3882,(R (R (R Z5503 u60 60) u86 86) u124 124)⟩,⟨(R Z1116 u30 30),(R u49 Z2490 49),(R (R Z4617 u102 102) u127 127),(R (R (R (R Z5751 u60 60) u96 96) u124 124) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R (R Z7399 u16 16) u80 80) u88 88),Z87,Z87⟩,(R u49 (R u1 Z1678 1) 49),(R (R Z2892 u88 88) u104 104),(R (R (R Z5026 u60 60) u102 102) u124 124)⟩,⟨⟨(R u40 Z372 40),(R Z7642 u88 88),(R u40 Z372 40),(R u40 Z372 40)⟩,(R u103 Z2022 103),Z3559,(R (R Z5246 u90 90) u127 127)⟩,⟨(R (R (R Z771 u77 77) u80 80) u95 95),Z2279,(R (R Z4112 u60 60) u124 124),(R (R Z5574 u60 60) u124 124)⟩,⟨Z1204,(R u49 Z2532 49),(R Z4736 u86 86),(R (R Z5844 u60 60) u124 124)⟩⟩,⟨⟨⟨Z163,(R (R (R Z7427 u16 16) u80 80) u88 88),Z163,Z163⟩,Z1762,(R u126 (R Z3205 u125 125) 126),(R (R Z5098 u78 78) u86 86)⟩,⟨⟨Z478,Z7748,Z478,Z478⟩,(R u40 Z2049 40),Z3639,(R Z5309 u127 127)⟩,⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R u109 Z2319 109),(R (R Z4244 u60 60) u124 124),(R (R Z5618 u90 90) u102 102)⟩,⟨Z1278,(R u113 Z2604 113),(R Z4783 u127 127),(R (R Z6784 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z6959 u88 88),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1419,(R (R Z2783 u86 86) u102 102),(R (R Z4865 u60 60) u124 124)⟩,⟨⟨Z264,(R (R Z7458 u16 16) u80 80),Z264,Z264⟩,(R u40 Z1830 40),Z3351,(R (R Z5148 u78 78) u102 102)⟩,⟨Z557,Z2188,Z3816,(R Z5469 u86 86)⟩,⟨(R u20 Z1007 20),(R u109 Z2412 109),(R Z4538 u96 96),(R Z5710 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z7204,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u29 Z1557 29),(R u40 Z2850 40),(R (R Z4934 u60 60) u124 124)⟩,⟨⟨(R u103 Z335 103),Z7556,(R u103 Z335 103),(R u103 Z335 103)⟩,(R Z1866 u104 104),Z3454,(R (R (R (R Z5191 u60 60) u78 78) u124 124) u127 127)⟩,⟨Z611,Z2246,(R Z4006 u96 96),Z5522⟩,⟨Z1152,(R u113 Z2506 113),(R (R Z4683 u60 60) u124 124),(R (R Z5780 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7405 u16 16) u80 80),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u113 (R u65 Z1704 65) 113),Z2999,(R (R Z5051 u60 60) u124 124)⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R Z7659 u88 88),(R (R (R Z403 u80 80) u88 88) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,(R (R u103 Z2026 103) u104 104),Z3595,(R (R Z5274 u60 60) u124 124)⟩,⟨(R (R Z776 u77 77) u95 95),(R Z2291 u124 124),(R Z4163 u78 78),(R Z5583 u127 127)⟩,⟨Z1209,(R u113 Z2552 113),(R (R Z4748 u60 60) u124 124),(R (R Z5857 u60 60) u124 124)⟩⟩,⟨⟨⟨Z182,(R (R (R Z7432 u16 16) u80 80) u88 88),Z182,Z182⟩,(R Z1788 u39 39),Z3264,(R (R (R Z5112 u60 60) u78 78) u124 124)⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z7782,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,(R u40 Z2056 40),Z3690,(R Z5424 u86 86)⟩,⟨(R Z985 u84 84),(R u45 Z2331 45),(R Z4329 u86 86),(R (R (R (R Z5622 u60 60) u90 90) u102 102) u124 124)⟩,⟨Z1323,(R u113 Z2615 113),(R (R (R Z4810 u60 60) u86 86) u124 124),(R Z6818 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6992,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u20 Z1430 20),(R Z2810 u39 39),(R (R Z4886 u60 60) u124 124)⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z7473 u16 16) u80 80),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,(R u40 Z1836 40),Z3382,(R (R Z5158 u78 78) u102 102)⟩,⟨Z567,Z2199,Z3854,(R (R Z5477 u86 86) u102 102)⟩,⟨(R u29 Z1044 29),Z2435,(R Z4556 u102 102),(R Z5732 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u29 Z1568 29),(R u40 Z2860 40),(R (R Z4976 u60 60) u124 124)⟩,⟨⟨(R u103 Z346 103),Z7587,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u109 (R u103 Z1912 103) 109),Z3460,(R Z5218 u86 86)⟩,⟨(R u45 (R u29 Z634 29) 45),Z2255,Z4036,(R (R (R Z5539 u60 60) u96 96) u124 124)⟩,⟨Z1164,(R u113 Z2511 113),(R (R Z4699 u60 60) u124 124),(R (R (R Z5799 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z7411 u16 16) u80 80) u88 88),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1735,(R (R Z3047 u124 124) u127 127),(R (R Z5064 u78 78) u102 102)⟩,⟨⟨(R u1 Z420 1),(R Z7677 u88 88),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u40 Z2041 40),Z3617,(R (R Z5284 u102 102) u127 127)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u45 Z2304 45),(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z5593 u90 90)⟩,⟨Z1216,(R u113 Z2557 113),(R Z4758 u78 78),(R (R (R Z5870 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z7438 u16 16) u80 80),(R Z191 u84 84),(R Z191 u84 84)⟩,(R u103 Z1808 103),Z3284,(R (R Z5120 u78 78) u90 90)⟩,⟨Z519,(R u109 Z2122 109),Z3724,(R (R Z5436 u86 86) u90 90)⟩,⟨(R u20 Z991 20),(R u45 Z2338 45),(R (R (R Z4358 u60 60) u86 86) u124 124),(R (R (R Z5647 u60 60) u90 90) u124 124)⟩,⟨Z1376,(R Z2675 u124 124),(R (R Z4823 u60 60) u124 124),Z6849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z7123,(R u65 Z29 65),(R u65 Z29 65)⟩,(R (R (R (R Z1465 u84 84) u90 90) u96 96) u124 124),(R u103 Z2823 103),(R (R Z4898 u60 60) u124 124)⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),(R (R Z7481 u16 16) u80 80),(R (R (R Z299 u78 78) u86 86) u102 102),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,Z1852,Z3413,(R (R (R (R Z5162 u60 60) u78 78) u102 102) u124 124)⟩,⟨Z579,Z2220,Z3868,(R (R (R Z5491 u60 60) u86 86) u124 124)⟩,⟨Z1107,(R (R Z2483 u80 80) u104 104),(R Z4608 u102 102),(R (R Z5742 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7333 u88 88),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1630 u16 16) u30 30),(R Z2887 u104 104),(R (R Z5003 u96 96) u102 102)⟩,⟨⟨(R u40 Z360 40),(R Z7633 u88 88),(R u40 Z360 40),(R u40 Z360 40)⟩,(R u40 Z1940 40),Z3467,(R (R Z5232 u60 60) u124 124)⟩,⟨(R Z696 u30 30),Z2272,(R Z4048 u127 127),(R (R (R Z5556 u60 60) u102 102) u124 124)⟩,⟨(R (R (R Z1198 u85 85) u88 88) u95 95),(R u113 Z2516 113),(R (R Z4712 u60 60) u124 124),(R (R (R Z5811 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z7422 u16 16) u80 80),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1754,(R u45 (R u29 Z3121 29) 45),(R (R (R Z5089 u78 78) u86 86) u90 90)⟩,⟨⟨Z471,Z7700,Z471,Z471⟩,(R u40 Z2045 40),Z3632,(R Z5302 u127 127)⟩,⟨(R u20 Z898 20),(R u109 Z2313 109),(R Z4211 u96 96),(R (R Z5603 u90 90) u96 96)⟩,⟨Z1221,(R u49 Z2589 49),(R Z4769 u86 86),(R (R Z6749 u16 16) u80 80)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z7444 u16 16) u80 80),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u40 Z1819 40),Z3319,(R (R (R Z5126 u78 78) u90 90) u127 127)⟩,⟨Z541,Z2156,Z3741,(R Z5447 u86 86)⟩,⟨(R u20 Z996 20),Z2382,(R (R Z4433 u90 90) u102 102),(R (R (R Z5677 u60 60) u102 102) u124 124)⟩,⟨(R (R Z1409 u89 89) u95 95),(R (R Z2680 u84 84) u124 124),(R (R Z4837 u90 90) u127 127),Z6873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z6941 u16 16) u80 80),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u20 Z1415 20),Z2757,(R (R (R Z4856 u60 60) u96 96) u124 124)⟩,⟨⟨Z261,(R (R Z7454 u16 16) u80 80),Z261,Z261⟩,(R u40 Z1825 40),Z3333,(R (R Z5141 u78 78) u96 96)⟩,⟨Z548,Z2184,Z3763,(R (R (R (R Z5461 u60 60) u86 86) u96 96) u124 124)⟩,⟨(R u20 Z1004 20),(R u45 Z2395 45),(R (R Z4519 u96 96) u102 102),(R (R Z5702 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z7195 u16 16) u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u29 Z1554 29),(R u40 Z2843 40),(R (R (R Z4918 u60 60) u78 78) u124 124)⟩,⟨⟨(R u103 Z330 103),(R Z7511 u88 88),(R u103 Z330 103),(R u103 Z330 103)⟩,Z1860,Z3434,(R (R Z5182 u78 78) u127 127)⟩,⟨Z600,Z2241,Z3885,(R (R (R (R Z5507 u60 60) u86 86) u124 124) u127 127)⟩,⟨(R Z1117 u30 30),(R u49 Z2497 49),(R (R Z4620 u102 102) u127 127),(R Z5754 u102 102)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z7400 u16 16) u80 80),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u49 (R u1 Z1679 1) 49),(R u49 Z2908 49),(R (R Z5028 u102 102) u127 127)⟩,⟨⟨Z380,(R Z7643 u88 88),Z380,Z380⟩,(R u103 Z2023 103),Z3589,(R (R Z5259 u96 96) u102 102)⟩,⟨(R (R Z772 u77 77) u80 80),Z2281,(R Z4120 u127 127),(R (R Z5578 u60 60) u124 124)⟩,⟨Z1205,(R u113 Z2549 113),(R Z4740 u96 96),(R (R Z5847 u60 60) u124 124)⟩⟩,⟨⟨⟨Z172,(R (R (R Z7428 u16 16) u80 80) u88 88),Z172,Z172⟩,(R Z1763 u102 102),Z3234,(R (R (R (R Z5099 u60 60) u78 78) u86 86) u124 124)⟩,⟨⟨Z483,Z7754,Z483,Z483⟩,(R u40 Z2050 40),Z3642,(R (R (R Z5311 u60 60) u124 124) u127 127)⟩,⟨(R (R Z932 u84 84) u86 86),(R u109 Z2322 109),(R Z4252 u127 127),(R (R Z5619 u90 90) u102 102)⟩,⟨Z1309,(R u113 Z2605 113),(R Z4799 u86 86),(R (R Z6787 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6976 u88 88),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z1424 20),Z2787,(R Z4871 u102 102)⟩,⟨⟨Z265,(R (R Z7459 u16 16) u80 80),Z265,Z265⟩,(R u40 Z1831 40),Z3352,(R Z5151 u78 78)⟩,⟨Z560,Z2189,Z3823,(R (R (R Z5470 u60 60) u86 86) u124 124)⟩,⟨(R u20 Z1008 20),(R u109 (R u103 Z2419 103) 109),(R (R (R Z4542 u60 60) u96 96) u124 124),(R (R (R Z5714 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z7228 u88 88),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u29 Z1565 29),(R u40 Z2852 40),(R Z4936 u127 127)⟩,⟨⟨(R u103 Z336 103),(R Z7577 u88 88),(R u103 Z336 103),(R u103 Z336 103)⟩,(R Z1867 u104 104),Z3455,(R (R Z5209 u86 86) u90 90)⟩,⟨(R Z614 u80 80),Z2247,(R Z4007 u96 96),(R Z5531 u127 127)⟩,⟨Z1154,(R u113 Z2508 113),(R (R Z4684 u60 60) u124 124),(R (R Z5783 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z7406 u16 16) u80 80),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u113 (R u65 Z1705 65) 113),Z3018,(R Z5053 u127 127)⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),(R Z7672 u88 88),(R (R (R Z404 u80 80) u88 88) u104 104),(R (R (R Z404 u80 80) u88 88) u104 104)⟩,(R (R u103 Z2027 103) u104 104),Z3613,(R Z5278 u102 102)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z2292 u124 124),(R Z4170 u78 78),(R (R (R Z5585 u60 60) u124 124) u127 127)⟩,⟨(R u20 Z1212 20),(R u113 Z2554 113),(R Z4750 u127 127),(R (R (R Z5861 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨Z185,(R (R (R Z7433 u16 16) u80 80) u88 88),Z185,Z185⟩,Z1789,Z3272,(R (R Z5114 u78 78) u127 127)⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z7833,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,(R u45 Z2084 45),Z3691,(R (R (R Z5428 u60 60) u86 86) u124 124)⟩,⟨(R Z986 u84 84),(R u45 Z2333 45),(R (R Z4334 u86 86) u102 102),(R (R Z5637 u90 90) u127 127)⟩,⟨Z1360,(R u113 Z2617 113),(R (R Z4812 u86 86) u127 127),(R Z6823 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6995,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R (R Z1461 u84 84) u90 90) u96 96) u124 124),(R u103 Z2816 103),(R Z4888 u127 127)⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R (R Z7474 u16 16) u80 80),(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,(R u40 Z1837 40),Z3385,(R (R Z5159 u78 78) u102 102)⟩,⟨Z568,Z2209,Z3857,(R (R (R (R Z5478 u60 60) u86 86) u102 102) u124 124)⟩,⟨(R u29 Z1050 29),(R u40 Z2452 40),(R (R Z4579 u60 60) u124 124),(R (R (R Z5735 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7298 u16 16) u80 80),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u29 Z1569 29),Z2867,(R Z4978 u127 127)⟩,⟨⟨Z353,Z7603,Z353,Z353⟩,(R u40 Z1925 40),Z3462,(R (R (R Z5219 u60 60) u86 86) u124 124)⟩,⟨(R (R Z692 u16 16) u30 30),Z2260,(R (R Z4038 u60 60) u124 124),(R (R Z5541 u96 96) u127 127)⟩,⟨Z1167,(R u113 Z2512 113),(R (R Z4700 u60 60) u124 124),(R (R Z5801 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z7412 u16 16) u80 80),(R u65 Z116 65),(R u65 Z116 65)⟩,Z1736,(R (R Z3048 u124 124) u127 127),(R Z5066 u78 78)⟩,⟨⟨Z459,(R Z7687 u88 88),Z459,Z459⟩,(R u40 Z2042 40),Z3618,(R (R Z5295 u60 60) u124 124)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u45 Z2305 45),(R (R Z4188 u78 78) u127 127),(R (R (R Z5595 u60 60) u90 90) u124 124)⟩,⟨Z1217,(R u113 Z2558 113),(R Z4763 u78 78),Z6375⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z7439 u16 16) u80 80),(R Z192 u84 84),(R Z192 u84 84)⟩,(R u103 Z1809 103),(R u126 Z3304 126),(R (R Z5121 u78 78) u90 90)⟩,⟨Z524,Z2133,Z3733,(R (R Z5439 u86 86) u90 90)⟩,⟨(R u20 Z992 20),(R u109 Z2356 109),(R (R (R Z4359 u60 60) u86 86) u124 124),(R (R (R (R Z5651 u60 60) u90 90) u124 124) u127 127)⟩,⟨Z1380,(R (R Z2676 u84 84) u124 124),(R Z4825 u127 127),Z6850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z7127,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u29 Z1474 29),(R u103 Z2829 103),(R (R (R Z4902 u60 60) u124 124) u127 127)⟩,⟨⟨Z300,(R (R Z7484 u16 16) u80 80),Z300,Z300⟩,Z1853,Z3417,(R (R (R Z5164 u78 78) u102 102) u127 127)⟩,⟨Z580,Z2223,Z3875,(R (R Z5493 u86 86) u127 127)⟩,⟨Z1108,(R (R Z2485 u80 80) u104 104),(R (R (R Z4610 u60 60) u102 102) u124 124),(R (R (R Z5744 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7342 u88 88),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1632 u16 16) u30 30),(R (R Z2889 u88 88) u104 104),(R (R (R Z5009 u60 60) u96 96) u124 124)⟩,⟨⟨(R u40 Z363 40),(R Z7634 u88 88),(R u40 Z363 40),(R u40 Z363 40)⟩,Z1943,Z3505,(R Z5234 u127 127)⟩,⟨(R Z746 u16 16),Z2273,(R (R Z4109 u60 60) u124 124),Z5568⟩,⟨(R (R Z1199 u88 88) u95 95),(R u113 Z2521 113),(R (R (R Z4726 u60 60) u124 124) u127 127),(R (R Z5813 u102 102) u127 127)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1759 u102 102),(R u126 Z3195 126),(R (R (R Z5091 u78 78) u86 86) u96 96)⟩,⟨⟨Z472,Z7703,Z472,Z472⟩,(R u40 Z2046 40),Z3633,(R (R Z5304 u60 60) u124 124)⟩,⟨Z900,(R u109 Z2314 109),(R Z4212 u96 96),(R (R (R (R Z5605 u60 60) u90 90) u96 96) u124 124)⟩,⟨(R u29 Z1255 29),(R u49 Z2591 49),(R Z4771 u90 90),(R (R (R Z6781 u16 16) u80 80) u88 88)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z7446 u16 16) u80 80),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1821,Z3320,(R (R Z5129 u78 78) u102 102)⟩,⟨Z542,Z2158,Z3756,(R Z5449 u86 86)⟩,⟨(R u20 Z999 20),(R u45 Z2383 45),(R Z4441 u90 90),(R (R Z5690 u60 60) u124 124)⟩,⟨(R Z1410 u89 89),(R u49 Z2682 49),Z4842,(R (R Z6886 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z6944 u16 16) u80 80),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1416,(R u126 Z2762 126),(R (R Z4858 u96 96) u127 127)⟩,⟨⟨Z262,(R (R Z7455 u16 16) u80 80),Z262,Z262⟩,Z1828,Z3337,(R (R (R (R Z5145 u60 60) u78 78) u96 96) u124 124)⟩,⟨Z551,Z2185,Z3764,(R (R (R Z5463 u86 86) u96 96) u127 127)⟩,⟨(R u20 Z1005 20),(R u45 Z2398 45),(R Z4531 u96 96),(R (R (R Z5706 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z7197 u16 16) u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u29 Z1555 29),Z2844,(R (R Z4920 u78 78) u127 127)⟩,⟨⟨(R u103 Z333 103),Z7513,(R u103 Z333 103),(R u103 Z333 103)⟩,Z1864,Z3451,(R (R (R Z5184 u60 60) u78 78) u124 124)⟩,⟨Z605,Z2242,Z3886,(R (R (R Z5518 u60 60) u90 90) u124 124)⟩,⟨(R Z1119 u30 30),(R u49 Z2502 49),(R (R Z4663 u60 60) u124 124),(R (R (R Z5758 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7401 u16 16) u80 80),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u113 (R u65 Z1695 65) 113),(R u126 Z2978 126),Z5043⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z7646 u88 88),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,(R (R u103 Z2024 103) u104 104),Z3591,(R (R (R Z5265 u60 60) u96 96) u124 124)⟩,⟨(R (R (R Z773 u77 77) u80 80) u95 95),Z2283,(R Z4124 u78 78),(R Z5580 u127 127)⟩,⟨(R u20 Z1206 20),(R u113 Z2550 113),Z4741,(R (R (R Z5851 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨Z178,(R (R (R Z7429 u16 16) u80 80) u88 88),Z178,Z178⟩,Z1765,Z3235,(R (R (R Z5101 u78 78) u86 86) u127 127)⟩,⟨⟨Z489,Z7757,Z489,Z489⟩,(R u40 (R Z2053 u39 39) 40),Z3649,(R Z5419 u86 86)⟩,⟨Z936,(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z4317 u86 86) u90 90),(R (R Z5620 u90 90) u102 102)⟩,⟨Z1310,(R u113 Z2613 113),(R (R Z4802 u86 86) u96 96),(R (R Z6788 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6982,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1425,Z2802,(R (R (R Z4873 u60 60) u102 102) u124 124)⟩,⟨⟨Z267,(R (R Z7468 u16 16) u80 80),Z267,Z267⟩,Z1834,Z3373,(R (R (R Z5154 u60 60) u78 78) u124 124)⟩,⟨Z562,Z2197,Z3825,(R (R Z5474 u86 86) u102 102)⟩,⟨(R u20 Z1010 20),(R u109 Z2421 109),(R (R (R Z4543 u60 60) u96 96) u124 124),(R (R Z5718 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7232 u88 88),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u29 Z1566 29),(R u40 Z2856 40),(R (R (R Z4963 u60 60) u86 86) u124 124)⟩,⟨⟨(R u103 Z341 103),Z7578,(R u103 Z341 103),(R u103 Z341 103)⟩,(R Z1869 u104 104),Z3456,(R (R Z5213 u86 86) u102 102)⟩,⟨Z615,Z2249,(R Z4016 u102 102),(R Z5535 u96 96)⟩,⟨Z1155,(R u113 Z2509 113),(R Z4692 u127 127),(R (R (R Z5787 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z7409 u16 16) u80 80),(R u1 Z103 1),(R u1 Z103 1)⟩,Z1712,(R Z3023 u60 60),(R (R (R Z5055 u60 60) u124 124) u127 127)⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),(R Z7673 u88 88),(R (R (R Z405 u80 80) u88 88) u104 104),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,(R (R u103 Z2028 103) u104 104),Z3614,(R Z5281 u102 102)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z2293 u124 124),(R (R (R Z4178 u60 60) u78 78) u124 124),(R Z5591 u90 90)⟩,⟨(R u20 Z1213 20),(R u113 Z2555 113),(R Z4751 u78 78),(R (R Z5863 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z7434 u16 16) u80 80),(R Z188 u84 84),(R Z188 u84 84)⟩,(R Z1791 u39 39),Z3273,(R (R Z5115 u78 78) u90 90)⟩,⟨(R (R Z511 u78 78) u90 90),(R u109 Z2110 109),Z3710,(R (R (R Z5432 u86 86) u90 90) u96 96)⟩,⟨Z988,(R u45 Z2334 45),(R Z4350 u86 86),(R (R (R Z5640 u60 60) u90 90) u124 124)⟩,⟨Z1368,(R u20 Z2644 20),(R Z4815 u96 96),(R Z6828 u88 88)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z7003,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1462 u90 90) u96 96) u124 124),(R u103 Z2819 103),(R (R Z4891 u60 60) u124 124)⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),(R (R Z7477 u16 16) u80 80),(R (R (R Z297 u78 78) u86 86) u102 102),(R (R (R Z297 u78 78) u86 86) u102 102)⟩,Z1846,Z3390,(R (R Z5160 u78 78) u102 102)⟩,⟨Z569,Z2211,Z3861,(R (R (R Z5480 u86 86) u102 102) u127 127)⟩,⟨(R u29 Z1051 29),(R Z2458 u16 16),(R (R Z4580 u60 60) u124 124),(R (R Z5737 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7302 u16 16) u80 80),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1627 u16 16) u30 30),Z2871,(R (R (R Z4988 u60 60) u90 90) u124 124)⟩,⟨⟨Z356,Z7618,Z356,Z356⟩,(R u40 Z1936 40),Z3463,Z5225⟩,⟨(R (R Z694 u16 16) u30 30),Z2269,(R (R Z4039 u60 60) u124 124),(R (R Z5548 u60 60) u124 124)⟩,⟨Z1193,(R u113 Z2513 113),(R (R Z4710 u60 60) u124 124),(R (R (R Z5804 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z7417 u16 16) u80 80),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1737,(R Z3049 u124 124),(R (R (R Z5070 u60 60) u78 78) u124 124)⟩,⟨⟨Z465,Z7688,Z465,Z465⟩,(R u40 Z2043 40),Z3619,(R Z5297 u127 127)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2306 45),(R Z4196 u86 86),(R (R (R Z5599 u90 90) u96 96) u102 102)⟩,⟨(R u20 Z1218 20),(R u49 Z2578 49),(R (R (R Z4765 u60 60) u78 78) u124 124),(R (R Z6716 u16 16) u80 80)⟩⟩,⟨⟨⟨(R Z193 u84 84),(R (R Z7442 u16 16) u80 80),(R Z193 u84 84),(R Z193 u84 84)⟩,Z1815,(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R Z5123 u78 78) u90 90)⟩,⟨Z531,Z2136,Z3735,(R (R (R (R Z5440 u60 60) u86 86) u90 90) u124 124)⟩,⟨(R u20 Z993 20),(R u126 (R u109 Z2358 109) 126),(R (R (R Z4360 u60 60) u86 86) u124 124),(R Z5658 u96 96)⟩,⟨Z1394,(R (R Z2678 u84 84) u124 124),(R (R Z4829 u90 90) u102 102),Z6863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u29 Z1476 29),(R u103 Z2832 103),(R Z4904 u78 78)⟩,⟨⟨Z314,(R (R Z7485 u16 16) u80 80),Z314,Z314⟩,Z1854,Z3422,(R Z5174 u78 78)⟩,⟨Z581,Z2236,Z3880,(R Z5495 u86 86)⟩,⟨Z1111,(R (R Z2486 u80 80) u104 104),(R (R (R Z4611 u60 60) u102 102) u124 124),(R (R Z5746 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7343,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u49 (R u1 Z1669 1) 49),(R (R Z2890 u88 88) u104 104),Z5017⟩,⟨⟨(R u40 Z366 40),(R Z7637 u88 88),(R u40 Z366 40),(R u40 Z366 40)⟩,(R u103 Z2016 103),Z3512,(R (R Z5238 u90 90) u102 102)⟩,⟨(R Z747 u16 16),Z2275,(R (R Z4110 u60 60) u124 124),(R Z5571 u127 127)⟩,⟨(R u20 Z1202 20),(R u49 Z2528 49),(R (R (R Z4727 u60 60) u124 124) u127 127),(R (R (R (R Z5815 u60 60) u102 102) u124 124) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1760 u102 102),(R u126 Z3198 126),(R (R Z5092 u78 78) u86 86)⟩,⟨⟨Z475,Z7718,Z475,Z475⟩,(R u40 Z2047 40),Z3635,(R Z5306 u127 127)⟩,⟨Z901,(R u109 Z2315 109),(R Z4220 u102 102),(R (R Z5608 u90 90) u102 102)⟩,⟨(R u29 Z1260 29),(R u113 Z2602 113),(R Z4775 u102 102),(R (R Z6782 u16 16) u80 80)⟩⟩,⟨⟨⟨Z247,(R (R Z7447 u16 16) u80 80),Z247,Z247⟩,Z1822,Z3321,(R (R (R Z5135 u60 60) u78 78) u124 124)⟩,⟨Z544,Z2164,Z3758,(R (R (R Z5455 u86 86) u96 96) u102 102)⟩,⟨(R u20 Z1000 20),(R u45 Z2385 45),(R (R (R Z4458 u60 60) u90 90) u124 124),Z5694⟩,⟨(R (R Z1412 u89 89) u95 95),(R (R Z2731 u85 85) u125 125),(R (R Z4846 u60 60) u124 124),(R (R Z6932 u16 16) u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z6947 u88 88),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u20 Z1418 20),(R u126 Z2771 126),Z4861⟩,⟨⟨Z263,(R (R Z7456 u16 16) u80 80),Z263,Z263⟩,(R u40 Z1829 40),Z3339,(R (R (R Z5147 u78 78) u96 96) u127 127)⟩,⟨Z556,Z2186,Z3773,(R Z5466 u86 86)⟩,⟨(R u20 Z1006 20),(R u109 (R u103 Z2410 103) 109),(R Z4534 u96 96),(R (R Z5708 u96 96) u102 102)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z7200 u16 16) u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u29 Z1556 29),(R u40 Z2846 40),(R Z4922 u86 86)⟩,⟨⟨Z334,Z7517,Z334,Z334⟩,(R Z1865 u104 104),Z3452,(R (R (R Z5187 u60 60) u78 78) u124 124)⟩,⟨Z606,Z2243,(R Z3990 u86 86),(R Z5521 u96 96)⟩,⟨Z1148,(R u49 Z2505 49),(R (R Z4664 u60 60) u124 124),(R (R Z5771 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7404 u16 16) u80 80),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u113 (R u65 Z1701 65) 113),(R u126 Z2989 126),(R (R Z5048 u60 60) u124 124)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z7651 u88 88),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,(R (R u103 Z2025 103) u104 104),Z3594,(R (R Z5267 u96 96) u127 127)⟩,⟨(R (R (R Z774 u77 77) u80 80) u95 95),Z2286,(R (R Z4156 u78 78) u102 102),(R (R Z5581 u60 60) u124 124)⟩,⟨(R u20 Z1207 20),(R u113 Z2551 113),Z4747,(R (R Z5854 u60 60) u124 124)⟩⟩,⟨⟨⟨Z180,(R (R (R Z7430 u16 16) u80 80) u88 88),Z180,Z180⟩,(R Z1787 u39 39),Z3237,(R (R Z5104 u78 78) u96 96)⟩,⟨⟨Z500,Z7776,Z500,Z500⟩,(R u40 (R Z2055 u39 39) 40),Z3689,(R (R Z5420 u86 86) u96 96)⟩,⟨Z962,(R u45 Z2330 45),(R (R Z4326 u86 86) u96 96),(R (R Z5621 u90 90) u102 102)⟩,⟨Z1321,(R u113 Z2614 113),(R Z4806 u86 86),(R (R Z6791 u16 16) u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6987,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z1427 20),Z2805,(R (R Z4875 u102 102) u127 127)⟩,⟨⟨Z270,(R (R Z7472 u16 16) u80 80),Z270,Z270⟩,(R u40 Z1835 40),Z3375,(R (R Z5156 u78 78) u127 127)⟩,⟨Z565,Z2198,Z3830,(R (R Z5476 u86 86) u102 102)⟩,⟨(R u20 Z1011 20),(R u109 (R u103 Z2423 103) 109),(R (R (R Z4544 u60 60) u96 96) u124 124),(R (R (R (R Z5722 u60 60) u96 96) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7237 u88 88),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u29 Z1567 29),(R u40 Z2859 40),(R (R Z4965 u86 86) u127 127)⟩,⟨⟨(R u103 Z344 103),Z7579,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u109 (R u103 Z1911 103) 109),Z3458,(R Z5215 u86 86)⟩,⟨(R u45 (R u29 Z628 29) 45),Z2253,Z4034,(R Z5537 u96 96)⟩,⟨Z1158,(R u113 Z2510 113),(R (R Z4698 u60 60) u124 124),(R Z5797 u102 102)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z7410 u16 16) u80 80),(R u1 Z104 1),(R u1 Z104 1)⟩,Z1723,Z3045,(R Z5063 u78 78)⟩,⟨⟨(R u1 Z408 1),(R Z7674 u88 88),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u103 Z2029 103),Z3615,(R (R (R Z5282 u60 60) u102 102) u124 124)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u45 Z2299 45),(R (R (R Z4179 u60 60) u78 78) u124 124),(R Z5592 u90 90)⟩,⟨Z1215,(R u113 Z2556 113),(R Z4756 u78 78),(R (R (R Z5867 u60 60) u124 124) u127 127)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z7435 u16 16) u80 80),(R Z190 u84 84),(R Z190 u84 84)⟩,(R u103 Z1796 103),Z3274,(R (R (R Z5118 u78 78) u90 90) u102 102)⟩,⟨Z512,(R u109 Z2121 109),Z3719,(R (R (R Z5434 u86 86) u90 90) u102 102)⟩,⟨(R u20 Z990 20),(R u45 Z2336 45),(R Z4354 u86 86),(R (R (R Z5644 u60 60) u90 90) u124 124)⟩,⟨Z1370,Z2660,Z4819,Z6846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z7080 u16 16) u80 80),(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1464 u84 84) u96 96) u124 124),Z2820,(R (R Z4895 u60 60) u124 124)⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),(R (R Z7478 u16 16) u80 80),(R (R (R Z298 u78 78) u86 86) u102 102),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,Z1847,Z3412,(R (R Z5161 u78 78) u102 102)⟩,⟨Z575,Z2217,Z3866,(R Z5490 u86 86)⟩,⟨Z1098,Z2473,(R Z4596 u102 102),(R (R (R Z5740 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z7305 u16 16) u80 80),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1629 u16 16) u30 30),Z2877,(R (R Z4999 u60 60) u124 124)⟩,⟨⟨(R u40 Z357 40),Z7622,(R u40 Z357 40),(R u40 Z357 40)⟩,(R u40 Z1937 40),Z3465,(R Z5226 u102 102)⟩,⟨(R (R Z695 u16 16) u30 30),Z2270,(R (R Z4040 u60 60) u124 124),(R Z5555 u102 102)⟩,⟨(R (R (R Z1196 u85 85) u88 88) u95 95),(R u113 Z2514 113),(R (R Z4711 u60 60) u124 124),(R (R (R Z5808 u60 60) u102 102) u124 124)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z7421 u16 16) u80 80),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1753,(R (R Z3050 u124 124) u127 127),(R (R Z5088 u78 78) u86 86)⟩,⟨⟨Z466,Z7692,Z466,Z466⟩,(R u40 Z2044 40),Z3620,(R (R Z5300 u60 60) u124 124)⟩,⟨(R u20 Z894 20),(R u45 Z2312 45),Z4200,(R (R Z5602 u90 90) u96 96)⟩,⟨(R u20 Z1219 20),(R u49 Z2586 49),(R (R Z4767 u78 78) u127 127),(R Z6719 u88 88)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z7443 u16 16) u80 80),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1818,Z3317,(R (R (R (R Z5124 u60 60) u78 78) u90 90) u124 124)⟩,⟨Z536,Z2151,Z3739,(R (R Z5445 u86 86) u102 102)⟩,⟨(R u20 Z995 20),(R u126 (R u109 Z2361 109) 126),(R (R Z4368 u86 86) u127 127),(R (R (R Z5660 u60 60) u96 96) u124 124)⟩,⟨Z1396,(R (R Z2679 u84 84) u124 124),(R (R (R Z4835 u60 60) u90 90) u124 124),Z6872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z7191 u16 16) u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u29 Z1477 29),(R Z2835 u127 127),(R (R Z4912 u78 78) u102 102)⟩,⟨⟨Z317,(R (R Z7486 u16 16) u80 80),Z317,Z317⟩,Z1858,Z3427,(R (R (R Z5175 u60 60) u78 78) u124 124)⟩,⟨(R Z588 u16 16),Z2237,Z3881,(R (R (R Z5500 u60 60) u86 86) u124 124)⟩,⟨Z1114,(R (R Z2487 u80 80) u104 104),(R (R (R Z4612 u60 60) u102 102) u124 124),(R (R (R Z5747 u60 60) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z7398 u16 16) u80 80),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u49 (R u1 Z1675 1) 49),(R (R Z2891 u88 88) u104 104),(R (R Z5018 u60 60) u124 124)⟩,⟨⟨(R u40 Z369 40),(R Z7638 u88 88),(R u40 Z369 40),(R u40 Z369 40)⟩,(R u103 Z2021 103),Z3531,(R (R (R Z5244 u60 60) u90 90) u124 124)⟩,⟨(R Z748 u16 16),Z2277,(R (R Z4111 u60 60) u124 124),Z5573⟩,⟨Z1203,(R u49 Z2530 49),(R (R (R Z4728 u60 60) u124 124) u127 127),(R Z5842 u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u65 Z130 65),(R u65 Z130 65)⟩,(R Z1761 u102 102),(R u126 (R u94 Z3199 94) 126),(R (R (R Z5093 u78 78) u86 86) u102 102)⟩,⟨⟨Z476,Z7736,Z476,Z476⟩,(R u40 Z2048 40),Z3637,(R (R Z5307 u60 60) u124 124)⟩,⟨(R (R (R Z930 u84 84) u86 86) u90 90),(R u109 Z2318 109),(R (R Z4243 u60 60) u124 124),(R (R (R Z5614 u60 60) u90 90) u124 124)⟩,⟨(R u29 Z1261 29),(R u113 Z2603 113),(R (R Z4781 u60 60) u124 124),(R (R Z6783 u16 16) u80 80)⟩⟩,⟨⟨⟨Z255,(R (R Z7448 u16 16) u80 80),Z255,Z255⟩,(R u40 Z1823 40),Z3323,(R (R Z5137 u78 78) u127 127)⟩,⟨Z545,Z2177,Z3759,(R (R Z5457 u86 86) u96 96)⟩,⟨(R u20 Z1001 20),(R u45 Z2386 45),(R (R (R Z4460 u60 60) u90 90) u124 124),(R (R Z5695 u60 60) u124 124)⟩,⟨Z1413,Z2734,(R (R Z4850 u96 96) u102 102),(R (R (R Z6934 u16 16) u80 80) u88 88)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13435 ok13435)
